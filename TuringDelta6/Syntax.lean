/-
  TuringDelta6/Syntax.lean

  First-order syntax and semantics in the pure partial-order language L = {<=},
  together with literal prenex quantifier-alternation classes `PrenexSigma n`
  and `PrenexPi n`, and a complete kernel-verified prenex closure engine for
  `InSigma n` / `InPi n` (equivalence over every nonempty structure `(D, ≤)`
  to a literal prenex formula with ≤ n alternating quantifier blocks over a
  strictly quantifier-free L = {≤} matrix).

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

namespace TuringDelta6

/-- First-order formulas in the pure partial-order language `L = {≤}`. -/
inductive Formula : Type where
  | le  : Nat → Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  | ex  : Nat → Formula → Formula
  deriving Repr, DecidableEq

namespace Formula

def neg (φ : Formula) : Formula := imp φ bot
def top : Formula := imp bot bot
def or (φ ψ : Formula) : Formula := imp (neg φ) ψ
def and (φ ψ : Formula) : Formula := neg (imp φ (neg ψ))
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)

def allList (vs : List Nat) (φ : Formula) : Formula :=
  vs.foldr Formula.all φ

def exList (vs : List Nat) (φ : Formula) : Formula :=
  vs.foldr Formula.ex φ

def andList : List Formula → Formula
  | [] => top
  | [φ] => φ
  | φ :: φs => and φ (andList φs)

def orList : List Formula → Formula
  | [] => bot
  | [φ] => φ
  | φ :: φs => or φ (orList φs)

/-- Update a variable assignment at variable `x`. -/
def update {D : Type} (ρ : Nat → D) (x : Nat) (a : D) : Nat → D :=
  fun y => if y = x then a else ρ y

/-- Tarski semantics of `Formula` in a structure `(D, leR)`. -/
def eval {D : Type} (leR : D → D → Prop) : Formula → (Nat → D) → Prop
  | le x y,  ρ => leR (ρ x) (ρ y)
  | bot,     _ => False
  | imp φ ψ, ρ => eval leR φ ρ → eval leR ψ ρ
  | all x φ, ρ => ∀ a : D, eval leR φ (update ρ x a)
  | ex x φ,  ρ => ∃ a : D, eval leR φ (update ρ x a)

theorem eval_neg {D : Type} (leR : D → D → Prop) (φ : Formula) (ρ : Nat → D) :
    eval leR (neg φ) ρ ↔ ¬ eval leR φ ρ := by rfl

theorem eval_top {D : Type} (leR : D → D → Prop) (ρ : Nat → D) :
    eval leR top ρ ↔ True := by
  simp [top, eval]

theorem eval_or {D : Type} (leR : D → D → Prop) (φ ψ : Formula) (ρ : Nat → D) :
    eval leR (or φ ψ) ρ ↔ eval leR φ ρ ∨ eval leR ψ ρ := by
  simp only [or, neg, eval]
  grind

theorem eval_and {D : Type} (leR : D → D → Prop) (φ ψ : Formula) (ρ : Nat → D) :
    eval leR (and φ ψ) ρ ↔ eval leR φ ρ ∧ eval leR ψ ρ := by
  simp only [and, neg, eval]
  simp

theorem eval_iff {D : Type} (leR : D → D → Prop) (φ ψ : Formula) (ρ : Nat → D) :
    eval leR (iff φ ψ) ρ ↔ (eval leR φ ρ ↔ eval leR ψ ρ) := by
  rw [iff, eval_and, eval, eval]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- Strict upper bound on all variable indices appearing (free or bound) in `φ`. -/
def maxVar : Formula → Nat
  | le x y  => max x y + 1
  | bot     => 0
  | imp φ ψ => max (maxVar φ) (maxVar ψ)
  | all x φ => max (x + 1) (maxVar φ)
  | ex x φ  => max (x + 1) (maxVar φ)

/-- Check whether variable `v` occurs free in `φ`. -/
def isFree (v : Nat) : Formula → Bool
  | le x y  => v == x || v == y
  | bot     => false
  | imp φ ψ => isFree v φ || isFree v ψ
  | all x φ => if v == x then false else isFree v φ
  | ex x φ  => if v == x then false else isFree v φ

theorem isFree_false_of_ge {v : Nat} {φ : Formula} (h : maxVar φ ≤ v) :
    isFree v φ = false := by
  induction φ with
  | le x y =>
    simp only [maxVar] at h
    have hx : x < v := Nat.lt_of_le_of_lt (Nat.le_max_left x y) (Nat.lt_of_succ_le h)
    have hy : y < v := Nat.lt_of_le_of_lt (Nat.le_max_right x y) (Nat.lt_of_succ_le h)
    simp [isFree, Nat.ne_of_gt hx, Nat.ne_of_gt hy]
  | bot => rfl
  | imp φ ψ ih1 ih2 =>
    simp only [maxVar] at h
    simp [isFree, ih1 (Nat.le_trans (Nat.le_max_left _ _) h),
          ih2 (Nat.le_trans (Nat.le_max_right _ _) h)]
  | all x φ ih =>
    simp only [maxVar] at h
    have hφ := ih (Nat.le_trans (Nat.le_max_right _ _) h)
    simp only [isFree]
    split
    · rfl
    · exact hφ
  | ex x φ ih =>
    simp only [maxVar] at h
    have hφ := ih (Nat.le_trans (Nat.le_max_right _ _) h)
    simp only [isFree]
    split
    · rfl
    · exact hφ

theorem eval_congr {D : Type} (leR : D → D → Prop) (φ : Formula) (ρ₁ ρ₂ : Nat → D)
    (h : ∀ v, isFree v φ = true → ρ₁ v = ρ₂ v) :
    eval leR φ ρ₁ ↔ eval leR φ ρ₂ := by
  induction φ generalizing ρ₁ ρ₂ with
  | le x y =>
    have hx := h x (by simp [isFree])
    have hy := h y (by simp [isFree])
    simp [eval, hx, hy]
  | bot => simp [eval]
  | imp φ ψ ih1 ih2 =>
    have h1 := ih1 ρ₁ ρ₂ (fun v hv => h v (by simp [isFree, hv]))
    have h2 := ih2 ρ₁ ρ₂ (fun v hv => h v (by simp [isFree, hv]))
    simp [eval, h1, h2]
  | all x φ ih =>
    simp only [eval]
    constructor <;> intro ha a
    · exact (ih _ _ (fun v hv => by
        simp only [update]
        split
        · rfl
        · rename_i hne
          exact h v (by simp [isFree, hne, hv]))).mp (ha a)
    · exact (ih _ _ (fun v hv => by
        simp only [update]
        split
        · rfl
        · rename_i hne
          exact h v (by simp [isFree, hne, hv]))).mpr (ha a)
  | ex x φ ih =>
    simp only [eval]
    constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
    · exact (ih _ _ (fun v hv => by
        simp only [update]
        split
        · rfl
        · rename_i hne
          exact h v (by simp [isFree, hne, hv]))).mp ha
    · exact (ih _ _ (fun v hv => by
        simp only [update]
        split
        · rfl
        · rename_i hne
          exact h v (by simp [isFree, hne, hv]))).mpr ha

theorem eval_update_not_free {D : Type} (leR : D → D → Prop) (φ : Formula)
    (x : Nat) (a : D) (ρ : Nat → D) (h : isFree x φ = false) :
    eval leR φ (update ρ x a) ↔ eval leR φ ρ := by
  apply eval_congr
  intro v hv
  simp only [update]
  grind

/-- Rename free occurrences of `old` to `new` (capture-free when `maxVar φ ≤ new`). -/
def substFree (old new : Nat) : Formula → Formula
  | le x y  => le (if x = old then new else x) (if y = old then new else y)
  | bot     => bot
  | imp φ ψ => imp (substFree old new φ) (substFree old new ψ)
  | all x φ => if x = old then all x φ else all x (substFree old new φ)
  | ex x φ  => if x = old then ex x φ else ex x (substFree old new φ)

/-- Structural size of a formula (invariant under `substFree`). -/
def size : Formula → Nat
  | le _ _  => 1
  | bot     => 1
  | imp φ ψ => size φ + size ψ + 1
  | all _ φ => size φ + 1
  | ex _ φ  => size φ + 1

theorem size_substFree (old new : Nat) (φ : Formula) :
    (substFree old new φ).size = φ.size := by
  induction φ with
  | le _ _ => rfl
  | bot => rfl
  | imp φ ψ ih1 ih2 => simp [substFree, size, ih1, ih2]
  | all x φ ih =>
    simp only [substFree]
    split <;> simp [size, ih]
  | ex x φ ih =>
    simp only [substFree]
    split <;> simp [size, ih]

theorem eval_substFree_fresh {D : Type} (leR : D → D → Prop)
    (φ : Formula) (old new : Nat) (hfresh : maxVar φ ≤ new) (ρ : Nat → D) :
    eval leR (substFree old new φ) ρ ↔ eval leR φ (update ρ old (ρ new)) := by
  induction φ generalizing ρ with
  | le x y =>
    simp only [substFree, eval, update]
    by_cases hx : x = old <;> by_cases hy : y = old <;> simp [hx, hy]
  | bot => simp [substFree, eval]
  | imp φ ψ ih1 ih2 =>
    simp only [maxVar] at hfresh
    have h1 := ih1 (Nat.le_trans (Nat.le_max_left _ _) hfresh) ρ
    have h2 := ih2 (Nat.le_trans (Nat.le_max_right _ _) hfresh) ρ
    simp [substFree, eval, h1, h2]
  | all x φ ih =>
    simp only [maxVar] at hfresh
    have hxn : x ≠ new := Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left _ _) hfresh))
    have hφ := Nat.le_trans (Nat.le_max_right _ _) hfresh
    simp only [substFree]
    by_cases hxo : x = old
    · subst hxo
      simp only [↓reduceIte, eval]
      constructor <;> intro ha a <;>
        exact (eval_congr leR φ _ _ (fun v _ => by
          simp only [update]
          by_cases hvx : v = x <;> simp [hvx])).mp (ha a)
    · simp only [hxo, ↓reduceIte, eval]
      constructor <;> intro ha a
      · have hstep := (ih hφ (update ρ x a)).mp (ha a)
        exact (eval_congr leR φ _ _ (fun v _ => by
          simp only [update]
          by_cases hvx : v = x
          · subst hvx; simp [hxo]
          · by_cases hvo : v = old
            · subst hvo; simp [hvx, Ne.symm hxn]
            · simp [hvx, hvo])).mp hstep
      · refine (ih hφ (update ρ x a)).mpr ?_
        exact (eval_congr leR φ _ _ (fun v _ => by
          simp only [update]
          by_cases hvx : v = x
          · subst hvx; simp [hxo]
          · by_cases hvo : v = old
            · subst hvo; simp [hvx, Ne.symm hxn]
            · simp [hvx, hvo])).mpr (ha a)
  | ex x φ ih =>
    simp only [maxVar] at hfresh
    have hxn : x ≠ new := Nat.ne_of_lt (Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left _ _) hfresh))
    have hφ := Nat.le_trans (Nat.le_max_right _ _) hfresh
    simp only [substFree]
    by_cases hxo : x = old
    · subst hxo
      simp only [↓reduceIte, eval]
      constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;>
        exact (eval_congr leR φ _ _ (fun v _ => by
          simp only [update]
          by_cases hvx : v = x <;> simp [hvx])).mp ha
    · simp only [hxo, ↓reduceIte, eval]
      constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
      · have hstep := (ih hφ (update ρ x a)).mp ha
        exact (eval_congr leR φ _ _ (fun v _ => by
          simp only [update]
          by_cases hvx : v = x
          · subst hvx; simp [hxo]
          · by_cases hvo : v = old
            · subst hvo; simp [hvx, Ne.symm hxn]
            · simp [hvx, hvo])).mp hstep
      · refine (ih hφ (update ρ x a)).mpr ?_
        exact (eval_congr leR φ _ _ (fun v _ => by
          simp only [update]
          by_cases hvx : v = x
          · subst hvx; simp [hxo]
          · by_cases hvo : v = old
            · subst hvo; simp [hvx, Ne.symm hxn]
            · simp [hvx, hvo])).mpr ha

/-- Quantifier-free predicate on `Formula`. -/
def isQF : Formula → Prop
  | le _ _  => True
  | bot     => True
  | imp φ ψ => isQF φ ∧ isQF ψ
  | all _ _ => False
  | ex _ _  => False

/--
  Unified literal prenex quantifier-alternation predicate on `Formula`:
  - `Prenex true  n φ` means `PrenexSigma n φ` (≤ n alternating blocks, starting with `∃`)
  - `Prenex false n φ` means `PrenexPi    n φ` (≤ n alternating blocks, starting with `∀`)
-/
inductive Prenex : Bool → Nat → Formula → Prop where
  | qf   : ∀ {pol φ}, isQF φ → Prenex pol 0 φ
  | lift : ∀ {pol n φ}, Prenex (!pol) n φ → Prenex pol (n + 1) φ
  | ex   : ∀ {n x φ}, Prenex true (n + 1) φ → Prenex true (n + 1) (Formula.ex x φ)
  | all  : ∀ {n x φ}, Prenex false (n + 1) φ → Prenex false (n + 1) (Formula.all x φ)

abbrev PrenexSigma (n : Nat) (φ : Formula) : Prop := Prenex true n φ
abbrev PrenexPi (n : Nat) (φ : Formula) : Prop := Prenex false n φ

/-- Semantic equivalence over every nonempty structure `(D, leR)`. -/
def Equiv (φ ψ : Formula) : Prop :=
  ∀ (D : Type) [Nonempty D] (leR : D → D → Prop) (ρ : Nat → D),
    eval leR φ ρ ↔ eval leR ψ ρ

theorem Equiv.refl (φ : Formula) : Equiv φ φ := fun _ _ _ _ => Iff.rfl

theorem Equiv.symm {φ ψ : Formula} (h : Equiv φ ψ) : Equiv ψ φ :=
  fun D _ leR ρ => (h D leR ρ).symm

theorem Equiv.trans {φ ψ χ : Formula} (h1 : Equiv φ ψ) (h2 : Equiv ψ χ) : Equiv φ χ :=
  fun D _ leR ρ => (h1 D leR ρ).trans (h2 D leR ρ)

theorem Equiv.imp {φ₁ φ₂ ψ₁ ψ₂ : Formula} (h1 : Equiv φ₁ φ₂) (h2 : Equiv ψ₁ ψ₂) :
    Equiv (Formula.imp φ₁ ψ₁) (Formula.imp φ₂ ψ₂) := by
  intro D _ leR ρ
  simp only [eval]
  exact imp_congr (h1 D leR ρ) (h2 D leR ρ)

theorem Equiv.neg {φ ψ : Formula} (h : Equiv φ ψ) :
    Equiv (Formula.neg φ) (Formula.neg ψ) :=
  Equiv.imp h (Equiv.refl Formula.bot)

theorem Equiv.and {φ₁ φ₂ ψ₁ ψ₂ : Formula} (h1 : Equiv φ₁ φ₂) (h2 : Equiv ψ₁ ψ₂) :
    Equiv (Formula.and φ₁ ψ₁) (Formula.and φ₂ ψ₂) :=
  Equiv.neg (Equiv.imp h1 (Equiv.neg h2))

theorem Equiv.or {φ₁ φ₂ ψ₁ ψ₂ : Formula} (h1 : Equiv φ₁ φ₂) (h2 : Equiv ψ₁ ψ₂) :
    Equiv (Formula.or φ₁ ψ₁) (Formula.or φ₂ ψ₂) :=
  Equiv.imp (Equiv.neg h1) h2

theorem Equiv.all {x : Nat} {φ ψ : Formula} (h : Equiv φ ψ) :
    Equiv (Formula.all x φ) (Formula.all x ψ) := by
  intro D _ leR ρ
  simp only [eval]
  exact forall_congr' (fun a => h D leR (update ρ x a))

theorem Equiv.ex {x : Nat} {φ ψ : Formula} (h : Equiv φ ψ) :
    Equiv (Formula.ex x φ) (Formula.ex x ψ) := by
  intro D _ leR ρ
  simp only [eval]
  exact exists_congr (fun a => h D leR (update ρ x a))

/-- Semantic class membership: equivalent over all nonempty structures to a literal prenex formula. -/
def InSigma (n : Nat) (φ : Formula) : Prop :=
  ∃ p : Formula, PrenexSigma n p ∧ Equiv φ p

def InPi (n : Nat) (φ : Formula) : Prop :=
  ∃ p : Formula, PrenexPi n p ∧ Equiv φ p

theorem isQF_substFree {φ : Formula} {old new : Nat} (h : isQF φ) :
    isQF (substFree old new φ) := by
  induction φ with
  | le _ _ => trivial
  | bot => trivial
  | imp φ ψ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | all _ _ => exact False.elim h
  | ex _ _ => exact False.elim h

theorem prenex_substFree {pol : Bool} {n : Nat} {φ : Formula} {old new : Nat}
    (h : Prenex pol n φ) : Prenex pol n (substFree old new φ) := by
  induction h with
  | qf hqf => exact .qf (isQF_substFree hqf)
  | lift _ ih => exact .lift ih
  | ex _ ih =>
    simp only [substFree]
    split
    · exact .ex ‹_›
    · exact .ex ih
  | all _ ih =>
    simp only [substFree]
    split
    · exact .all ‹_›
    · exact .all ih

/-- Pull `¬` through literal prenex formulas, flipping polarity `pol ↦ !pol`. -/
def prenexNeg : Formula → Formula
  | Formula.all x φ => Formula.ex x (prenexNeg φ)
  | Formula.ex x φ  => Formula.all x (prenexNeg φ)
  | φ               => Formula.neg φ

theorem prenexNeg_sound {pol : Bool} {n : Nat} {φ : Formula}
    (h : Prenex pol n φ) :
    Prenex (!pol) n (prenexNeg φ) ∧ Equiv (Formula.neg φ) (prenexNeg φ) := by
  induction h with
  | @qf pol φ hqf =>
    have hneg : prenexNeg φ = Formula.neg φ := by
      cases φ <;> first | rfl | exact False.elim hqf
    rw [hneg]
    exact ⟨.qf ⟨hqf, trivial⟩, Equiv.refl _⟩
  | @lift pol n φ _ ih =>
    rcases ih with ⟨hp, heq⟩
    exact ⟨.lift hp, heq⟩
  | @ex n x ψ _ ih =>
    rcases ih with ⟨hpi, heq⟩
    refine ⟨.all hpi, fun D _ leR ρ => ?_⟩
    rw [eval_neg, eval, prenexNeg, eval]
    constructor
    · intro hne a
      exact (heq D leR (update ρ x a)).mp (by
        rw [eval_neg]
        intro ha
        exact hne ⟨a, ha⟩)
    · rintro ha ⟨a, hψ⟩
      have hna := (heq D leR (update ρ x a)).mpr (ha a)
      rw [eval_neg] at hna
      exact hna hψ
  | @all n x ψ _ ih =>
    rcases ih with ⟨hsig, heq⟩
    refine ⟨.ex hsig, fun D _ leR ρ => ?_⟩
    rw [eval_neg, eval, prenexNeg, eval]
    constructor
    · intro hna
      exact Classical.byContradiction fun hne => hna fun a =>
        Classical.byContradiction fun hnψ =>
          hne ⟨a, (heq D leR (update ρ x a)).mp (by rw [eval_neg]; exact hnψ)⟩
    · rintro ⟨a, hneg⟩ hall
      have hna := (heq D leR (update ρ x a)).mpr hneg
      rw [eval_neg] at hna
      exact hna (hall a)

theorem prenexNeg_sigma {n : Nat} {φ : Formula} (h : PrenexSigma n φ) :
    PrenexPi n (prenexNeg φ) ∧ Equiv (Formula.neg φ) (prenexNeg φ) :=
  prenexNeg_sound h

theorem prenexNeg_pi {n : Nat} {φ : Formula} (h : PrenexPi n φ) :
    PrenexSigma n (prenexNeg φ) ∧ Equiv (Formula.neg φ) (prenexNeg φ) :=
  prenexNeg_sound h

theorem inSigma_qf {φ : Formula} (h : isQF φ) : InSigma 0 φ :=
  ⟨φ, .qf h, Equiv.refl φ⟩

theorem inPi_qf {φ : Formula} (h : isQF φ) : InPi 0 φ :=
  ⟨φ, .qf h, Equiv.refl φ⟩

theorem inSigma_lift {n : Nat} {φ : Formula} (h : InPi n φ) : InSigma (n + 1) φ :=
  let ⟨p, hp, heq⟩ := h
  ⟨p, .lift hp, heq⟩

theorem inPi_lift {n : Nat} {φ : Formula} (h : InSigma n φ) : InPi (n + 1) φ :=
  let ⟨p, hp, heq⟩ := h
  ⟨p, .lift hp, heq⟩

theorem inSigma_ex {n x : Nat} {φ : Formula} (h : InSigma (n + 1) φ) :
    InSigma (n + 1) (Formula.ex x φ) :=
  let ⟨p, hp, heq⟩ := h
  ⟨Formula.ex x p, .ex hp, Equiv.ex heq⟩

theorem inPi_all {n x : Nat} {φ : Formula} (h : InPi (n + 1) φ) :
    InPi (n + 1) (Formula.all x φ) :=
  let ⟨p, hp, heq⟩ := h
  ⟨Formula.all x p, .all hp, Equiv.all heq⟩

theorem inSigma_neg {n : Nat} {φ : Formula} (h : InPi n φ) :
    InSigma n (Formula.neg φ) :=
  let ⟨p, hp, heq⟩ := h
  let ⟨hsig, hneg⟩ := prenexNeg_pi hp
  ⟨prenexNeg p, hsig, (Equiv.neg heq).trans hneg⟩

theorem inPi_neg {n : Nat} {φ : Formula} (h : InSigma n φ) :
    InPi n (Formula.neg φ) :=
  let ⟨p, hp, heq⟩ := h
  let ⟨hpi, hneg⟩ := prenexNeg_sigma hp
  ⟨prenexNeg p, hpi, (Equiv.neg heq).trans hneg⟩

theorem equiv_ex_fresh {x y : Nat} {φ : Formula} (hfresh : maxVar φ ≤ y) :
    Equiv (Formula.ex x φ) (Formula.ex y (substFree x y φ)) := by
  intro D _ leR ρ
  simp only [eval]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
  · refine (eval_substFree_fresh leR φ x y hfresh (update ρ y a)).mpr ?_
    refine (eval_congr leR φ _ _ ?_).mp ha
    intro v hv
    simp only [update]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hvy : v ≠ y := by
        intro heq; subst heq
        rw [isFree_false_of_ge hfresh] at hv
        exact Bool.noConfusion hv
      simp [hvx, hvy]
  · have hstep := (eval_substFree_fresh leR φ x y hfresh (update ρ y a)).mp ha
    refine (eval_congr leR φ _ _ ?_).mp hstep
    intro v hv
    simp only [update]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hvy : v ≠ y := by
        intro heq; subst heq
        rw [isFree_false_of_ge hfresh] at hv
        exact Bool.noConfusion hv
      simp [hvx, hvy]

theorem equiv_all_fresh {x y : Nat} {φ : Formula} (hfresh : maxVar φ ≤ y) :
    Equiv (Formula.all x φ) (Formula.all y (substFree x y φ)) := by
  intro D _ leR ρ
  simp only [eval]
  constructor <;> intro ha a
  · refine (eval_substFree_fresh leR φ x y hfresh (update ρ y a)).mpr ?_
    refine (eval_congr leR φ _ _ ?_).mp (ha a)
    intro v hv
    simp only [update]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hvy : v ≠ y := by
        intro heq; subst heq
        rw [isFree_false_of_ge hfresh] at hv
        exact Bool.noConfusion hv
      simp [hvx, hvy]
  · have hstep := (eval_substFree_fresh leR φ x y hfresh (update ρ y a)).mp (ha a)
    refine (eval_congr leR φ _ _ ?_).mp hstep
    intro v hv
    simp only [update]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hvy : v ≠ y := by
        intro heq; subst heq
        rw [isFree_false_of_ge hfresh] at hv
        exact Bool.noConfusion hv
      simp [hvx, hvy]

theorem equiv_and_ex_left {x : Nat} {φ ψ : Formula} (h : isFree x ψ = false) :
    Equiv (Formula.and (Formula.ex x φ) ψ) (Formula.ex x (Formula.and φ ψ)) := by
  intro D _ leR ρ
  rw [eval_and, eval, eval]
  constructor
  · rintro ⟨⟨a, ha⟩, hψ⟩
    exact ⟨a, (eval_and leR φ ψ _).mpr ⟨ha, (eval_update_not_free leR ψ x a ρ h).mpr hψ⟩⟩
  · rintro ⟨a, hab⟩
    rcases (eval_and leR φ ψ _).mp hab with ⟨ha, hψ⟩
    exact ⟨⟨a, ha⟩, (eval_update_not_free leR ψ x a ρ h).mp hψ⟩

theorem equiv_and_ex_right {x : Nat} {φ ψ : Formula} (h : isFree x φ = false) :
    Equiv (Formula.and φ (Formula.ex x ψ)) (Formula.ex x (Formula.and φ ψ)) := by
  intro D _ leR ρ
  rw [eval_and, eval, eval]
  constructor
  · rintro ⟨hφ, ⟨a, ha⟩⟩
    exact ⟨a, (eval_and leR φ ψ _).mpr ⟨(eval_update_not_free leR φ x a ρ h).mpr hφ, ha⟩⟩
  · rintro ⟨a, hab⟩
    rcases (eval_and leR φ ψ _).mp hab with ⟨hφ, ha⟩
    exact ⟨(eval_update_not_free leR φ x a ρ h).mp hφ, ⟨a, ha⟩⟩

theorem equiv_and_all_left {x : Nat} {φ ψ : Formula} (h : isFree x ψ = false) :
    Equiv (Formula.and (Formula.all x φ) ψ) (Formula.all x (Formula.and φ ψ)) := by
  intro D hne leR ρ
  rw [eval_and, eval, eval]
  constructor
  · rintro ⟨ha, hψ⟩ a
    exact (eval_and leR φ ψ _).mpr ⟨ha a, (eval_update_not_free leR ψ x a ρ h).mpr hψ⟩
  · intro hall
    constructor
    · intro a
      exact ((eval_and leR φ ψ _).mp (hall a)).1
    · rcases hne with ⟨a0⟩
      exact (eval_update_not_free leR ψ x a0 ρ h).mp ((eval_and leR φ ψ _).mp (hall a0)).2

theorem equiv_and_all_right {x : Nat} {φ ψ : Formula} (h : isFree x φ = false) :
    Equiv (Formula.and φ (Formula.all x ψ)) (Formula.all x (Formula.and φ ψ)) := by
  intro D hne leR ρ
  rw [eval_and, eval, eval]
  constructor
  · rintro ⟨hφ, ha⟩ a
    exact (eval_and leR φ ψ _).mpr ⟨(eval_update_not_free leR φ x a ρ h).mpr hφ, ha a⟩
  · intro hall
    constructor
    · rcases hne with ⟨a0⟩
      exact (eval_update_not_free leR φ x a0 ρ h).mp ((eval_and leR φ ψ _).mp (hall a0)).1
    · intro a
      exact ((eval_and leR φ ψ _).mp (hall a)).2

/--
  Core prenex conjunction merging theorem:
  for every `n`, both `PrenexSigma n` and `PrenexPi n` are closed under conjunction
  up to semantic equivalence over all nonempty structures.
-/
theorem prenex_and_closed : ∀ (n : Nat),
    (∀ {φ ψ}, PrenexSigma n φ → PrenexSigma n ψ → InSigma n (Formula.and φ ψ)) ∧
    (∀ {φ ψ}, PrenexPi n φ → PrenexPi n ψ → InPi n (Formula.and φ ψ)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro φ ψ hφ hψ
      cases hφ with
      | qf h1 =>
        cases hψ with
        | qf h2 =>
          exact inSigma_qf ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩
    · intro φ ψ hφ hψ
      cases hφ with
      | qf h1 =>
        cases hψ with
        | qf h2 =>
          exact inPi_qf ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩
  | succ n ih =>
    constructor
    · suffices hmain : ∀ (k : Nat) (φ ψ : Formula), φ.size + ψ.size ≤ k →
          PrenexSigma (n + 1) φ → PrenexSigma (n + 1) ψ → InSigma (n + 1) (Formula.and φ ψ) by
        intro φ ψ hφ hψ
        exact hmain (φ.size + ψ.size) φ ψ (Nat.le_refl _) hφ hψ
      intro k
      induction k with
      | zero =>
        intro φ ψ hk
        have hpos : 0 < φ.size := by cases φ <;> simp [size]
        omega
      | succ k ihk =>
        intro φ ψ hk hφ hψ
        cases hφ with
        | @ex _ x φ' hφ' =>
          let z := max (maxVar φ') (maxVar ψ)
          have hfreshφ : maxVar φ' ≤ z := Nat.le_max_left _ _
          have hfreshψ : isFree z ψ = false := isFree_false_of_ge (Nat.le_max_right _ _)
          have hsub : PrenexSigma (n + 1) (substFree x z φ') := prenex_substFree hφ'
          have hsz : (substFree x z φ').size + ψ.size ≤ k := by
            rw [size_substFree]
            simp only [size] at hk
            omega
          rcases ihk (substFree x z φ') ψ hsz hsub hψ with ⟨p, hp, heq⟩
          refine ⟨Formula.ex z p, .ex hp, ?_⟩
          exact (Equiv.and (equiv_ex_fresh hfreshφ) (Equiv.refl ψ)).trans
                ((equiv_and_ex_left hfreshψ).trans (Equiv.ex heq))
        | lift hφpi =>
          cases hψ with
          | @ex _ y ψ' hψ' =>
            let z := max (maxVar φ) (maxVar ψ')
            have hfreshφ : isFree z φ = false := isFree_false_of_ge (Nat.le_max_left _ _)
            have hfreshψ : maxVar ψ' ≤ z := Nat.le_max_right _ _
            have hsub : PrenexSigma (n + 1) (substFree y z ψ') := prenex_substFree hψ'
            have hsz : φ.size + (substFree y z ψ').size ≤ k := by
              rw [size_substFree]
              simp only [size] at hk
              omega
            rcases ihk φ (substFree y z ψ') hsz (.lift hφpi) hsub with ⟨p, hp, heq⟩
            refine ⟨Formula.ex z p, .ex hp, ?_⟩
            exact (Equiv.and (Equiv.refl φ) (equiv_ex_fresh hfreshψ)).trans
                  ((equiv_and_ex_right hfreshφ).trans (Equiv.ex heq))
          | lift hψpi =>
            exact inSigma_lift (ih.2 hφpi hψpi)
    · suffices hmain : ∀ (k : Nat) (φ ψ : Formula), φ.size + ψ.size ≤ k →
          PrenexPi (n + 1) φ → PrenexPi (n + 1) ψ → InPi (n + 1) (Formula.and φ ψ) by
        intro φ ψ hφ hψ
        exact hmain (φ.size + ψ.size) φ ψ (Nat.le_refl _) hφ hψ
      intro k
      induction k with
      | zero =>
        intro φ ψ hk
        have hpos : 0 < φ.size := by cases φ <;> simp [size]
        omega
      | succ k ihk =>
        intro φ ψ hk hφ hψ
        cases hφ with
        | @all _ x φ' hφ' =>
          let z := max (maxVar φ') (maxVar ψ)
          have hfreshφ : maxVar φ' ≤ z := Nat.le_max_left _ _
          have hfreshψ : isFree z ψ = false := isFree_false_of_ge (Nat.le_max_right _ _)
          have hsub : PrenexPi (n + 1) (substFree x z φ') := prenex_substFree hφ'
          have hsz : (substFree x z φ').size + ψ.size ≤ k := by
            rw [size_substFree]
            simp only [size] at hk
            omega
          rcases ihk (substFree x z φ') ψ hsz hsub hψ with ⟨p, hp, heq⟩
          refine ⟨Formula.all z p, .all hp, ?_⟩
          exact (Equiv.and (equiv_all_fresh hfreshφ) (Equiv.refl ψ)).trans
                ((equiv_and_all_left hfreshψ).trans (Equiv.all heq))
        | lift hφsig =>
          cases hψ with
          | @all _ y ψ' hψ' =>
            let z := max (maxVar φ) (maxVar ψ')
            have hfreshφ : isFree z φ = false := isFree_false_of_ge (Nat.le_max_left _ _)
            have hfreshψ : maxVar ψ' ≤ z := Nat.le_max_right _ _
            have hsub : PrenexPi (n + 1) (substFree y z ψ') := prenex_substFree hψ'
            have hsz : φ.size + (substFree y z ψ').size ≤ k := by
              rw [size_substFree]
              simp only [size] at hk
              omega
            rcases ihk φ (substFree y z ψ') hsz (.lift hφsig) hsub with ⟨p, hp, heq⟩
            refine ⟨Formula.all z p, .all hp, ?_⟩
            exact (Equiv.and (Equiv.refl φ) (equiv_all_fresh hfreshψ)).trans
                  ((equiv_and_all_right hfreshφ).trans (Equiv.all heq))
          | lift hψsig =>
            exact inPi_lift (ih.1 hφsig hψsig)

theorem inSigma_and {n : Nat} {φ ψ : Formula} (hφ : InSigma n φ) (hψ : InSigma n ψ) :
    InSigma n (Formula.and φ ψ) := by
  rcases hφ with ⟨p, hp, heqp⟩
  rcases hψ with ⟨q, hq, heqq⟩
  rcases (prenex_and_closed n).1 hp hq with ⟨r, hr, heqr⟩
  exact ⟨r, hr, (Equiv.and heqp heqq).trans heqr⟩

theorem inPi_and {n : Nat} {φ ψ : Formula} (hφ : InPi n φ) (hψ : InPi n ψ) :
    InPi n (Formula.and φ ψ) := by
  rcases hφ with ⟨p, hp, heqp⟩
  rcases hψ with ⟨q, hq, heqq⟩
  rcases (prenex_and_closed n).2 hp hq with ⟨r, hr, heqr⟩
  exact ⟨r, hr, (Equiv.and heqp heqq).trans heqr⟩

theorem equiv_or_demorgan (φ ψ : Formula) :
    Equiv (Formula.or φ ψ) (Formula.neg (Formula.and (Formula.neg φ) (Formula.neg ψ))) := by
  intro D _ leR ρ
  rw [eval_or, eval_neg, eval_and, eval_neg, eval_neg]
  grind

theorem inSigma_equiv {n : Nat} {φ ψ : Formula} (heq : Equiv φ ψ) (h : InSigma n ψ) :
    InSigma n φ :=
  let ⟨p, hp, hpq⟩ := h
  ⟨p, hp, heq.trans hpq⟩

theorem inPi_equiv {n : Nat} {φ ψ : Formula} (heq : Equiv φ ψ) (h : InPi n ψ) :
    InPi n φ :=
  let ⟨p, hp, hpq⟩ := h
  ⟨p, hp, heq.trans hpq⟩

theorem inSigma_or {n : Nat} {φ ψ : Formula} (hφ : InSigma n φ) (hψ : InSigma n ψ) :
    InSigma n (Formula.or φ ψ) :=
  inSigma_equiv (equiv_or_demorgan φ ψ) (inSigma_neg (inPi_and (inPi_neg hφ) (inPi_neg hψ)))

theorem inPi_or {n : Nat} {φ ψ : Formula} (hφ : InPi n φ) (hψ : InPi n ψ) :
    InPi n (Formula.or φ ψ) :=
  inPi_equiv (equiv_or_demorgan φ ψ) (inPi_neg (inSigma_and (inSigma_neg hφ) (inSigma_neg hψ)))

theorem equiv_imp_or (φ ψ : Formula) :
    Equiv (Formula.imp φ ψ) (Formula.or (Formula.neg φ) ψ) := by
  intro D _ leR ρ
  rw [eval, eval_or, eval_neg]
  grind

theorem inSigma_imp {n : Nat} {φ ψ : Formula} (hφ : InPi n φ) (hψ : InSigma n ψ) :
    InSigma n (Formula.imp φ ψ) :=
  inSigma_equiv (equiv_imp_or φ ψ) (inSigma_or (inSigma_neg hφ) hψ)

theorem inPi_imp {n : Nat} {φ ψ : Formula} (hφ : InSigma n φ) (hψ : InPi n ψ) :
    InPi n (Formula.imp φ ψ) :=
  inPi_equiv (equiv_imp_or φ ψ) (inPi_or (inPi_neg hφ) hψ)

theorem prenex_mono {pol : Bool} {k : Nat} {q : Formula} (h : Prenex pol k q) :
    Prenex pol (k + 1) q := by
  induction h with
  | qf hqf => exact .lift (.qf hqf)
  | lift _ ih => exact .lift ih
  | ex _ ih => exact .ex ih
  | all _ ih => exact .all ih

theorem inSigma_mono {n : Nat} {φ : Formula} (h : InSigma n φ) : InSigma (n + 1) φ :=
  let ⟨p, hp, heq⟩ := h
  ⟨p, prenex_mono hp, heq⟩

theorem inPi_mono {n : Nat} {φ : Formula} (h : InPi n φ) : InPi (n + 1) φ :=
  let ⟨p, hp, heq⟩ := h
  ⟨p, prenex_mono hp, heq⟩

theorem inSigma_exList {n : Nat} {vs : List Nat} {φ : Formula} (h : InSigma (n + 1) φ) :
    InSigma (n + 1) (Formula.exList vs φ) := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact inSigma_ex ih

theorem inPi_allList {n : Nat} {vs : List Nat} {φ : Formula} (h : InPi (n + 1) φ) :
    InPi (n + 1) (Formula.allList vs φ) := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact inPi_all ih

theorem inSigma_andList {n : Nat} {φs : List Formula} (h : ∀ φ ∈ φs, InSigma n φ) :
    InSigma n (Formula.andList φs) := by
  induction φs with
  | nil =>
    have h0 : InSigma 0 Formula.top := inSigma_qf ⟨trivial, trivial⟩
    clear h
    induction n with
    | zero => exact h0
    | succ k ih => exact inSigma_mono ih
  | cons φ φs ih =>
    cases φs with
    | nil => exact h φ (by simp)
    | cons ψ ψs =>
      exact inSigma_and (h φ (by simp)) (ih (fun χ hχ => h χ (by simp [hχ])))

theorem inPi_andList {n : Nat} {φs : List Formula} (h : ∀ φ ∈ φs, InPi n φ) :
    InPi n (Formula.andList φs) := by
  induction φs with
  | nil =>
    have h0 : InPi 0 Formula.top := inPi_qf ⟨trivial, trivial⟩
    clear h
    induction n with
    | zero => exact h0
    | succ k ih => exact inPi_mono ih
  | cons φ φs ih =>
    cases φs with
    | nil => exact h φ (by simp)
    | cons ψ ψs =>
      exact inPi_and (h φ (by simp)) (ih (fun χ hχ => h χ (by simp [hχ])))

/-! ### Free-variable characterization lemmas (`isFree`) -/

theorem isFree_le_iff (v x y : Nat) :
    isFree v (le x y) = true ↔ v = x ∨ v = y := by
  simp [isFree]

theorem isFree_neg_iff (v : Nat) (φ : Formula) :
    isFree v (neg φ) = true ↔ isFree v φ = true := by
  simp [neg, isFree]

theorem isFree_top_false (v : Nat) : isFree v top = false := rfl

theorem isFree_imp_iff (v : Nat) (φ ψ : Formula) :
    isFree v (imp φ ψ) = true ↔ isFree v φ = true ∨ isFree v ψ = true := by
  simp [isFree]

theorem isFree_or_iff (v : Nat) (φ ψ : Formula) :
    isFree v (or φ ψ) = true ↔ isFree v φ = true ∨ isFree v ψ = true := by
  simp [or, neg, isFree]

theorem isFree_and_iff (v : Nat) (φ ψ : Formula) :
    isFree v (and φ ψ) = true ↔ isFree v φ = true ∨ isFree v ψ = true := by
  simp [and, neg, isFree]

theorem isFree_all_iff (v x : Nat) (φ : Formula) :
    isFree v (all x φ) = true ↔ v ≠ x ∧ isFree v φ = true := by
  simp only [isFree]
  simp

theorem isFree_ex_iff (v x : Nat) (φ : Formula) :
    isFree v (ex x φ) = true ↔ v ≠ x ∧ isFree v φ = true := by
  simp only [isFree]
  simp

theorem isFree_allList_iff (v : Nat) (vs : List Nat) (φ : Formula) :
    isFree v (allList vs φ) = true ↔ v ∉ vs ∧ isFree v φ = true := by
  induction vs with
  | nil => simp [allList]
  | cons x xs ih =>
    have hstep : allList (x :: xs) φ = all x (allList xs φ) := rfl
    rw [hstep, isFree_all_iff, ih]
    simp only [List.mem_cons, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isFree_exList_iff (v : Nat) (vs : List Nat) (φ : Formula) :
    isFree v (exList vs φ) = true ↔ v ∉ vs ∧ isFree v φ = true := by
  induction vs with
  | nil => simp [exList]
  | cons x xs ih =>
    have hstep : exList (x :: xs) φ = ex x (exList xs φ) := rfl
    rw [hstep, isFree_ex_iff, ih]
    simp only [List.mem_cons, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isFree_andList_iff (v : Nat) (φs : List Formula) :
    isFree v (andList φs) = true ↔ ∃ φ ∈ φs, isFree v φ = true := by
  induction φs with
  | nil => simp [andList, isFree_top_false]
  | cons φ φs ih =>
    cases φs with
    | nil => simp [andList]
    | cons ψ ψs =>
      simp only [andList, isFree_and_iff]
      rw [ih]
      constructor
      · rintro (h | ⟨χ, hχ, hv⟩)
        · exact ⟨φ, by simp, h⟩
        · exact ⟨χ, List.mem_cons_of_mem φ hχ, hv⟩
      · rintro ⟨χ, hχ, hv⟩
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact Or.inl hv
        · exact Or.inr ⟨χ, hmem, hv⟩

end Formula
end TuringDelta6
