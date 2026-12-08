/-
  TuringDelta6/Semantics.lean

  End-to-end Tarski-evaluation semantic bridge connecting the literal pure-`{≤}`
  ASTs in `TuringDelta6/Delta6Formula.lean` (`Formula.eval P.le`) directly to:
    1. Exact order-theoretic semantics of every primitive (`fEq`, `fLt`, `fIsZero`,
       `fIsMin`, `fInIdeal`, `fInAtom`, `fLeJoin2`, `fLeJoin3`, `fRel2Pi`/`Sig`,
       `fRelPi`/`Sig`, `fPF`, `fBridgeGraph`, `fElemN`, `fElemM`);
    2. **Tarski Standardness Theorem (`eval_assign_standard_nat`)**:
       Any assignment `ρ` satisfying `Formula.eval P.le (Assign A mrdp s) ρ`
       (with `A.vars < s`) yields a genuine `Algebra.CodedArith`, hence its coded
       arithmetic universe `N` is provably isomorphic to standard `ℕ` via
       `CodedArith.is_standard`!
    3. **Tarski Graph-Isomorphism Theorem (`eval_assign_order_iso`)**:
       `Formula.eval P.le (Assign A mrdp s) ρ` directly induces a single-valued
       surjective order-isomorphism `f : CodedReal → I(ρ aI, ρ bI)` via
       `Algebra.graph_is_order_iso`!
    4. **Tarski Real-Preservation Theorem (`eval_extends_preserves_real_bits`)**:
       `Formula.eval P.le (Extends A1 A2 bpIota s) ρ` (using zero preservation,
       successor preservation on `N1`, `N1` single-valuedness, and membership
       preservation) forces `ι(numeral₁ k) = numeral₂ k` for all `k : ℕ`, hence
       `ι(X)` has the **exact same bit-set as `X`** (`k ∈_{M1} X ↔ k ∈_{M2} ι(X)`)
       and agrees on `f` (`f₂(ι(X)) = f₁(X)`)!
    5. **End-to-End Tarski Adequacy (`eval_phiSigma6_d_and_phiPi6_d_iff`)**:
       Connects `Formula.eval P.le (PhiSigma6_d mrdp n e) ρ` and
       `Formula.eval P.le (PhiPi6_d mrdp n e) ρ` directly through
       `one_round_persistence_elimination` to `ρ 0 = d`!

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringDelta6.Syntax
import TuringDelta6.Delta6Formula
import TuringDelta6.JumpRelation
import TuringDelta6.Algebra
import TuringDelta6.Persistence

namespace TuringDelta6
namespace Semantics

open Formula Delta6Formula JumpRelation Algebra Persistence

/-! ### 1. Degree Poset with Least Element `0` & List-Evaluation Helpers -/

/-- `DegreePoset` equipped with a least element `zero` (representing degree `0`). -/
structure DegreePosetZero (D : Type) extends DegreePoset D where
  zero    : D
  zero_le : ∀ x : D, le zero x

theorem eval_andList_iff {D : Type} (leR : D → D → Prop) (φs : List Formula) (ρ : Nat → D) :
    eval leR (andList φs) ρ ↔ ∀ φ ∈ φs, eval leR φ ρ := by
  induction φs with
  | nil => simp [andList, eval_top]
  | cons φ φs ih =>
    cases φs with
    | nil => simp [andList]
    | cons ψ ψs =>
      change eval leR (and φ (andList (ψ :: ψs))) ρ ↔ _
      rw [eval_and, ih]
      constructor
      · rintro ⟨h1, h2⟩ χ hχ
        rcases List.mem_cons.mp hχ with rfl | hmem
        · exact h1
        · exact h2 χ hmem
      · intro h
        exact ⟨h φ (by simp), fun χ hχ => h χ (List.mem_cons_of_mem φ hχ)⟩

theorem eval_andList_at {D : Type} {leR : D → D → Prop} {φs : List Formula} {ρ : Nat → D}
    (h : eval leR (andList φs) ρ) (i : Nat) (hi : i < φs.length) :
    eval leR (φs[i]'hi) ρ :=
  (eval_andList_iff leR φs ρ).mp h (φs[i]'hi) (List.getElem_mem hi)

theorem update_self {D : Type} (ρ : Nat → D) (x : Nat) (a : D) :
    update ρ x a x = a := by simp [update]

theorem update_ne {D : Type} (ρ : Nat → D) {x y : Nat} (h : y ≠ x) (a : D) :
    update ρ x a y = ρ y := by simp [update, h]

/-- Helper for reading `AssignParams.vars` membership bounds cleanly. -/
private theorem mem_vars_tag_pos' {A : AssignParams} {t : TagPair} (ht : t ∈ A.allTags) :
    t.pos ∈ A.vars := by
  simp only [AssignParams.vars, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inr ⟨t, ht, by simp [TagPair.vars]⟩))

private theorem mem_vars_tag_neg' {A : AssignParams} {t : TagPair} (ht : t ∈ A.allTags) :
    t.neg ∈ A.vars := by
  simp only [AssignParams.vars, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inr ⟨t, ht, by simp [TagPair.vars]⟩))

local macro "avLt" hA:ident : tactic =>
  `(tactic| (apply Nat.lt_of_lt_of_le ($hA _ (by first
    | exact mem_vars_tag_pos' (by simp [AssignParams.allTags])
    | exact mem_vars_tag_neg' (by simp [AssignParams.allTags])
    | (simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp)))))); omega))

/-! ### 2. Exact Tarski Semantics of All Pure-`{≤}` Primitives (Unconditional) -/

def IsMinimal {D : Type} (P : DegreePosetZero D) (x : D) : Prop :=
  x ≠ P.zero ∧ ∀ y : D, (P.le y x ∧ ¬ P.le x y) → y = P.zero

def InIdeal {D : Type} (P : DegreePosetZero D) (a b d : D) : Prop :=
  P.le d a ∧ P.le d b

def IsAtomOf {D : Type} (P : DegreePosetZero D) (a b x : D) : Prop :=
  InIdeal P a b x ∧ IsMinimal P x

theorem eval_fEq {D : Type} (P : DegreePosetZero D) (x y : Nat) (ρ : Nat → D) :
    eval P.le (fEq x y) ρ ↔ ρ x = ρ y := by
  rw [fEq, eval_and, eval, eval]
  exact ⟨fun ⟨h1, h2⟩ => P.le_antisymm h1 h2, fun h => h ▸ ⟨P.le_refl _, P.le_refl _⟩⟩

theorem eval_fLt {D : Type} (P : DegreePosetZero D) (x y : Nat) (ρ : Nat → D) :
    eval P.le (fLt x y) ρ ↔ P.le (ρ x) (ρ y) ∧ ¬ P.le (ρ y) (ρ x) := by
  rw [fLt, eval_and, eval_neg, eval, eval]

theorem eval_fIsZero {D : Type} (P : DegreePosetZero D) {x w : Nat} (hwx : w ≠ x) (ρ : Nat → D) :
    eval P.le (fIsZero x w) ρ ↔ ρ x = P.zero := by
  simp only [fIsZero, eval, update_ne _ (Ne.symm hwx), update_self]
  constructor
  · intro h; exact P.le_antisymm (h P.zero) (P.zero_le (ρ x))
  · intro h a; rw [h]; exact P.zero_le a

theorem eval_fNotZero {D : Type} (P : DegreePosetZero D) {x w : Nat} (hwx : w ≠ x) (ρ : Nat → D) :
    eval P.le (fNotZero x w) ρ ↔ ρ x ≠ P.zero := by
  rw [fNotZero, eval_neg, eval_fIsZero P hwx]

theorem eval_fIsMin {D : Type} (P : DegreePosetZero D) {x y w1 w2 : Nat}
    (hw1x : w1 ≠ x) (hyx : y ≠ x) (hw2y : w2 ≠ y) (ρ : Nat → D) :
    eval P.le (fIsMin x y w1 w2) ρ ↔ IsMinimal P (ρ x) := by
  rw [fIsMin, eval_and, eval_fNotZero P hw1x]
  simp only [eval]
  constructor
  · rintro ⟨hnez, hall⟩
    refine ⟨hnez, fun d hd => ?_⟩
    have h1 := hall d
    rw [eval_fLt P, update_self, update_ne _ (Ne.symm hyx), eval_fIsZero P hw2y, update_self] at h1
    exact h1 hd
  · rintro ⟨hnez, hall⟩
    refine ⟨hnez, fun d => ?_⟩
    rw [eval_fLt P, update_self, update_ne _ (Ne.symm hyx), eval_fIsZero P hw2y, update_self]
    exact hall d

theorem eval_fInIdeal {D : Type} (P : DegreePosetZero D) (d a b : Nat) (ρ : Nat → D) :
    eval P.le (fInIdeal d a b) ρ ↔ InIdeal P (ρ a) (ρ b) (ρ d) := by
  rw [fInIdeal, eval_and, eval, eval]; rfl

theorem eval_fInAtom {D : Type} (P : DegreePosetZero D) {x a b y w1 w2 : Nat}
    (hw1x : w1 ≠ x) (hyx : y ≠ x) (hw2y : w2 ≠ y) (ρ : Nat → D) :
    eval P.le (fInAtom x a b y w1 w2) ρ ↔ IsAtomOf P (ρ a) (ρ b) (ρ x) := by
  rw [fInAtom, eval_and, eval_fInIdeal, eval_fIsMin P hw1x hyx hw2y]; rfl

theorem eval_fLeJoin2 {D : Type} (P : DegreePosetZero D) {z a b w : Nat}
    (hwz : w ≠ z) (hwa : w ≠ a) (hwb : w ≠ b) (ρ : Nat → D) :
    eval P.le (fLeJoin2 z a b w) ρ ↔ P.le (ρ z) (P.join (ρ a) (ρ b)) := by
  simp only [fLeJoin2, eval, eval_and, update_ne _ (Ne.symm hwz),
             update_ne _ (Ne.symm hwa), update_ne _ (Ne.symm hwb), update_self]
  constructor
  · intro h; exact h (P.join (ρ a) (ρ b)) ⟨P.le_join_left _ _, P.le_join_right _ _⟩
  · intro h u ⟨ha, hb⟩; exact P.le_trans h (P.join_lub ha hb)

theorem eval_fLeJoin3 {D : Type} (P : DegreePosetZero D) {z a b c w : Nat}
    (hwz : w ≠ z) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) (ρ : Nat → D) :
    eval P.le (fLeJoin3 z a b c w) ρ ↔ P.le (ρ z) (P.join (P.join (ρ a) (ρ b)) (ρ c)) := by
  simp only [fLeJoin3, eval, eval_andList_iff]
  constructor
  · intro h
    have h1 := h (P.join (P.join (ρ a) (ρ b)) (ρ c))
    simp only [update_ne _ (Ne.symm hwz), update_self] at h1
    apply h1
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · simp only [eval, update_ne _ (Ne.symm hwa), update_self]
      exact P.le_trans (P.le_join_left _ _) (P.le_join_left _ _)
    · simp only [eval, update_ne _ (Ne.symm hwb), update_self]
      exact P.le_trans (P.le_join_right _ _) (P.le_join_left _ _)
    · simp only [eval, update_ne _ (Ne.symm hwc), update_self]
      exact P.le_join_right _ _
  · intro h u hall
    have ha : P.le (ρ a) u := by
      have := hall (le a w) (by simp)
      simp only [eval, update_ne _ (Ne.symm hwa), update_self] at this; exact this
    have hb : P.le (ρ b) u := by
      have := hall (le b w) (by simp)
      simp only [eval, update_ne _ (Ne.symm hwb), update_self] at this; exact this
    have hc : P.le (ρ c) u := by
      have := hall (le c w) (by simp)
      simp only [eval, update_ne _ (Ne.symm hwc), update_self] at this; exact this
    simp only [update_ne _ (Ne.symm hwz), update_self]
    exact P.le_trans h (P.join_lub (P.join_lub ha hb) hc)

def SemRel2Pi {D : Type} (P : DegreePosetZero D) (tag d0 d1 : D) : Prop :=
  P.le tag (P.join d0 d1)

def SemRel2Sig {D : Type} (P : DegreePosetZero D) (tag d0 d1 : D) : Prop :=
  ¬ P.le tag (P.join d0 d1)

def SemRel3Pi {D : Type} (P : DegreePosetZero D) (tag d0 d1 d2 : D) : Prop :=
  P.le tag (P.join (P.join d0 d1) d2)

def SemRel3Sig {D : Type} (P : DegreePosetZero D) (tag d0 d1 d2 : D) : Prop :=
  ¬ P.le tag (P.join (P.join d0 d1) d2)

theorem eval_fRel2Pi {D : Type} (P : DegreePosetZero D) {cR a0 b1 w : Nat}
    (hwc : w ≠ cR) (hwa : w ≠ a0) (hwb : w ≠ b1) (ρ : Nat → D) :
    eval P.le (fRel2Pi cR a0 b1 w) ρ ↔ SemRel2Pi P (ρ cR) (ρ a0) (ρ b1) :=
  eval_fLeJoin2 P hwc hwa hwb ρ

theorem eval_fRel2Sig {D : Type} (P : DegreePosetZero D) {cbarR a0 b1 w : Nat}
    (hwc : w ≠ cbarR) (hwa : w ≠ a0) (hwb : w ≠ b1) (ρ : Nat → D) :
    eval P.le (fRel2Sig cbarR a0 b1 w) ρ ↔ SemRel2Sig P (ρ cbarR) (ρ a0) (ρ b1) := by
  rw [fRel2Sig, eval_neg, eval_fLeJoin2 P hwc hwa hwb]; rfl

theorem eval_fRelPi {D : Type} (P : DegreePosetZero D) {cR a0 b1 c2 w : Nat}
    (hwc : w ≠ cR) (hwa : w ≠ a0) (hwb : w ≠ b1) (hwc2 : w ≠ c2) (ρ : Nat → D) :
    eval P.le (fRelPi cR a0 b1 c2 w) ρ ↔ SemRel3Pi P (ρ cR) (ρ a0) (ρ b1) (ρ c2) :=
  eval_fLeJoin3 P hwc hwa hwb hwc2 ρ

theorem eval_fRelSig {D : Type} (P : DegreePosetZero D) {cbarR a0 b1 c2 w : Nat}
    (hwc : w ≠ cbarR) (hwa : w ≠ a0) (hwb : w ≠ b1) (hwc2 : w ≠ c2) (ρ : Nat → D) :
    eval P.le (fRelSig cbarR a0 b1 c2 w) ρ ↔ SemRel3Sig P (ρ cbarR) (ρ a0) (ρ b1) (ρ c2) := by
  rw [fRelSig, eval_neg, eval_fLeJoin3 P hwc hwa hwb hwc2]; rfl

/-- Semantic `P_F(c ∨ d)` predicate. -/
def SemPF {D : Type} (P : DegreePosetZero D) (bF g0 g1 c d : D) : Prop :=
  P.le c bF ∧ P.le d bF ∧
  ∃ z : D, P.le z (P.join (P.join g0 c) d) ∧
           P.le z (P.join (P.join g1 c) d) ∧
           ¬ P.le z (P.join c d)

/-- Semantic `Σ₂` bridge graph `R(u, d)` for a `BridgeParams` block under `ρ`. -/
def SemBridge {D : Type} (P : DegreePosetZero D) (ρ : Nat → D) (bp : BridgeParams) (u d : D) : Prop :=
  ∃ c : D, InIdeal P (ρ bp.aC) (ρ bp.bC) c ∧
    P.le c (P.join u (ρ bp.p1)) ∧
    P.le d (P.join (ρ bp.h1) c) ∧
    SemPF P (ρ bp.bF) (ρ bp.g0) (ρ bp.g1) c d

/-- Semantic linked triple in `N` (resp. `M`). -/
def SemElemN {D : Type} (P : DegreePosetZero D) (A : AssignParams) (ρ : Nat → D) (d0 d1 d2 : D) : Prop :=
  IsAtomOf P (ρ A.aN0) (ρ A.bN0) d0 ∧
  IsAtomOf P (ρ A.aN1) (ρ A.bN1) d1 ∧
  IsAtomOf P (ρ A.aN2) (ρ A.bN2) d2 ∧
  SemRel2Pi P (ρ A.p01.pos) d0 d1 ∧
  SemRel2Pi P (ρ A.p02.pos) d0 d2

def SemElemM {D : Type} (P : DegreePosetZero D) (A : AssignParams) (ρ : Nat → D) (d0 d1 d2 : D) : Prop :=
  IsAtomOf P (ρ A.aM0) (ρ A.bM0) d0 ∧
  IsAtomOf P (ρ A.aM1) (ρ A.bM1) d1 ∧
  IsAtomOf P (ρ A.aM2) (ρ A.bM2) d2 ∧
  SemRel2Pi P (ρ A.p01.pos) d0 d1 ∧
  SemRel2Pi P (ρ A.p02.pos) d0 d2

theorem semBridge_congr {D : Type} (P : DegreePosetZero D) {ρ₁ ρ₂ : Nat → D} {bp : BridgeParams}
    (h : ∀ v ∈ bp.vars, ρ₁ v = ρ₂ v) (u d : D) :
    SemBridge P ρ₁ bp u d ↔ SemBridge P ρ₂ bp u d := by
  have haC : ρ₁ bp.aC = ρ₂ bp.aC := h _ (by simp [BridgeParams.vars])
  have hbC : ρ₁ bp.bC = ρ₂ bp.bC := h _ (by simp [BridgeParams.vars])
  have hp1 : ρ₁ bp.p1 = ρ₂ bp.p1 := h _ (by simp [BridgeParams.vars])
  have hh1 : ρ₁ bp.h1 = ρ₂ bp.h1 := h _ (by simp [BridgeParams.vars])
  have hbF : ρ₁ bp.bF = ρ₂ bp.bF := h _ (by simp [BridgeParams.vars])
  have hg0 : ρ₁ bp.g0 = ρ₂ bp.g0 := h _ (by simp [BridgeParams.vars])
  have hg1 : ρ₁ bp.g1 = ρ₂ bp.g1 := h _ (by simp [BridgeParams.vars])
  simp only [SemBridge, haC, hbC, hp1, hh1, hbF, hg0, hg1]

theorem semElemN_congr {D : Type} (P : DegreePosetZero D) {A : AssignParams} {ρ₁ ρ₂ : Nat → D}
    (h : ∀ v ∈ A.vars, ρ₁ v = ρ₂ v) (d0 d1 d2 : D) :
    SemElemN P A ρ₁ d0 d1 d2 ↔ SemElemN P A ρ₂ d0 d1 d2 := by
  have h1 : ρ₁ A.aN0 = ρ₂ A.aN0 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h2 : ρ₁ A.bN0 = ρ₂ A.bN0 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h3 : ρ₁ A.aN1 = ρ₂ A.aN1 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h4 : ρ₁ A.bN1 = ρ₂ A.bN1 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h5 : ρ₁ A.aN2 = ρ₂ A.aN2 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h6 : ρ₁ A.bN2 = ρ₂ A.bN2 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h7 : ρ₁ A.p01.pos = ρ₂ A.p01.pos := h _ (mem_vars_tag_pos' (by simp [AssignParams.allTags]))
  have h8 : ρ₁ A.p02.pos = ρ₂ A.p02.pos := h _ (mem_vars_tag_pos' (by simp [AssignParams.allTags]))
  simp only [SemElemN, h1, h2, h3, h4, h5, h6, h7, h8]

theorem semElemM_congr {D : Type} (P : DegreePosetZero D) {A : AssignParams} {ρ₁ ρ₂ : Nat → D}
    (h : ∀ v ∈ A.vars, ρ₁ v = ρ₂ v) (d0 d1 d2 : D) :
    SemElemM P A ρ₁ d0 d1 d2 ↔ SemElemM P A ρ₂ d0 d1 d2 := by
  have h1 : ρ₁ A.aM0 = ρ₂ A.aM0 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h2 : ρ₁ A.bM0 = ρ₂ A.bM0 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h3 : ρ₁ A.aM1 = ρ₂ A.aM1 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h4 : ρ₁ A.bM1 = ρ₂ A.bM1 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h5 : ρ₁ A.aM2 = ρ₂ A.aM2 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h6 : ρ₁ A.bM2 = ρ₂ A.bM2 := h _ (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))
  have h7 : ρ₁ A.p01.pos = ρ₂ A.p01.pos := h _ (mem_vars_tag_pos' (by simp [AssignParams.allTags]))
  have h8 : ρ₁ A.p02.pos = ρ₂ A.p02.pos := h _ (mem_vars_tag_pos' (by simp [AssignParams.allTags]))
  simp only [SemElemM, h1, h2, h3, h4, h5, h6, h7, h8]

theorem eval_fElemN {D : Type} (P : DegreePosetZero D) (A : AssignParams)
    {v0 v1 v2 s : Nat} (h0 : v0 < s) (h1 : v1 < s) (h2 : v2 < s)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D) :
    eval P.le (fElemN A v0 v1 v2 s) ρ ↔ SemElemN P A ρ (ρ v0) (ρ v1) (ρ v2) := by
  have hp01 : A.p01.pos < s := by avLt hA
  have hp02 : A.p02.pos < s := by avLt hA
  rw [fElemN, eval_andList_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inl rfl))
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inl rfl)))
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · rintro ⟨ha0, ha1, ha2, hp1, hp2⟩ φ hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mpr ha0
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mpr ha1
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mpr ha2
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mpr hp1
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mpr hp2

theorem eval_fElemM {D : Type} (P : DegreePosetZero D) (A : AssignParams)
    {v0 v1 v2 s : Nat} (h0 : v0 < s) (h1 : v1 < s) (h2 : v2 < s)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D) :
    eval P.le (fElemM A v0 v1 v2 s) ρ ↔ SemElemM P A ρ (ρ v0) (ρ v1) (ρ v2) := by
  have hp01 : A.p01.pos < s := by avLt hA
  have hp02 : A.p02.pos < s := by avLt hA
  rw [fElemM, eval_andList_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inl rfl))
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inl rfl)))
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mp (hall _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · rintro ⟨ha0, ha1, ha2, hp1, hp2⟩ φ hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mpr ha0
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mpr ha1
    · exact (eval_fInAtom P (by omega) (by omega) (by omega) ρ).mpr ha2
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mpr hp1
    · exact (eval_fLeJoin2 P (by omega) (by omega) (by omega) ρ).mpr hp2

theorem eval_fBridgeGraph {D : Type} (P : DegreePosetZero D) (bp : BridgeParams)
    {u d s : Nat} (hu : u < s) (hd : d < s) (hbp : ∀ v ∈ bp.vars, v < s) (ρ : Nat → D) :
    eval P.le (fBridgeGraph bp u d s (s + 1) (s + 2) (s + 3) (s + 4) (s + 5) (s + 6)) ρ ↔
    SemBridge P ρ bp (ρ u) (ρ d) := by
  have haC : bp.aC < s := hbp _ (by simp [BridgeParams.vars])
  have hbC : bp.bC < s := hbp _ (by simp [BridgeParams.vars])
  have hp1 : bp.p1 < s := hbp _ (by simp [BridgeParams.vars])
  have hh1 : bp.h1 < s := hbp _ (by simp [BridgeParams.vars])
  have hbF : bp.bF < s := hbp _ (by simp [BridgeParams.vars])
  have hg0 : bp.g0 < s := hbp _ (by simp [BridgeParams.vars])
  have hg1 : bp.g1 < s := hbp _ (by simp [BridgeParams.vars])
  simp only [fBridgeGraph, eval, eval_andList_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := (eval_fInIdeal P s bp.aC bp.bC _).mp (hc (fInIdeal s bp.aC bp.bC) (by simp))
    have h2 := (eval_fLeJoin2 P (by omega) (by omega) (by omega) _).mp (hc (fLeJoin2 s u bp.p1 (s + 5)) (by simp))
    have h3 := (eval_fLeJoin2 P (by omega) (by omega) (by omega) _).mp (hc (fLeJoin2 d bp.h1 s (s + 6)) (by simp))
    have h4 := hc (fPF bp s d (s + 1) (s + 2) (s + 3) (s + 4)) (by simp)
    rw [fPF, eval_andList_iff] at h4
    have h4a := h4 (le s bp.bF) (by simp)
    have h4b := h4 (le d bp.bF) (by simp)
    have h4c := h4 (ex (s + 1) (andList [fLeJoin3 (s + 1) bp.g0 s d (s + 2),
      fLeJoin3 (s + 1) bp.g1 s d (s + 3), neg (fLeJoin2 (s + 1) s d (s + 4))])) (by simp)
    simp only [eval, eval_andList_iff] at h4a h4b h4c
    rcases h4c with ⟨z, hz⟩
    have hz1 := (eval_fLeJoin3 P (by omega) (by omega) (by omega) (by omega) _).mp
      (hz (fLeJoin3 (s + 1) bp.g0 s d (s + 2)) (by simp))
    have hz2 := (eval_fLeJoin3 P (by omega) (by omega) (by omega) (by omega) _).mp
      (hz (fLeJoin3 (s + 1) bp.g1 s d (s + 3)) (by simp))
    have hz3 := (eval_neg P.le _ _).mp (hz (neg (fLeJoin2 (s + 1) s d (s + 4))) (by simp))
    rw [eval_fLeJoin2 P (by omega) (by omega) (by omega)] at hz3
    simp only [update_self, update_ne _ (by omega : bp.aC ≠ s), update_ne _ (by omega : bp.bC ≠ s),
               update_ne _ (by omega : bp.p1 ≠ s), update_ne _ (by omega : bp.h1 ≠ s),
               update_ne _ (by omega : bp.bF ≠ s), update_ne _ (by omega : bp.g0 ≠ s),
               update_ne _ (by omega : bp.g1 ≠ s), update_ne _ (by omega : u ≠ s),
               update_ne _ (by omega : d ≠ s),
               update_ne _ (by omega : bp.g0 ≠ s + 1), update_ne _ (by omega : bp.g1 ≠ s + 1),
               update_ne _ (by omega : s ≠ s + 1), update_ne _ (by omega : d ≠ s + 1)] at h1 h2 h3 h4a h4b hz1 hz2 hz3
    exact ⟨c, h1, h2, h3, h4a, h4b, z, hz1, hz2, hz3⟩
  · rintro ⟨c, h1, h2, h3, h4a, h4b, z, hz1, hz2, hz3⟩
    refine ⟨c, fun φ hφ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · rw [eval_fInIdeal P]
      simp only [update_self, update_ne _ (by omega : bp.aC ≠ s), update_ne _ (by omega : bp.bC ≠ s)]
      exact h1
    · rw [eval_fLeJoin2 P (by omega) (by omega) (by omega)]
      simp only [update_self, update_ne _ (by omega : u ≠ s), update_ne _ (by omega : bp.p1 ≠ s)]
      exact h2
    · rw [eval_fLeJoin2 P (by omega) (by omega) (by omega)]
      simp only [update_self, update_ne _ (by omega : d ≠ s), update_ne _ (by omega : bp.h1 ≠ s)]
      exact h3
    · rw [fPF, eval_andList_iff]
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · simp only [eval, update_self, update_ne _ (by omega : bp.bF ≠ s)]; exact h4a
      · simp only [eval, update_ne _ (by omega : d ≠ s), update_ne _ (by omega : bp.bF ≠ s)]; exact h4b
      · simp only [eval, eval_andList_iff]
        refine ⟨z, fun χ hχ => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · rw [eval_fLeJoin3 P (by omega) (by omega) (by omega) (by omega)]
          simp only [update_self, update_ne _ (by omega : bp.g0 ≠ s + 1), update_ne _ (by omega : s ≠ s + 1),
                     update_ne _ (by omega : d ≠ s + 1), update_ne _ (by omega : bp.g0 ≠ s),
                     update_ne _ (by omega : d ≠ s)]
          exact hz1
        · rw [eval_fLeJoin3 P (by omega) (by omega) (by omega) (by omega)]
          simp only [update_self, update_ne _ (by omega : bp.g1 ≠ s + 1), update_ne _ (by omega : s ≠ s + 1),
                     update_ne _ (by omega : d ≠ s + 1), update_ne _ (by omega : bp.g1 ≠ s),
                     update_ne _ (by omega : d ≠ s)]
          exact hz2
        · rw [eval_neg, eval_fLeJoin2 P (by omega) (by omega) (by omega)]
          simp only [update_self, update_ne _ (by omega : s ≠ s + 1), update_ne _ (by omega : d ≠ s + 1),
                     update_ne _ (by omega : d ≠ s)]
          exact hz3

/-! ### 3. General Extraction Lemmas for Complementarity & Copy Bijections -/

theorem eval_axComp2_iff {D : Type} (P : DegreePosetZero D) {a0 b0 a1 b1 s : Nat} {t : TagPair}
    (ha0 : a0 < s) (hb0 : b0 < s) (ha1 : a1 < s) (hb1 : b1 < s)
    (hp : t.pos < s) (hn : t.neg < s) (ρ : Nat → D)
    (hComp : eval P.le (axComp2 a0 b0 a1 b1 t s) ρ) :
    ∀ u v : D, IsAtomOf P (ρ a0) (ρ b0) u → IsAtomOf P (ρ a1) (ρ b1) v →
      (SemRel2Pi P (ρ t.pos) u v ↔ SemRel2Sig P (ρ t.neg) u v) := by
  intro u v hu hv
  simp only [axComp2, allList, List.foldr_cons, List.foldr_nil, eval] at hComp
  have h1 := hComp u v
  rw [eval_and, eval_fInAtom P (by omega) (by omega) (by omega),
      eval_fInAtom P (by omega) (by omega) (by omega),
      eval_and, eval, eval,
      eval_fRel2Pi P (by omega) (by omega) (by omega),
      eval_fRel2Sig P (by omega) (by omega) (by omega),
      eval_fRel2Sig P (by omega) (by omega) (by omega),
      eval_fRel2Pi P (by omega) (by omega) (by omega)] at h1
  simp only [update_self, update_ne _ (by omega : a0 ≠ s + 1), update_ne _ (by omega : b0 ≠ s + 1),
             update_ne _ (by omega : a1 ≠ s + 1), update_ne _ (by omega : b1 ≠ s + 1),
             update_ne _ (by omega : t.pos ≠ s + 1), update_ne _ (by omega : t.neg ≠ s + 1),
             update_ne _ (by omega : s ≠ s + 1),
             update_ne _ (by omega : a0 ≠ s), update_ne _ (by omega : b0 ≠ s),
             update_ne _ (by omega : a1 ≠ s), update_ne _ (by omega : b1 ≠ s),
             update_ne _ (by omega : t.pos ≠ s), update_ne _ (by omega : t.neg ≠ s)] at h1
  grind

theorem eval_axComp3_iff {D : Type} (P : DegreePosetZero D) {a0 b0 a1 b1 a2 b2 s : Nat} {t : TagPair}
    (ha0 : a0 < s) (hb0 : b0 < s) (ha1 : a1 < s) (hb1 : b1 < s) (ha2 : a2 < s) (hb2 : b2 < s)
    (hp : t.pos < s) (hn : t.neg < s) (ρ : Nat → D)
    (hComp : eval P.le (axComp3 a0 b0 a1 b1 a2 b2 t s) ρ) :
    ∀ u v w : D, IsAtomOf P (ρ a0) (ρ b0) u → IsAtomOf P (ρ a1) (ρ b1) v → IsAtomOf P (ρ a2) (ρ b2) w →
      (SemRel3Pi P (ρ t.pos) u v w ↔ SemRel3Sig P (ρ t.neg) u v w) := by
  intro u v w hu hv hw
  simp only [axComp3, allList, List.foldr_cons, List.foldr_nil, eval] at hComp
  have h1 := hComp u v w
  rw [eval_andList_iff, eval_and, eval, eval,
      eval_fRelPi P (by omega) (by omega) (by omega) (by omega),
      eval_fRelSig P (by omega) (by omega) (by omega) (by omega),
      eval_fRelSig P (by omega) (by omega) (by omega) (by omega),
      eval_fRelPi P (by omega) (by omega) (by omega) (by omega)] at h1
  simp only [update_self,
             update_ne _ (by omega : t.pos ≠ s + 2), update_ne _ (by omega : t.neg ≠ s + 2),
             update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s + 1 ≠ s + 2),
             update_ne _ (by omega : t.pos ≠ s + 1), update_ne _ (by omega : t.neg ≠ s + 1),
             update_ne _ (by omega : s ≠ s + 1),
             update_ne _ (by omega : t.pos ≠ s), update_ne _ (by omega : t.neg ≠ s)] at h1
  have hPrem : ∀ φ ∈ [fInAtom s a0 b0 (s + 3) (s + 4) (s + 5),
                      fInAtom (s + 1) a1 b1 (s + 6) (s + 7) (s + 8),
                      fInAtom (s + 2) a2 b2 (s + 9) (s + 10) (s + 11)],
      eval P.le φ (update (update (update ρ s u) (s + 1) v) (s + 2) w) := by
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · rw [eval_fInAtom P (by omega) (by omega) (by omega)]
      simp only [update_ne _ (by omega : a0 ≠ s + 2), update_ne _ (by omega : b0 ≠ s + 2),
                 update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : a0 ≠ s + 1),
                 update_ne _ (by omega : b0 ≠ s + 1), update_ne _ (by omega : s ≠ s + 1),
                 update_ne _ (by omega : a0 ≠ s), update_ne _ (by omega : b0 ≠ s), update_self]; exact hu
    · rw [eval_fInAtom P (by omega) (by omega) (by omega)]
      simp only [update_ne _ (by omega : a1 ≠ s + 2), update_ne _ (by omega : b1 ≠ s + 2),
                 update_ne _ (by omega : s + 1 ≠ s + 2), update_ne _ (by omega : a1 ≠ s + 1),
                 update_ne _ (by omega : b1 ≠ s + 1), update_ne _ (by omega : a1 ≠ s),
                 update_ne _ (by omega : b1 ≠ s), update_self]; exact hv
    · rw [eval_fInAtom P (by omega) (by omega) (by omega)]
      simp only [update_ne _ (by omega : a2 ≠ s + 2), update_ne _ (by omega : b2 ≠ s + 2),
                 update_ne _ (by omega : a2 ≠ s + 1), update_ne _ (by omega : b2 ≠ s + 1),
                 update_ne _ (by omega : a2 ≠ s), update_ne _ (by omega : b2 ≠ s), update_self]; exact hw
  grind

theorem eval_axCopyBij_func {D : Type} (P : DegreePosetZero D) {a0 b0 a1 b1 s : Nat} {t : TagPair}
    (ha0 : a0 < s) (hb0 : b0 < s) (ha1 : a1 < s) (hb1 : b1 < s) (hn : t.neg < s) (ρ : Nat → D)
    (hBij : eval P.le (axCopyBij a0 b0 a1 b1 t s) ρ) :
    ∀ u v w : D, IsAtomOf P (ρ a0) (ρ b0) u → IsAtomOf P (ρ a1) (ρ b1) v → IsAtomOf P (ρ a1) (ρ b1) w →
      SemRel2Sig P (ρ t.neg) u v → SemRel2Sig P (ρ t.neg) u w → v = w := by
  intro u v w hu hv hw huv huw
  rw [axCopyBij] at hBij
  have hF := eval_andList_at hBij 2 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hF
  have h1 := hF u v w
  rw [eval_andList_iff, eval_fEq P] at h1
  simp only [update_self, update_ne _ (by omega : s + 1 ≠ s + 2)] at h1
  apply h1
  intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · rw [eval_fInAtom P (by omega) (by omega) (by omega)]
    simp only [update_ne _ (by omega : a0 ≠ s + 2), update_ne _ (by omega : b0 ≠ s + 2),
               update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : a0 ≠ s + 1),
               update_ne _ (by omega : b0 ≠ s + 1), update_ne _ (by omega : s ≠ s + 1),
               update_ne _ (by omega : a0 ≠ s), update_ne _ (by omega : b0 ≠ s), update_self]; exact hu
  · rw [eval_fInAtom P (by omega) (by omega) (by omega)]
    simp only [update_ne _ (by omega : a1 ≠ s + 2), update_ne _ (by omega : b1 ≠ s + 2),
               update_ne _ (by omega : s + 1 ≠ s + 2), update_ne _ (by omega : a1 ≠ s + 1),
               update_ne _ (by omega : b1 ≠ s + 1), update_ne _ (by omega : a1 ≠ s),
               update_ne _ (by omega : b1 ≠ s), update_self]; exact hv
  · rw [eval_fInAtom P (by omega) (by omega) (by omega)]
    simp only [update_ne _ (by omega : a1 ≠ s + 2), update_ne _ (by omega : b1 ≠ s + 2),
               update_ne _ (by omega : a1 ≠ s + 1), update_ne _ (by omega : b1 ≠ s + 1),
               update_ne _ (by omega : a1 ≠ s), update_ne _ (by omega : b1 ≠ s), update_self]; exact hw
  · rw [eval_fRel2Sig P (by omega) (by omega) (by omega)]
    simp only [update_ne _ (by omega : t.neg ≠ s + 2), update_ne _ (by omega : s ≠ s + 2),
               update_ne _ (by omega : s + 1 ≠ s + 2), update_ne _ (by omega : t.neg ≠ s + 1),
               update_ne _ (by omega : s ≠ s + 1), update_ne _ (by omega : t.neg ≠ s), update_self]; exact huv
  · rw [eval_fRel2Sig P (by omega) (by omega) (by omega)]
    simp only [update_ne _ (by omega : t.neg ≠ s + 2), update_ne _ (by omega : s ≠ s + 2),
               update_ne _ (by omega : t.neg ≠ s + 1), update_ne _ (by omega : s ≠ s + 1),
               update_ne _ (by omega : t.neg ≠ s), update_self]; exact huw

/-! ### 4. Coded Elements (`CodedNat`, `CodedReal`) & Tarski Standardness (`N ≃ ℕ`) -/

/-- A coded natural number `(d0, d1, d2)` in the `Assign`-model `(A, ρ)`. -/
structure CodedNat {D : Type} (P : DegreePosetZero D) (A : AssignParams) (ρ : Nat → D) where
  d0 : D
  d1 : D
  d2 : D
  ok : SemElemN P A ρ d0 d1 d2

/-- A coded real `(d0, d1, d2)` in the `Assign`-model `(A, ρ)`. -/
structure CodedReal {D : Type} (P : DegreePosetZero D) (A : AssignParams) (ρ : Nat → D) where
  d0 : D
  d1 : D
  d2 : D
  ok : SemElemM P A ρ d0 d1 d2

/-- Two `CodedNat` triples with the same copy-0 atom `d0` are **equal**! -/
theorem codedNat_ext_of_eval {D : Type} (P : DegreePosetZero D) (A : AssignParams) (mrdp : MrdpSpecs)
    (s : Nat) (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    {x y : CodedNat P A ρ} (h0 : x.d0 = y.d0) : x = y := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hBij  := eval_andList_at hEval 2 (by simp)
  dsimp only [Assign, axAllComp, axAllCopyBij, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hBij
  have hc01 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 0 (by simp))
  have hc02 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 2 (by simp))
  have hb01 := eval_axCopyBij_func P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) ρ (eval_andList_at hBij 0 (by simp))
  have hb02 := eval_axCopyBij_func P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) ρ (eval_andList_at hBij 1 (by simp))
  cases x with | mk x0 x1 x2 hx =>
  cases y with | mk y0 y1 y2 hy =>
  dsimp only at h0; subst h0
  have h1 : x1 = y1 := hb01 x0 x1 y1 hx.1 hx.2.1 hy.2.1
    ((hc01 x0 x1 hx.1 hx.2.1).mp hx.2.2.2.1) ((hc01 x0 y1 hy.1 hy.2.1).mp hy.2.2.2.1)
  have h2 : x2 = y2 := hb02 x0 x2 y2 hx.1 hx.2.2.1 hy.2.2.1
    ((hc02 x0 x2 hx.1 hx.2.2.1).mp hx.2.2.2.2) ((hc02 x0 y2 hy.1 hy.2.2.1).mp hy.2.2.2.2)
  subst h1; subst h2; rfl

/-- Two `CodedReal` triples with the same copy-0 atom `d0` are **equal**! -/
theorem codedReal_ext_of_eval {D : Type} (P : DegreePosetZero D) (A : AssignParams) (mrdp : MrdpSpecs)
    (s : Nat) (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    {x y : CodedReal P A ρ} (h0 : x.d0 = y.d0) : x = y := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hBij  := eval_andList_at hEval 2 (by simp)
  dsimp only [Assign, axAllComp, axAllCopyBij, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hBij
  have hc01 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 1 (by simp))
  have hc02 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 3 (by simp))
  have hb01 := eval_axCopyBij_func P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) ρ (eval_andList_at hBij 2 (by simp))
  have hb02 := eval_axCopyBij_func P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) ρ (eval_andList_at hBij 3 (by simp))
  cases x with | mk x0 x1 x2 hx =>
  cases y with | mk y0 y1 y2 hy =>
  dsimp only at h0; subst h0
  have h1 : x1 = y1 := hb01 x0 x1 y1 hx.1 hx.2.1 hy.2.1
    ((hc01 x0 x1 hx.1 hx.2.1).mp hx.2.2.2.1) ((hc01 x0 y1 hy.1 hy.2.1).mp hy.2.2.2.1)
  have h2 : x2 = y2 := hb02 x0 x2 y2 hx.1 hx.2.2.1 hy.2.2.1
    ((hc02 x0 x2 hx.1 hx.2.2.1).mp hx.2.2.2.2) ((hc02 x0 y2 hy.1 hy.2.2.1).mp hy.2.2.2.2)
  subst h1; subst h2; rfl

/--
  **TARSKI GRAPH-ISOMORPHISM THEOREM (Zero Axioms):**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` (together with reflexivity of
  `tRed` on `CodedReal`), the literal `Σ₂` bridge predicate `SemBridge P ρ A.bpF`
  induces a single-valued surjective order-isomorphism from `(CodedReal, tRed)` onto
  the exact-pair ideal `I(ρ A.aI, ρ A.bI)` via `Algebra.graph_is_order_iso`!
-/
theorem eval_assign_order_iso {D : Type} (P : DegreePosetZero D) (A : AssignParams) (mrdp : MrdpSpecs)
    (s : Nat) (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    let IdealSub := { d : D // InIdeal P (ρ A.aI) (ρ A.bI) d }
    let R : CodedReal P A ρ → IdealSub → Prop := fun x d => SemBridge P ρ A.bpF x.d0 d.1
    (∀ x d1 d2, R x d1 → R x d2 → d1 = d2) ∧
    (∃ f : CodedReal P A ρ → IdealSub,
      (∀ x, R x (f x)) ∧
      (∀ d, ∃ x, f x = d) ∧
      (∀ x y, SemRel2Sig P (ρ A.tRed.neg) x.d0 y.d1 ↔ P.le (f x).1 (f y).1)) := by
  have hComp := eval_andList_at hEval 1 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp
  have hCompRed := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 21 (by simp))
  have hFTot   := eval_andList_at hEval 8 (by simp)
  have hFSurj  := eval_andList_at hEval 9 (by simp)
  have hFOrder := eval_andList_at hEval 10 (by simp)
  dsimp only [Assign, List.getElem_cons_succ, List.getElem_cons_zero] at hFTot hFSurj hFOrder
  have hbpF : ∀ v ∈ A.bpF.vars, v < s := fun v hv =>
    hA v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  have hTot : ∀ x : CodedReal P A ρ, ∃ d : { d : D // InIdeal P (ρ A.aI) (ρ A.bI) d },
      SemBridge P ρ A.bpF x.d0 d.1 := by
    intro x
    simp only [axFTot, allList, List.foldr_cons, List.foldr_nil, eval] at hFTot
    have h1 := hFTot x.d0 x.d1 x.d2
    let ρ' := update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have hPrem : eval P.le (fElemM A s (s + 1) (s + 2) (s + 4)) ρ' := by
      rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega)]
      rw [semElemM_congr P (fun v hv => hLt' v (hA v hv))]
      have h0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
      have h1' : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
      have h2' : ρ' (s + 2) = x.d2 := by simp [ρ', update_self]
      rw [h0, h1', h2']; exact x.ok
    rcases h1 hPrem with ⟨d, hd⟩
    let ρ'' := update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) d
    rw [show update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) d = ρ'' from rfl] at hd
    rw [eval_and, eval_fInIdeal P, eval_fBridgeGraph P A.bpF (by omega) (by omega)
        (fun v hv => by have := hbpF v hv; omega)] at hd
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
                 update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have hdI : InIdeal P (ρ A.aI) (ρ A.bI) d := by
      have h := hd.1
      have hd0 : ρ'' (s + 3) = d := by simp [ρ'', update_self]
      rw [hd0, hLt'' A.aI (by avLt hA), hLt'' A.bI (by avLt hA)] at h; exact h
    have hBr : SemBridge P ρ A.bpF x.d0 d := by
      have h := hd.2
      rw [semBridge_congr P (fun v hv => hLt'' v (hbpF v hv))] at h
      have hx0 : ρ'' s = x.d0 := by
        simp [ρ'', update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2),
              update_ne _ (by omega : s ≠ s + 1), update_self]
      have hd0 : ρ'' (s + 3) = d := by simp [ρ'', update_self]
      rw [hx0, hd0] at h; exact h
    exact ⟨⟨d, hdI⟩, hBr⟩
  have hSurj : ∀ d : { d : D // InIdeal P (ρ A.aI) (ρ A.bI) d },
      ∃ x : CodedReal P A ρ, SemBridge P ρ A.bpF x.d0 d.1 := by
    intro ⟨d, hdI⟩
    simp only [axFSurj, eval] at hFSurj
    have h1 := hFSurj d
    rw [eval_fInIdeal P] at h1
    have hPrem : InIdeal P (update ρ s d A.aI) (update ρ s d A.bI) (update ρ s d s) := by
      have haI : A.aI < s := by avLt hA
      have hbI : A.bI < s := by avLt hA
      simp only [update_self, update_ne _ (by omega : A.aI ≠ s), update_ne _ (by omega : A.bI ≠ s)]
      exact hdI
    have hEx := h1 hPrem
    simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
    rcases hEx with ⟨x0, x1, x2, hx⟩
    let ρ' := update (update (update (update ρ s d) (s + 1) x0) (s + 2) x1) (s + 3) x2
    rw [show update (update (update (update ρ s d) (s + 1) x0) (s + 2) x1) (s + 3) x2 = ρ' from rfl] at hx
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
                 update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    rw [eval_and, eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        eval_fBridgeGraph P A.bpF (by omega) (by omega) (fun v hv => by have := hbpF v hv; omega)] at hx
    have h0 : ρ' (s + 1) = x0 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have h1' : ρ' (s + 2) = x1 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
    have h2' : ρ' (s + 3) = x2 := by simp [ρ', update_self]
    have hd0 : ρ' s = d := by simp [ρ', update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have hxM : SemElemM P A ρ x0 x1 x2 := by
      have h := hx.1; rw [semElemM_congr P (fun v hv => hLt' v (hA v hv)), h0, h1', h2'] at h; exact h
    have hBr : SemBridge P ρ A.bpF x0 d := by
      have h := hx.2; rw [semBridge_congr P (fun v hv => hLt' v (hbpF v hv)), h0, hd0] at h; exact h
    exact ⟨⟨x0, x1, x2, hxM⟩, hBr⟩
  have hOrder : ∀ (x y : CodedReal P A ρ) (d1 d2 : { d : D // InIdeal P (ρ A.aI) (ρ A.bI) d }),
      SemBridge P ρ A.bpF x.d0 d1.1 → SemBridge P ρ A.bpF y.d0 d2.1 →
      (SemRel2Sig P (ρ A.tRed.neg) x.d0 y.d1 ↔ P.le d1.1 d2.1) := by
    intro x y ⟨d1, hd1⟩ ⟨d2, hd2⟩ hBr1 hBr2
    simp only [axFOrder, allList, List.foldr_cons, List.foldr_nil, eval] at hFOrder
    have h1 := hFOrder x.d0 x.d1 x.d2 y.d0 y.d1 y.d2 d1 d2
    let ρ' := update (update (update (update (update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2)
                  (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2) (s + 6) d1) (s + 7) d2
    rw [show update (update (update (update (update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2)
                  (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2) (s + 6) d1) (s + 7) d2 = ρ' from rfl] at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 7), update_ne _ (by omega : v ≠ s + 6),
                 update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4),
                 update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
                 update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
    have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
    have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
    have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
    have hd1' : ρ' (s + 6) = d1 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
    have hd2' : ρ' (s + 7) = d2 := by simp [ρ', update_self]
    rw [eval_andList_iff, eval_and] at h1
    have hResPair := h1 (by
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega)]
        rw [semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact x.ok
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega)]
        rw [semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact y.ok
      · rw [eval_fInIdeal P, hd1', hLt' A.aI (by avLt hA), hLt' A.bI (by avLt hA)]; exact hd1
      · rw [eval_fInIdeal P, hd2', hLt' A.aI (by avLt hA), hLt' A.bI (by avLt hA)]; exact hd2
      · rw [eval_fBridgeGraph P A.bpF (by omega) (by omega) (fun v hv => by have := hbpF v hv; omega)]
        rw [semBridge_congr P (fun v hv => hLt' v (hbpF v hv)), hx0, hd1']; exact hBr1
      · rw [eval_fBridgeGraph P A.bpF (by omega) (by omega) (fun v hv => by have := hbpF v hv; omega)]
        rw [semBridge_congr P (fun v hv => hLt' v (hbpF v hv)), hy0, hd2']; exact hBr2)
    have hL := hResPair.1
    have hR := hResPair.2
    have hNegNe : s + 44 ≠ A.tRed.neg := by have hlt : A.tRed.neg < s := (by avLt hA); omega
    have hPosNe : s + 45 ≠ A.tRed.pos := by have hlt : A.tRed.pos < s := (by avLt hA); omega
    rw [eval, eval_fRel2Sig P hNegNe (by omega) (by omega), eval] at hL
    rw [eval, eval, eval_fRel2Pi P hPosNe (by omega) (by omega)] at hR
    rw [hLt' A.tRed.neg (by avLt hA), hx0, hy1, hd1', hd2'] at hL
    rw [hLt' A.tRed.pos (by avLt hA), hx0, hy1, hd1', hd2'] at hR
    exact ⟨hL, fun hle => (hCompRed x.d0 y.d1 x.ok.1 y.ok.2.1).mp (hR hle)⟩
  have hRedRefl : ∀ x : CodedReal P A ρ, SemRel2Sig P (ρ A.tRed.neg) x.d0 x.d1 := by
    intro x
    rcases hTot x with ⟨d, hd⟩
    exact (hOrder x x d d hd hd).mpr (P.le_refl d.1)
  exact graph_is_order_iso
    (fun (x y : CodedReal P A ρ) => SemRel2Sig P (ρ A.tRed.neg) x.d0 y.d1)
    hRedRefl
    (fun (d1 d2 : { d : D // InIdeal P (ρ A.aI) (ρ A.bI) d }) => P.le d1.1 d2.1)
    (fun h1 h2 => Subtype.ext (P.le_antisymm h1 h2))
    (fun (x : CodedReal P A ρ) (d : { d : D // InIdeal P (ρ A.aI) (ρ A.bI) d }) => SemBridge P ρ A.bpF x.d0 d.1)
    hTot hSurj hOrder

/-! ### 5. Tarski Real-Preservation Theorem for `Extends(A1, A2, bpIota)` -/

/--
  **TARSKI REAL-PRESERVATION THEOREM (Zero Axioms):**
  Given two `Assign`-models `(A1, ρ)` and `(A2, ρ)` with standard numeral maps
  `num1 : ℕ → CodedNat P A1 ρ` and `num2 : ℕ → CodedNat P A2 ρ` (satisfying
  `num_i 0 = A_i.n0` and `Succ(num_i k, num_i (k+1))`), if `Formula.eval P.le (Extends A1 A2 bpIota s) ρ`
  holds (with `A1.vars, A2.vars, bpIota.vars < s`), then:
    1. `SemBridge P ρ bpIota (num1 k).d0 (num2 k).d0` for EVERY `k : ℕ` (so `ι ↾ ω = id_ω`!);
    2. For EVERY coded real `X : CodedReal P A1 ρ`, there is a coded real `Y : CodedReal P A2 ρ`
       with `SemBridge P ρ bpIota X.d0 Y.d0`, and for EVERY `k : ℕ`,
       `num1 k ∈_{M1} X  ↔  num2 k ∈_{M2} Y` (so `ι(X)` is the exact same subset of `ω` as `X`!);
    3. `f2(Y) = f1(X)` whenever `f1(X) ∈ I1` and `f2(Y) ∈ I2`!
-/
theorem eval_extends_preserves_reals {D : Type} (P : DegreePosetZero D)
    (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA1 : ∀ v ∈ A1.vars, v < s) (hA2 : ∀ v ∈ A2.vars, v < s) (hbp : ∀ v ∈ bpIota.vars, v < s)
    (ρ : Nat → D)
    (hEval1 : eval P.le (Assign A1 mrdp s) ρ)
    (hEval2 : eval P.le (Assign A2 mrdp s) ρ)
    (hExt   : eval P.le (Extends A1 A2 bpIota s) ρ)
    (num1 : Nat → CodedNat P A1 ρ) (num2 : Nat → CodedNat P A2 ρ)
    (hNum1_0 : (num1 0).d0 = ρ A1.n0_0)
    (hNum2_0 : (num2 0).d0 = ρ A2.n0_0)
    (hNum1_S : ∀ k, SemRel2Sig P (ρ A1.tSucc.neg) (num1 k).d0 (num1 (k + 1)).d1)
    (hNum2_S : ∀ k, SemRel2Pi P (ρ A2.tSucc.pos) (num2 k).d0 (num2 (k + 1)).d1)
    (hSuccFunc2 : ∀ x y z : CodedNat P A2 ρ,
      SemRel2Pi P (ρ A2.tSucc.pos) x.d0 y.d1 → SemRel2Pi P (ρ A2.tSucc.pos) x.d0 z.d1 → y = z) :
    (∀ k : Nat, SemBridge P ρ bpIota (num1 k).d0 (num2 k).d0) ∧
    (∀ X : CodedReal P A1 ρ, ∃ Y : CodedReal P A2 ρ,
      SemBridge P ρ bpIota X.d0 Y.d0 ∧
      (∀ k : Nat, SemRel2Sig P (ρ A1.tMem.neg) (num1 k).d0 X.d1 ↔
                  SemRel2Sig P (ρ A2.tMem.neg) (num2 k).d0 Y.d1) ∧
      (∀ d1 d2, InIdeal P (ρ A1.aI) (ρ A1.bI) d1 → InIdeal P (ρ A2.aI) (ρ A2.bI) d2 →
        SemBridge P ρ A1.bpF X.d0 d1 → SemBridge P ρ A2.bpF Y.d0 d2 → d1 = d2)) := by
  have hComp1 := eval_andList_at hEval1 1 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp1
  have hCompMem1 := eval_axComp2_iff P (by avLt hA1) (by avLt hA1) (by avLt hA1) (by avLt hA1)
    (by avLt hA1) (by avLt hA1) ρ (eval_andList_at hComp1 9 (by simp))
  have hComp2 := eval_andList_at hEval2 1 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp2
  have hCompMem2 := eval_axComp2_iff P (by avLt hA2) (by avLt hA2) (by avLt hA2) (by avLt hA2)
    (by avLt hA2) (by avLt hA2) ρ (eval_andList_at hComp2 9 (by simp))
  have hbpF1 : ∀ v ∈ A1.bpF.vars, v < s := fun v hv =>
    hA1 v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  have hbpF2 : ∀ v ∈ A2.bpF.vars, v < s := fun v hv =>
    hA2 v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  -- Clause 1: Totality of ι on N1
  have hTotN : ∀ x : CodedNat P A1 ρ, ∃ y : CodedNat P A2 ρ, SemBridge P ρ bpIota x.d0 y.d0 := by
    intro x
    have hC := eval_andList_at hExt 1 (by simp)
    dsimp only [Extends, List.getElem_cons_succ, List.getElem_cons_zero] at hC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    have h1 := hC x.d0 x.d1 x.d2
    let ρ' := update (update (update ρ (s + 1) x.d0) (s + 2) x.d1) (s + 3) x.d2
    rw [show update (update (update ρ (s + 1) x.d0) (s + 2) x.d1) (s + 3) x.d2 = ρ' from rfl] at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1)]
    have hPrem : eval P.le (fElemN A1 (s + 1) (s + 2) (s + 3) (s + 30)) ρ' := by
      rw [eval_fElemN P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
      rw [semElemN_congr P (fun v hv => hLt' v (hA1 v hv))]
      have h0 : ρ' (s + 1) = x.d0 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
      have h1' : ρ' (s + 2) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
      have h2' : ρ' (s + 3) = x.d2 := by simp [ρ', update_self]
      rw [h0, h1', h2']; exact x.ok
    have hEx := h1 hPrem
    simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
    rcases hEx with ⟨y0, y1, y2, hy⟩
    let ρ'' := update (update (update ρ' (s + 4) y0) (s + 5) y1) (s + 6) y2
    rw [show update (update (update ρ' (s + 4) y0) (s + 5) y1) (s + 6) y2 = ρ'' from rfl] at hy
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4)]
      exact hLt' v hlt
    rw [eval_and, eval_fElemN P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega),
        eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)] at hy
    have hx0 : ρ'' (s + 1) = x.d0 := by simp [ρ'', ρ', update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have hy0 : ρ'' (s + 4) = y0 := by simp [ρ'', update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
    have hy1 : ρ'' (s + 5) = y1 := by simp [ρ'', update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
    have hy2 : ρ'' (s + 6) = y2 := by simp [ρ'', update_self]
    have hyN : SemElemN P A2 ρ y0 y1 y2 := by
      have h := hy.1; rw [semElemN_congr P (fun v hv => hLt'' v (hA2 v hv)), hy0, hy1, hy2] at h; exact h
    have hBr : SemBridge P ρ bpIota x.d0 y0 := by
      have h := hy.2; rw [semBridge_congr P (fun v hv => hLt'' v (hbp v hv)), hx0, hy0] at h; exact h
    exact ⟨⟨y0, y1, y2, hyN⟩, hBr⟩
  -- Clause 5: Zero preservation
  have hZero : SemBridge P ρ bpIota (num1 0).d0 (num2 0).d0 := by
    rw [hNum1_0, hNum2_0]
    have hC := eval_andList_at hExt 5 (by simp)
    dsimp only [Extends, List.getElem_cons_succ, List.getElem_cons_zero] at hC
    exact (eval_fBridgeGraph P bpIota (by avLt hA1) (by avLt hA2)
      (fun v hv => by have := hbp v hv; omega) ρ).mp hC
  -- Clause 6: Successor preservation on N1
  have hSuccPres : ∀ (n1 k1 : CodedNat P A1 ρ) (n2 k2 : CodedNat P A2 ρ),
      SemBridge P ρ bpIota n1.d0 n2.d0 → SemBridge P ρ bpIota k1.d0 k2.d0 →
      SemRel2Sig P (ρ A1.tSucc.neg) n1.d0 k1.d1 →
      SemRel2Pi P (ρ A2.tSucc.pos) n2.d0 k2.d1 := by
    intro n1 k1 n2 k2 hB1 hB2 hS1
    have hC := eval_andList_at hExt 6 (by simp)
    dsimp only [Extends, List.getElem_cons_succ, List.getElem_cons_zero] at hC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    have h1 := hC n1.d0 n1.d1 n1.d2 k1.d0 k1.d1 k1.d2 n2.d0 n2.d1 n2.d2 k2.d0 k2.d1 k2.d2
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update ρ
      (s + 10) n1.d0) (s + 11) n1.d1) (s + 12) n1.d2) (s + 13) k1.d0) (s + 14) k1.d1) (s + 15) k1.d2)
      (s + 16) n2.d0) (s + 17) n2.d1) (s + 18) n2.d2) (s + 19) k2.d0) (s + 20) k2.d1) (s + 21) k2.d2
    rw [show update (update (update (update (update (update (update (update (update (update (update (update ρ
      (s + 10) n1.d0) (s + 11) n1.d1) (s + 12) n1.d2) (s + 13) k1.d0) (s + 14) k1.d1) (s + 15) k1.d2)
      (s + 16) n2.d0) (s + 17) n2.d1) (s + 18) n2.d2) (s + 19) k2.d0) (s + 20) k2.d1) (s + 21) k2.d2 = ρ' from rfl] at h1
    have hLtEq : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 21), update_ne _ (by omega : v ≠ s + 20),
                 update_ne _ (by omega : v ≠ s + 19), update_ne _ (by omega : v ≠ s + 18),
                 update_ne _ (by omega : v ≠ s + 17), update_ne _ (by omega : v ≠ s + 16),
                 update_ne _ (by omega : v ≠ s + 15), update_ne _ (by omega : v ≠ s + 14),
                 update_ne _ (by omega : v ≠ s + 13), update_ne _ (by omega : v ≠ s + 12),
                 update_ne _ (by omega : v ≠ s + 11), update_ne _ (by omega : v ≠ s + 10)]
    have hn1_0 : ρ' (s + 10) = n1.d0 := by simp [ρ', update_ne _ (by omega : s + 10 ≠ s + 21), update_ne _ (by omega : s + 10 ≠ s + 20), update_ne _ (by omega : s + 10 ≠ s + 19), update_ne _ (by omega : s + 10 ≠ s + 18), update_ne _ (by omega : s + 10 ≠ s + 17), update_ne _ (by omega : s + 10 ≠ s + 16), update_ne _ (by omega : s + 10 ≠ s + 15), update_ne _ (by omega : s + 10 ≠ s + 14), update_ne _ (by omega : s + 10 ≠ s + 13), update_ne _ (by omega : s + 10 ≠ s + 12), update_ne _ (by omega : s + 10 ≠ s + 11), update_self]
    have hn1_1 : ρ' (s + 11) = n1.d1 := by simp [ρ', update_ne _ (by omega : s + 11 ≠ s + 21), update_ne _ (by omega : s + 11 ≠ s + 20), update_ne _ (by omega : s + 11 ≠ s + 19), update_ne _ (by omega : s + 11 ≠ s + 18), update_ne _ (by omega : s + 11 ≠ s + 17), update_ne _ (by omega : s + 11 ≠ s + 16), update_ne _ (by omega : s + 11 ≠ s + 15), update_ne _ (by omega : s + 11 ≠ s + 14), update_ne _ (by omega : s + 11 ≠ s + 13), update_ne _ (by omega : s + 11 ≠ s + 12), update_self]
    have hn1_2 : ρ' (s + 12) = n1.d2 := by simp [ρ', update_ne _ (by omega : s + 12 ≠ s + 21), update_ne _ (by omega : s + 12 ≠ s + 20), update_ne _ (by omega : s + 12 ≠ s + 19), update_ne _ (by omega : s + 12 ≠ s + 18), update_ne _ (by omega : s + 12 ≠ s + 17), update_ne _ (by omega : s + 12 ≠ s + 16), update_ne _ (by omega : s + 12 ≠ s + 15), update_ne _ (by omega : s + 12 ≠ s + 14), update_ne _ (by omega : s + 12 ≠ s + 13), update_self]
    have hk1_0 : ρ' (s + 13) = k1.d0 := by simp [ρ', update_ne _ (by omega : s + 13 ≠ s + 21), update_ne _ (by omega : s + 13 ≠ s + 20), update_ne _ (by omega : s + 13 ≠ s + 19), update_ne _ (by omega : s + 13 ≠ s + 18), update_ne _ (by omega : s + 13 ≠ s + 17), update_ne _ (by omega : s + 13 ≠ s + 16), update_ne _ (by omega : s + 13 ≠ s + 15), update_ne _ (by omega : s + 13 ≠ s + 14), update_self]
    have hk1_1 : ρ' (s + 14) = k1.d1 := by simp [ρ', update_ne _ (by omega : s + 14 ≠ s + 21), update_ne _ (by omega : s + 14 ≠ s + 20), update_ne _ (by omega : s + 14 ≠ s + 19), update_ne _ (by omega : s + 14 ≠ s + 18), update_ne _ (by omega : s + 14 ≠ s + 17), update_ne _ (by omega : s + 14 ≠ s + 16), update_ne _ (by omega : s + 14 ≠ s + 15), update_self]
    have hk1_2 : ρ' (s + 15) = k1.d2 := by simp [ρ', update_ne _ (by omega : s + 15 ≠ s + 21), update_ne _ (by omega : s + 15 ≠ s + 20), update_ne _ (by omega : s + 15 ≠ s + 19), update_ne _ (by omega : s + 15 ≠ s + 18), update_ne _ (by omega : s + 15 ≠ s + 17), update_ne _ (by omega : s + 15 ≠ s + 16), update_self]
    have hn2_0 : ρ' (s + 16) = n2.d0 := by simp [ρ', update_ne _ (by omega : s + 16 ≠ s + 21), update_ne _ (by omega : s + 16 ≠ s + 20), update_ne _ (by omega : s + 16 ≠ s + 19), update_ne _ (by omega : s + 16 ≠ s + 18), update_ne _ (by omega : s + 16 ≠ s + 17), update_self]
    have hn2_1 : ρ' (s + 17) = n2.d1 := by simp [ρ', update_ne _ (by omega : s + 17 ≠ s + 21), update_ne _ (by omega : s + 17 ≠ s + 20), update_ne _ (by omega : s + 17 ≠ s + 19), update_ne _ (by omega : s + 17 ≠ s + 18), update_self]
    have hn2_2 : ρ' (s + 18) = n2.d2 := by simp [ρ', update_ne _ (by omega : s + 18 ≠ s + 21), update_ne _ (by omega : s + 18 ≠ s + 20), update_ne _ (by omega : s + 18 ≠ s + 19), update_self]
    have hk2_0 : ρ' (s + 19) = k2.d0 := by simp [ρ', update_ne _ (by omega : s + 19 ≠ s + 21), update_ne _ (by omega : s + 19 ≠ s + 20), update_self]
    have hk2_1 : ρ' (s + 20) = k2.d1 := by simp [ρ', update_ne _ (by omega : s + 20 ≠ s + 21), update_self]
    have hk2_2 : ρ' (s + 21) = k2.d2 := by simp [ρ', update_self]
    have hS2PosNe : s + 259 ≠ A2.tSucc.pos := by have hlt : A2.tSucc.pos < s := (by avLt hA2); omega
    have hS1NegNe : s + 258 ≠ A1.tSucc.neg := by have hlt : A1.tSucc.neg < s := (by avLt hA1); omega
    rw [eval_andList_iff, eval_fRel2Pi P hS2PosNe (by omega) (by omega)] at h1
    have hRes : SemRel2Pi P (ρ' A2.tSucc.pos) (ρ' (s + 16)) (ρ' (s + 20)) := by
      apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemN P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
        rw [semElemN_congr P (fun v hv => hLtEq v (hA1 v hv)), hn1_0, hn1_1, hn1_2]; exact n1.ok
      · rw [eval_fElemN P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
        rw [semElemN_congr P (fun v hv => hLtEq v (hA1 v hv)), hk1_0, hk1_1, hk1_2]; exact k1.ok
      · rw [eval_fElemN P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega)]
        rw [semElemN_congr P (fun v hv => hLtEq v (hA2 v hv)), hn2_0, hn2_1, hn2_2]; exact n2.ok
      · rw [eval_fElemN P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega)]
        rw [semElemN_congr P (fun v hv => hLtEq v (hA2 v hv)), hk2_0, hk2_1, hk2_2]; exact k2.ok
      · rw [eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)]
        rw [semBridge_congr P (fun v hv => hLtEq v (hbp v hv)), hn1_0, hn2_0]; exact hB1
      · rw [eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)]
        rw [semBridge_congr P (fun v hv => hLtEq v (hbp v hv)), hk1_0, hk2_0]; exact hB2
      · rw [eval_fRel2Sig P hS1NegNe (by omega) (by omega)]
        rw [hn1_0, hk1_1, hLtEq A1.tSucc.neg (by avLt hA1)]; exact hS1
    rw [hn2_0, hk2_1, hLtEq A2.tSucc.pos (by avLt hA2)] at hRes
    exact hRes
  -- Induction on `k : Nat`: `ι(num1 k) = num2 k`!
  have hIotaNum : ∀ k : Nat, SemBridge P ρ bpIota (num1 k).d0 (num2 k).d0 := by
    intro k
    induction k with
    | zero => exact hZero
    | succ k ih =>
      rcases hTotN (num1 (k + 1)) with ⟨y, hyBr⟩
      have hSuccY : SemRel2Pi P (ρ A2.tSucc.pos) (num2 k).d0 y.d1 :=
        hSuccPres (num1 k) (num1 (k + 1)) (num2 k) y ih hyBr (hNum1_S k)
      have hyEq : y = num2 (k + 1) := hSuccFunc2 (num2 k) y (num2 (k + 1)) hSuccY (hNum2_S k)
      rw [← hyEq]; exact hyBr
  refine ⟨hIotaNum, ?_⟩
  -- Clause 3: Totality of ι on M1
  intro X
  have hTotM := eval_andList_at hExt 3 (by simp)
  dsimp only [Extends, List.getElem_cons_succ, List.getElem_cons_zero] at hTotM
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hTotM
  have hM1 := hTotM X.d0 X.d1 X.d2
  let ρM := update (update (update ρ (s + 1) X.d0) (s + 2) X.d1) (s + 3) X.d2
  rw [show update (update (update ρ (s + 1) X.d0) (s + 2) X.d1) (s + 3) X.d2 = ρM from rfl] at hM1
  have hLtM : ∀ v, v < s → ρM v = ρ v := fun v hlt => by
    simp only [ρM, update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1)]
  have hPremM : eval P.le (fElemM A1 (s + 1) (s + 2) (s + 3) (s + 110)) ρM := by
    rw [eval_fElemM P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
    rw [semElemM_congr P (fun v hv => hLtM v (hA1 v hv))]
    have h0 : ρM (s + 1) = X.d0 := by simp [ρM, update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have h1' : ρM (s + 2) = X.d1 := by simp [ρM, update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
    have h2' : ρM (s + 3) = X.d2 := by simp [ρM, update_self]
    rw [h0, h1', h2']; exact X.ok
  have hExM := hM1 hPremM
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hExM
  rcases hExM with ⟨y0, y1, y2, hy⟩
  let ρM2 := update (update (update ρM (s + 4) y0) (s + 5) y1) (s + 6) y2
  rw [show update (update (update ρM (s + 4) y0) (s + 5) y1) (s + 6) y2 = ρM2 from rfl] at hy
  have hLtM2 : ∀ v, v < s → ρM2 v = ρ v := fun v hlt => by
    simp only [ρM2, update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4)]
    exact hLtM v hlt
  rw [eval_and, eval_fElemM P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega),
      eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)] at hy
  have hx0 : ρM2 (s + 1) = X.d0 := by simp [ρM2, ρM, update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hy0 : ρM2 (s + 4) = y0 := by simp [ρM2, update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy1 : ρM2 (s + 5) = y1 := by simp [ρM2, update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
  have hy2 : ρM2 (s + 6) = y2 := by simp [ρM2, update_self]
  have hYM : SemElemM P A2 ρ y0 y1 y2 := by
    have h := hy.1; rw [semElemM_congr P (fun v hv => hLtM2 v (hA2 v hv)), hy0, hy1, hy2] at h; exact h
  have hXYBr : SemBridge P ρ bpIota X.d0 y0 := by
    have h := hy.2; rw [semBridge_congr P (fun v hv => hLtM2 v (hbp v hv)), hx0, hy0] at h; exact h
  let Y : CodedReal P A2 ρ := ⟨y0, y1, y2, hYM⟩
  refine ⟨Y, hXYBr, ?_, ?_⟩
  · -- Clause 7: Membership preservation (`k ∈_{M1} X ↔ k ∈_{M2} Y`)
    intro k
    have hMemC := eval_andList_at hExt 7 (by simp)
    dsimp only [Extends, List.getElem_cons_succ, List.getElem_cons_zero] at hMemC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hMemC
    have h1 := hMemC (num1 k).d0 (num1 k).d1 (num1 k).d2 (num2 k).d0 (num2 k).d1 (num2 k).d2
                     X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update ρ
      (s + 10) (num1 k).d0) (s + 11) (num1 k).d1) (s + 12) (num1 k).d2)
      (s + 16) (num2 k).d0) (s + 17) (num2 k).d1) (s + 18) (num2 k).d2)
      (s + 1) X.d0) (s + 2) X.d1) (s + 3) X.d2) (s + 4) Y.d0) (s + 5) Y.d1) (s + 6) Y.d2
    rw [show update (update (update (update (update (update (update (update (update (update (update (update ρ
      (s + 10) (num1 k).d0) (s + 11) (num1 k).d1) (s + 12) (num1 k).d2)
      (s + 16) (num2 k).d0) (s + 17) (num2 k).d1) (s + 18) (num2 k).d2)
      (s + 1) X.d0) (s + 2) X.d1) (s + 3) X.d2) (s + 4) Y.d0) (s + 5) Y.d1) (s + 6) Y.d2 = ρ' from rfl] at h1
    have hLtEq : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 5),
                 update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3),
                 update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1),
                 update_ne _ (by omega : v ≠ s + 18), update_ne _ (by omega : v ≠ s + 17),
                 update_ne _ (by omega : v ≠ s + 16), update_ne _ (by omega : v ≠ s + 12),
                 update_ne _ (by omega : v ≠ s + 11), update_ne _ (by omega : v ≠ s + 10)]
    have hn10 : ρ' (s + 10) = (num1 k).d0 := by simp [ρ', update_ne _ (by omega : s + 10 ≠ s + 6), update_ne _ (by omega : s + 10 ≠ s + 5), update_ne _ (by omega : s + 10 ≠ s + 4), update_ne _ (by omega : s + 10 ≠ s + 3), update_ne _ (by omega : s + 10 ≠ s + 2), update_ne _ (by omega : s + 10 ≠ s + 1), update_ne _ (by omega : s + 10 ≠ s + 18), update_ne _ (by omega : s + 10 ≠ s + 17), update_ne _ (by omega : s + 10 ≠ s + 16), update_ne _ (by omega : s + 10 ≠ s + 12), update_ne _ (by omega : s + 10 ≠ s + 11), update_self]
    have hn11 : ρ' (s + 11) = (num1 k).d1 := by simp [ρ', update_ne _ (by omega : s + 11 ≠ s + 6), update_ne _ (by omega : s + 11 ≠ s + 5), update_ne _ (by omega : s + 11 ≠ s + 4), update_ne _ (by omega : s + 11 ≠ s + 3), update_ne _ (by omega : s + 11 ≠ s + 2), update_ne _ (by omega : s + 11 ≠ s + 1), update_ne _ (by omega : s + 11 ≠ s + 18), update_ne _ (by omega : s + 11 ≠ s + 17), update_ne _ (by omega : s + 11 ≠ s + 16), update_ne _ (by omega : s + 11 ≠ s + 12), update_self]
    have hn12 : ρ' (s + 12) = (num1 k).d2 := by simp [ρ', update_ne _ (by omega : s + 12 ≠ s + 6), update_ne _ (by omega : s + 12 ≠ s + 5), update_ne _ (by omega : s + 12 ≠ s + 4), update_ne _ (by omega : s + 12 ≠ s + 3), update_ne _ (by omega : s + 12 ≠ s + 2), update_ne _ (by omega : s + 12 ≠ s + 1), update_ne _ (by omega : s + 12 ≠ s + 18), update_ne _ (by omega : s + 12 ≠ s + 17), update_ne _ (by omega : s + 12 ≠ s + 16), update_self]
    have hn20 : ρ' (s + 16) = (num2 k).d0 := by simp [ρ', update_ne _ (by omega : s + 16 ≠ s + 6), update_ne _ (by omega : s + 16 ≠ s + 5), update_ne _ (by omega : s + 16 ≠ s + 4), update_ne _ (by omega : s + 16 ≠ s + 3), update_ne _ (by omega : s + 16 ≠ s + 2), update_ne _ (by omega : s + 16 ≠ s + 1), update_ne _ (by omega : s + 16 ≠ s + 18), update_ne _ (by omega : s + 16 ≠ s + 17), update_self]
    have hn21 : ρ' (s + 17) = (num2 k).d1 := by simp [ρ', update_ne _ (by omega : s + 17 ≠ s + 6), update_ne _ (by omega : s + 17 ≠ s + 5), update_ne _ (by omega : s + 17 ≠ s + 4), update_ne _ (by omega : s + 17 ≠ s + 3), update_ne _ (by omega : s + 17 ≠ s + 2), update_ne _ (by omega : s + 17 ≠ s + 1), update_ne _ (by omega : s + 17 ≠ s + 18), update_self]
    have hn22 : ρ' (s + 18) = (num2 k).d2 := by simp [ρ', update_ne _ (by omega : s + 18 ≠ s + 6), update_ne _ (by omega : s + 18 ≠ s + 5), update_ne _ (by omega : s + 18 ≠ s + 4), update_ne _ (by omega : s + 18 ≠ s + 3), update_ne _ (by omega : s + 18 ≠ s + 2), update_ne _ (by omega : s + 18 ≠ s + 1), update_self]
    have hu0 : ρ' (s + 1) = X.d0 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have hu1 : ρ' (s + 2) = X.d1 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
    have hu2 : ρ' (s + 3) = X.d2 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
    have hv0 : ρ' (s + 4) = Y.d0 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
    have hv1 : ρ' (s + 5) = Y.d1 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
    have hv2 : ρ' (s + 6) = Y.d2 := by simp [ρ', update_self]
    rw [eval_andList_iff, eval_and] at h1
    have hResPair := h1 (by
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemN P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
        rw [semElemN_congr P (fun v hv => hLtEq v (hA1 v hv)), hn10, hn11, hn12]; exact (num1 k).ok
      · rw [eval_fElemN P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega)]
        rw [semElemN_congr P (fun v hv => hLtEq v (hA2 v hv)), hn20, hn21, hn22]; exact (num2 k).ok
      · rw [eval_fElemM P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
        rw [semElemM_congr P (fun v hv => hLtEq v (hA1 v hv)), hu0, hu1, hu2]; exact X.ok
      · rw [eval_fElemM P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega)]
        rw [semElemM_congr P (fun v hv => hLtEq v (hA2 v hv)), hv0, hv1, hv2]; exact Y.ok
      · rw [eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)]
        rw [semBridge_congr P (fun v hv => hLtEq v (hbp v hv)), hn10, hn20]; exact hIotaNum k
      · rw [eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)]
        rw [semBridge_congr P (fun v hv => hLtEq v (hbp v hv)), hu0, hv0]; exact hXYBr)
    have hL := hResPair.1
    have hR := hResPair.2
    have hM1Neg : s + 318 ≠ A1.tMem.neg := by have hlt : A1.tMem.neg < s := (by avLt hA1); omega
    have hM2Pos : s + 319 ≠ A2.tMem.pos := by have hlt : A2.tMem.pos < s := (by avLt hA2); omega
    have hM2Neg : s + 320 ≠ A2.tMem.neg := by have hlt : A2.tMem.neg < s := (by avLt hA2); omega
    have hM1Pos : s + 321 ≠ A1.tMem.pos := by have hlt : A1.tMem.pos < s := (by avLt hA1); omega
    rw [eval, eval_fRel2Sig P hM1Neg (by omega) (by omega),
        eval_fRel2Pi  P hM2Pos (by omega) (by omega)] at hL
    rw [eval, eval_fRel2Sig P hM2Neg (by omega) (by omega),
        eval_fRel2Pi  P hM1Pos (by omega) (by omega)] at hR
    rw [hn10, hn20, hu1, hv1, hLtEq A1.tMem.neg (by avLt hA1), hLtEq A2.tMem.pos (by avLt hA2)] at hL
    rw [hn10, hn20, hu1, hv1, hLtEq A2.tMem.neg (by avLt hA2), hLtEq A1.tMem.pos (by avLt hA1)] at hR
    exact ⟨fun h => (hCompMem2 (num2 k).d0 Y.d1 (num2 k).ok.1 Y.ok.2.1).mp (hL h),
           fun h => (hCompMem1 (num1 k).d0 X.d1 (num1 k).ok.1 X.ok.2.1).mp (hR h)⟩
  · -- Clause 8: Agreement f2 ∘ ι = f1
    intro d1 d2 hd1 hd2 hBr1 hBr2
    have hAgrC := eval_andList_at hExt 8 (by simp)
    dsimp only [Extends, List.getElem_cons_succ, List.getElem_cons_zero] at hAgrC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hAgrC
    have h1 := hAgrC X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2 d1 d2
    let ρ' := update (update (update (update (update (update (update (update ρ
      (s + 1) X.d0) (s + 2) X.d1) (s + 3) X.d2) (s + 4) Y.d0) (s + 5) Y.d1) (s + 6) Y.d2)
      (s + 22) d1) (s + 23) d2
    rw [show update (update (update (update (update (update (update (update ρ
      (s + 1) X.d0) (s + 2) X.d1) (s + 3) X.d2) (s + 4) Y.d0) (s + 5) Y.d1) (s + 6) Y.d2)
      (s + 22) d1) (s + 23) d2 = ρ' from rfl] at h1
    have hLtEq : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 23), update_ne _ (by omega : v ≠ s + 22),
                 update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 5),
                 update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3),
                 update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1)]
    have hu0 : ρ' (s + 1) = X.d0 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 23), update_ne _ (by omega : s + 1 ≠ s + 22), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have hu1 : ρ' (s + 2) = X.d1 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 23), update_ne _ (by omega : s + 2 ≠ s + 22), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
    have hu2 : ρ' (s + 3) = X.d2 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 23), update_ne _ (by omega : s + 3 ≠ s + 22), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
    have hv0 : ρ' (s + 4) = Y.d0 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 23), update_ne _ (by omega : s + 4 ≠ s + 22), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
    have hv1 : ρ' (s + 5) = Y.d1 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 23), update_ne _ (by omega : s + 5 ≠ s + 22), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
    have hv2 : ρ' (s + 6) = Y.d2 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 23), update_ne _ (by omega : s + 6 ≠ s + 22), update_self]
    have hd1' : ρ' (s + 22) = d1 := by simp [ρ', update_ne _ (by omega : s + 22 ≠ s + 23), update_self]
    have hd2' : ρ' (s + 23) = d2 := by simp [ρ', update_self]
    rw [eval_andList_iff, eval_fEq P, hd1', hd2'] at h1
    apply h1
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eval_fElemM P A1 (by omega) (by omega) (by omega) (fun v hv => by have := hA1 v hv; omega)]
      rw [semElemM_congr P (fun v hv => hLtEq v (hA1 v hv)), hu0, hu1, hu2]; exact X.ok
    · rw [eval_fElemM P A2 (by omega) (by omega) (by omega) (fun v hv => by have := hA2 v hv; omega)]
      rw [semElemM_congr P (fun v hv => hLtEq v (hA2 v hv)), hv0, hv1, hv2]; exact Y.ok
    · rw [eval_fInIdeal P, hd1', hLtEq A1.aI (by avLt hA1), hLtEq A1.bI (by avLt hA1)]; exact hd1
    · rw [eval_fInIdeal P, hd2', hLtEq A2.aI (by avLt hA2), hLtEq A2.bI (by avLt hA2)]; exact hd2
    · rw [eval_fBridgeGraph P bpIota (by omega) (by omega) (fun v hv => by have := hbp v hv; omega)]
      rw [semBridge_congr P (fun v hv => hLtEq v (hbp v hv)), hu0, hv0]; exact hXYBr
    · rw [eval_fBridgeGraph P A1.bpF (by omega) (by omega) (fun v hv => by have := hbpF1 v hv; omega)]
      rw [semBridge_congr P (fun v hv => hLtEq v (hbpF1 v hv)), hu0, hd1']; exact hBr1
    · rw [eval_fBridgeGraph P A2.bpF (by omega) (by omega) (fun v hv => by have := hbpF2 v hv; omega)]
      rw [semBridge_congr P (fun v hv => hLtEq v (hbpF2 v hv)), hv0, hd2']; exact hBr2

/-! ### 6. Tarski Anti-Cheat Standardness Theorem (`eval_assign_standard_nat`) -/

private theorem eval_qplus_succ_tot {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x : CodedNat P A ρ, ∃ y : CodedNat P A ρ,
      SemRel2Sig P (ρ A.tSucc.neg) x.d0 y.d1 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x
  have hC := eval_andList_at hQP 0 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2
  let ρ' := update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2
  rw [show update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hPrem : eval P.le (fElemN A s (s + 1) (s + 2) (s + 20)) ρ' := by
    rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega)]
    rw [semElemN_congr P (fun v hv => hLt' v (hA v hv))]
    have h0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have h1' : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have h2' : ρ' (s + 2) = x.d2 := by simp [ρ', update_self]
    rw [h0, h1', h2']; exact x.ok
  have hEx := h1 hPrem
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨y0, y1, y2, hy⟩
  let ρ'' := update (update (update ρ' (s + 3) y0) (s + 4) y1) (s + 5) y2
  rw [show update (update (update ρ' (s + 3) y0) (s + 4) y1) (s + 5) y2 = ρ'' from rfl] at hy
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3)]
    exact hLt' v hlt
  have hNe : s + 42 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  rw [eval_and, eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
      eval_fRel2Sig P hNe (by omega) (by omega)] at hy
  have hx0 : ρ'' s = x.d0 := by simp [ρ'', ρ', update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hy0 : ρ'' (s + 3) = y0 := by simp [ρ'', update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ'' (s + 4) = y1 := by simp [ρ'', update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ'' (s + 5) = y2 := by simp [ρ'', update_self]
  have hyN : SemElemN P A ρ y0 y1 y2 := by
    have h := hy.1; rw [semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hy0, hy1, hy2] at h; exact h
  have hRel : SemRel2Sig P (ρ A.tSucc.neg) x.d0 y1 := by
    have h := hy.2; rw [hLt'' A.tSucc.neg (by avLt hA), hx0, hy1] at h; exact h
  exact ⟨⟨y0, y1, y2, hyN⟩, hRel⟩

private theorem eval_qplus_succ_func {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x y z : CodedNat P A ρ,
      SemRel2Sig P (ρ A.tSucc.neg) x.d0 y.d1 → SemRel2Sig P (ρ A.tSucc.neg) x.d0 z.d1 → y = z := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x y z hxy hxz
  have hC := eval_andList_at hQP 1 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2 z.d0 z.d1 z.d2
  let ρ' := update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2
  rw [show update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 8), update_ne _ (by omega : v ≠ s + 7),
               update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 5),
               update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3),
               update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1),
               update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 8), update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 8), update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 8), update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
  have hz0 : ρ' (s + 6) = z.d0 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
  have hz1 : ρ' (s + 7) = z.d1 := by simp [ρ', update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
  have hz2 : ρ' (s + 8) = z.d2 := by simp [ρ', update_self]
  rw [eval_andList_iff, eval_fEq P, hy0, hz0] at h1
  apply codedNat_ext_of_eval P A mrdp s hA ρ hEval
  apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  have hNe1 : s + 76 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  have hNe2 : s + 77 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact x.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact y.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hz0, hz1, hz2]; exact z.ok
  · rw [eval_fRel2Sig P hNe1 (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hx0, hy1]; exact hxy
  · rw [eval_fRel2Sig P hNe2 (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hx0, hz1]; exact hxz

private theorem eval_qplus_succ_ne_zero {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x y : CodedNat P A ρ, SemRel2Sig P (ρ A.tSucc.neg) x.d0 y.d1 → y.d0 ≠ ρ A.n0_0 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x y hxy
  have hC := eval_andList_at hQP 3 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2
  let ρ' := update (update (update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2)
    (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2
  rw [show update (update (update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2)
    (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4),
               update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
               update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_self]
  rw [eval_andList_iff, eval_neg, eval_fEq P, hy0, hLt' A.n0_0 (by avLt hA)] at h1
  apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  have hNe : s + 135 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  rcases hφ with rfl | rfl | rfl
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact x.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact y.ok
  · rw [eval_fRel2Sig P hNe (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hx0, hy1]; exact hxy

private theorem eval_qplus_pred {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x : CodedNat P A ρ, x.d0 ≠ ρ A.n0_0 →
      ∃ y : CodedNat P A ρ, SemRel2Sig P (ρ A.tSucc.neg) y.d0 x.d1 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x hNe0
  have hC := eval_andList_at hQP 4 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2
  let ρ' := update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2
  rw [show update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_self]
  have hPrem : eval P.le ((fElemN A s (s + 1) (s + 2) (s + 136)).and (neg (fEq s A.n0_0))) ρ' := by
    rw [eval_and, eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2, eval_neg, eval_fEq P, hx0,
        hLt' A.n0_0 (by avLt hA)]
    exact ⟨x.ok, hNe0⟩
  have hEx := h1 hPrem
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨y0, y1, y2, hy⟩
  let ρ'' := update (update (update ρ' (s + 3) y0) (s + 4) y1) (s + 5) y2
  rw [show update (update (update ρ' (s + 3) y0) (s + 4) y1) (s + 5) y2 = ρ'' from rfl] at hy
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3)]
    exact hLt' v hlt
  have hNe : s + 158 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  rw [eval_and, eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
      eval_fRel2Sig P hNe (by omega) (by omega)] at hy
  have hx1'' : ρ'' (s + 1) = x.d1 := by simp [ρ'', ρ', update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hy0 : ρ'' (s + 3) = y0 := by simp [ρ'', update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ'' (s + 4) = y1 := by simp [ρ'', update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ'' (s + 5) = y2 := by simp [ρ'', update_self]
  have hyN : SemElemN P A ρ y0 y1 y2 := by
    have h := hy.1; rw [semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hy0, hy1, hy2] at h; exact h
  have hRel : SemRel2Sig P (ρ A.tSucc.neg) y0 x.d1 := by
    have h := hy.2; rw [hLt'' A.tSucc.neg (by avLt hA), hy0, hx1''] at h; exact h
  exact ⟨⟨y0, y1, y2, hyN⟩, hRel⟩

private theorem eval_qplus_add_tot {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x y : CodedNat P A ρ, ∃ z : CodedNat P A ρ,
      SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 z.d2 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x y
  have hC := eval_andList_at hQP 5 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2
  let ρ' := update (update (update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2)
    (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2
  rw [show update (update (update (update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2)
    (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4),
               update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
               update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_self]
  have hPrem : eval P.le ((fElemN A s (s + 1) (s + 2) (s + 159)).and (fElemN A (s + 3) (s + 4) (s + 5) (s + 170))) ρ' := by
    rw [eval_and,
        eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2, hy0, hy1, hy2]
    exact ⟨x.ok, y.ok⟩
  have hEx := h1 hPrem
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨z0, z1, z2, hz⟩
  let ρ'' := update (update (update ρ' (s + 6) z0) (s + 7) z1) (s + 8) z2
  rw [show update (update (update ρ' (s + 6) z0) (s + 7) z1) (s + 8) z2 = ρ'' from rfl] at hz
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s + 8), update_ne _ (by omega : v ≠ s + 7), update_ne _ (by omega : v ≠ s + 6)]
    exact hLt' v hlt
  have hNe : s + 192 ≠ A.tAdd.neg := by have hlt : A.tAdd.neg < s := (by avLt hA); omega
  rw [eval_and, eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
      eval_fRelSig P hNe (by omega) (by omega) (by omega)] at hz
  have hx0'' : ρ'' s = x.d0 := by simp [ρ'', ρ', update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hy1'' : ρ'' (s + 4) = y.d1 := by simp [ρ'', ρ', update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hz0 : ρ'' (s + 6) = z0 := by simp [ρ'', update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
  have hz1 : ρ'' (s + 7) = z1 := by simp [ρ'', update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
  have hz2 : ρ'' (s + 8) = z2 := by simp [ρ'', update_self]
  have hzN : SemElemN P A ρ z0 z1 z2 := by
    have h := hz.1; rw [semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hz0, hz1, hz2] at h; exact h
  have hRel : SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 z2 := by
    have h := hz.2; rw [hLt'' A.tAdd.neg (by avLt hA), hx0'', hy1'', hz2] at h; exact h
  exact ⟨⟨z0, z1, z2, hzN⟩, hRel⟩

private theorem eval_qplus_add_func {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x y z u : CodedNat P A ρ,
      SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 z.d2 →
      SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 u.d2 → z = u := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x y z u hxyz hxyu
  have hC := eval_andList_at hQP 6 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2 z.d0 z.d1 z.d2 u.d0 u.d1 u.d2
  let ρ' := update (update (update (update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2) (s + 9) u.d0) (s + 10) u.d1) (s + 11) u.d2
  rw [show update (update (update (update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2) (s + 9) u.d0) (s + 10) u.d1) (s + 11) u.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 11), update_ne _ (by omega : v ≠ s + 10),
               update_ne _ (by omega : v ≠ s + 9), update_ne _ (by omega : v ≠ s + 8),
               update_ne _ (by omega : v ≠ s + 7), update_ne _ (by omega : v ≠ s + 6),
               update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4),
               update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
               update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 11), update_ne _ (by omega : s ≠ s + 10), update_ne _ (by omega : s ≠ s + 9), update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 11), update_ne _ (by omega : s + 1 ≠ s + 10), update_ne _ (by omega : s + 1 ≠ s + 9), update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 11), update_ne _ (by omega : s + 2 ≠ s + 10), update_ne _ (by omega : s + 2 ≠ s + 9), update_ne _ (by omega : s + 2 ≠ s + 8), update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 11), update_ne _ (by omega : s + 3 ≠ s + 10), update_ne _ (by omega : s + 3 ≠ s + 9), update_ne _ (by omega : s + 3 ≠ s + 8), update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 11), update_ne _ (by omega : s + 4 ≠ s + 10), update_ne _ (by omega : s + 4 ≠ s + 9), update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 11), update_ne _ (by omega : s + 5 ≠ s + 10), update_ne _ (by omega : s + 5 ≠ s + 9), update_ne _ (by omega : s + 5 ≠ s + 8), update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
  have hz0 : ρ' (s + 6) = z.d0 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 11), update_ne _ (by omega : s + 6 ≠ s + 10), update_ne _ (by omega : s + 6 ≠ s + 9), update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
  have hz1 : ρ' (s + 7) = z.d1 := by simp [ρ', update_ne _ (by omega : s + 7 ≠ s + 11), update_ne _ (by omega : s + 7 ≠ s + 10), update_ne _ (by omega : s + 7 ≠ s + 9), update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
  have hz2 : ρ' (s + 8) = z.d2 := by simp [ρ', update_ne _ (by omega : s + 8 ≠ s + 11), update_ne _ (by omega : s + 8 ≠ s + 10), update_ne _ (by omega : s + 8 ≠ s + 9), update_self]
  have hu0 : ρ' (s + 9) = u.d0 := by simp [ρ', update_ne _ (by omega : s + 9 ≠ s + 11), update_ne _ (by omega : s + 9 ≠ s + 10), update_self]
  have hu1 : ρ' (s + 10) = u.d1 := by simp [ρ', update_ne _ (by omega : s + 10 ≠ s + 11), update_self]
  have hu2 : ρ' (s + 11) = u.d2 := by simp [ρ', update_self]
  rw [eval_andList_iff, eval_fEq P, hz0, hu0] at h1
  apply codedNat_ext_of_eval P A mrdp s hA ρ hEval
  apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  have hNe1 : s + 237 ≠ A.tAdd.neg := by have hlt : A.tAdd.neg < s := (by avLt hA); omega
  have hNe2 : s + 238 ≠ A.tAdd.neg := by have hlt : A.tAdd.neg < s := (by avLt hA); omega
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact x.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact y.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hz0, hz1, hz2]; exact z.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hu0, hu1, hu2]; exact u.ok
  · rw [eval_fRelSig P hNe1 (by omega) (by omega) (by omega), hLt' A.tAdd.neg (by avLt hA), hx0, hy1, hz2]; exact hxyz
  · rw [eval_fRelSig P hNe2 (by omega) (by omega) (by omega), hLt' A.tAdd.neg (by avLt hA), hx0, hy1, hu2]; exact hxyu

private theorem eval_qplus_zero_add {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x : CodedNat P A ρ, SemRel3Pi P (ρ A.tAdd.pos) (ρ A.n0_0) x.d1 x.d2 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x
  have hC := eval_andList_at hQP 7 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2
  let ρ' := update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2
  rw [show update (update (update ρ s x.d0) (s + 1) x.d1) (s + 2) x.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_self]
  have hPrem : eval P.le (fElemN A s (s + 1) (s + 2) (s + 239)) ρ' := by
    rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact x.ok
  have hPair := h1 hPrem
  rw [eval_and] at hPair
  have hL := hPair.1
  have hNe1 : s + 250 ≠ A.tAdd.pos := by have hlt : A.tAdd.pos < s := (by avLt hA); omega
  have hNe2 : s + 250 ≠ A.n0_0 := by have hlt : A.n0_0 < s := (by avLt hA); omega
  rw [eval_fRelPi P hNe1 hNe2 (by omega) (by omega),
      hLt' A.tAdd.pos (by avLt hA), hLt' A.n0_0 (by avLt hA), hx1, hx2] at hL
  exact hL

private theorem eval_qplus_succ_add {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x y z u v : CodedNat P A ρ,
      SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 z.d2 →
      SemRel2Sig P (ρ A.tSucc.neg) x.d0 u.d1 →
      SemRel2Sig P (ρ A.tSucc.neg) z.d0 v.d1 →
      SemRel3Pi P (ρ A.tAdd.pos) u.d0 y.d1 v.d2 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x y z u v hAdd hSx hSz
  have hC := eval_andList_at hQP 8 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2 z.d0 z.d1 z.d2 u.d0 u.d1 u.d2 v.d0 v.d1 v.d2
  let ρ' := update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2) (s + 9) u.d0) (s + 10) u.d1) (s + 11) u.d2)
    (s + 12) v.d0) (s + 13) v.d1) (s + 14) v.d2
  rw [show update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2) (s + 9) u.d0) (s + 10) u.d1) (s + 11) u.d2)
    (s + 12) v.d0) (s + 13) v.d1) (s + 14) v.d2 = ρ' from rfl] at h1
  have hLt' : ∀ w, w < s → ρ' w = ρ w := fun w hlt => by
    simp only [ρ', update_ne _ (by omega : w ≠ s + 14), update_ne _ (by omega : w ≠ s + 13),
               update_ne _ (by omega : w ≠ s + 12), update_ne _ (by omega : w ≠ s + 11),
               update_ne _ (by omega : w ≠ s + 10), update_ne _ (by omega : w ≠ s + 9),
               update_ne _ (by omega : w ≠ s + 8), update_ne _ (by omega : w ≠ s + 7),
               update_ne _ (by omega : w ≠ s + 6), update_ne _ (by omega : w ≠ s + 5),
               update_ne _ (by omega : w ≠ s + 4), update_ne _ (by omega : w ≠ s + 3),
               update_ne _ (by omega : w ≠ s + 2), update_ne _ (by omega : w ≠ s + 1),
               update_ne _ (by omega : w ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 14), update_ne _ (by omega : s ≠ s + 13), update_ne _ (by omega : s ≠ s + 12), update_ne _ (by omega : s ≠ s + 11), update_ne _ (by omega : s ≠ s + 10), update_ne _ (by omega : s ≠ s + 9), update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 14), update_ne _ (by omega : s + 1 ≠ s + 13), update_ne _ (by omega : s + 1 ≠ s + 12), update_ne _ (by omega : s + 1 ≠ s + 11), update_ne _ (by omega : s + 1 ≠ s + 10), update_ne _ (by omega : s + 1 ≠ s + 9), update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 14), update_ne _ (by omega : s + 2 ≠ s + 13), update_ne _ (by omega : s + 2 ≠ s + 12), update_ne _ (by omega : s + 2 ≠ s + 11), update_ne _ (by omega : s + 2 ≠ s + 10), update_ne _ (by omega : s + 2 ≠ s + 9), update_ne _ (by omega : s + 2 ≠ s + 8), update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 14), update_ne _ (by omega : s + 3 ≠ s + 13), update_ne _ (by omega : s + 3 ≠ s + 12), update_ne _ (by omega : s + 3 ≠ s + 11), update_ne _ (by omega : s + 3 ≠ s + 10), update_ne _ (by omega : s + 3 ≠ s + 9), update_ne _ (by omega : s + 3 ≠ s + 8), update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 14), update_ne _ (by omega : s + 4 ≠ s + 13), update_ne _ (by omega : s + 4 ≠ s + 12), update_ne _ (by omega : s + 4 ≠ s + 11), update_ne _ (by omega : s + 4 ≠ s + 10), update_ne _ (by omega : s + 4 ≠ s + 9), update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 14), update_ne _ (by omega : s + 5 ≠ s + 13), update_ne _ (by omega : s + 5 ≠ s + 12), update_ne _ (by omega : s + 5 ≠ s + 11), update_ne _ (by omega : s + 5 ≠ s + 10), update_ne _ (by omega : s + 5 ≠ s + 9), update_ne _ (by omega : s + 5 ≠ s + 8), update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
  have hz0 : ρ' (s + 6) = z.d0 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 14), update_ne _ (by omega : s + 6 ≠ s + 13), update_ne _ (by omega : s + 6 ≠ s + 12), update_ne _ (by omega : s + 6 ≠ s + 11), update_ne _ (by omega : s + 6 ≠ s + 10), update_ne _ (by omega : s + 6 ≠ s + 9), update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
  have hz1 : ρ' (s + 7) = z.d1 := by simp [ρ', update_ne _ (by omega : s + 7 ≠ s + 14), update_ne _ (by omega : s + 7 ≠ s + 13), update_ne _ (by omega : s + 7 ≠ s + 12), update_ne _ (by omega : s + 7 ≠ s + 11), update_ne _ (by omega : s + 7 ≠ s + 10), update_ne _ (by omega : s + 7 ≠ s + 9), update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
  have hz2 : ρ' (s + 8) = z.d2 := by simp [ρ', update_ne _ (by omega : s + 8 ≠ s + 14), update_ne _ (by omega : s + 8 ≠ s + 13), update_ne _ (by omega : s + 8 ≠ s + 12), update_ne _ (by omega : s + 8 ≠ s + 11), update_ne _ (by omega : s + 8 ≠ s + 10), update_ne _ (by omega : s + 8 ≠ s + 9), update_self]
  have hu0 : ρ' (s + 9) = u.d0 := by simp [ρ', update_ne _ (by omega : s + 9 ≠ s + 14), update_ne _ (by omega : s + 9 ≠ s + 13), update_ne _ (by omega : s + 9 ≠ s + 12), update_ne _ (by omega : s + 9 ≠ s + 11), update_ne _ (by omega : s + 9 ≠ s + 10), update_self]
  have hu1 : ρ' (s + 10) = u.d1 := by simp [ρ', update_ne _ (by omega : s + 10 ≠ s + 14), update_ne _ (by omega : s + 10 ≠ s + 13), update_ne _ (by omega : s + 10 ≠ s + 12), update_ne _ (by omega : s + 10 ≠ s + 11), update_self]
  have hu2 : ρ' (s + 11) = u.d2 := by simp [ρ', update_ne _ (by omega : s + 11 ≠ s + 14), update_ne _ (by omega : s + 11 ≠ s + 13), update_ne _ (by omega : s + 11 ≠ s + 12), update_self]
  have hv0 : ρ' (s + 12) = v.d0 := by simp [ρ', update_ne _ (by omega : s + 12 ≠ s + 14), update_ne _ (by omega : s + 12 ≠ s + 13), update_self]
  have hv1 : ρ' (s + 13) = v.d1 := by simp [ρ', update_ne _ (by omega : s + 13 ≠ s + 14), update_self]
  have hv2 : ρ' (s + 14) = v.d2 := by simp [ρ', update_self]
  have hNeP : s + 310 ≠ A.tAdd.pos := by have hlt : A.tAdd.pos < s := (by avLt hA); omega
  rw [eval_andList_iff, eval_fRelPi P hNeP (by omega) (by omega) (by omega),
      hLt' A.tAdd.pos (by avLt hA), hu0, hy1, hv2] at h1
  apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  have hNe1 : s + 307 ≠ A.tAdd.neg := by have hlt : A.tAdd.neg < s := (by avLt hA); omega
  have hNe2 : s + 308 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  have hNe3 : s + 309 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hx0, hx1, hx2]; exact x.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hy0, hy1, hy2]; exact y.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hz0, hz1, hz2]; exact z.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hu0, hu1, hu2]; exact u.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hv0, hv1, hv2]; exact v.ok
  · rw [eval_fRelSig P hNe1 (by omega) (by omega) (by omega), hLt' A.tAdd.neg (by avLt hA), hx0, hy1, hz2]; exact hAdd
  · rw [eval_fRel2Sig P hNe2 (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hx0, hu1]; exact hSx
  · rw [eval_fRel2Sig P hNe3 (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hz0, hv1]; exact hSz

private theorem eval_qplus_add_succ {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x y z u v : CodedNat P A ρ,
      SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 z.d2 →
      SemRel2Sig P (ρ A.tSucc.neg) y.d0 u.d1 →
      SemRel2Sig P (ρ A.tSucc.neg) z.d0 v.d1 →
      SemRel3Pi P (ρ A.tAdd.pos) x.d0 u.d1 v.d2 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x y z u v hAdd hSy hSz
  have hC := eval_andList_at hQP 9 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2 z.d0 z.d1 z.d2 u.d0 u.d1 u.d2 v.d0 v.d1 v.d2
  let ρ' := update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2) (s + 9) u.d0) (s + 10) u.d1) (s + 11) u.d2)
    (s + 12) v.d0) (s + 13) v.d1) (s + 14) v.d2
  rw [show update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) z.d0) (s + 7) z.d1) (s + 8) z.d2) (s + 9) u.d0) (s + 10) u.d1) (s + 11) u.d2)
    (s + 12) v.d0) (s + 13) v.d1) (s + 14) v.d2 = ρ' from rfl] at h1
  have hLt' : ∀ w, w < s → ρ' w = ρ w := fun w hlt => by
    simp only [ρ', update_ne _ (by omega : w ≠ s + 14), update_ne _ (by omega : w ≠ s + 13),
               update_ne _ (by omega : w ≠ s + 12), update_ne _ (by omega : w ≠ s + 11),
               update_ne _ (by omega : w ≠ s + 10), update_ne _ (by omega : w ≠ s + 9),
               update_ne _ (by omega : w ≠ s + 8), update_ne _ (by omega : w ≠ s + 7),
               update_ne _ (by omega : w ≠ s + 6), update_ne _ (by omega : w ≠ s + 5),
               update_ne _ (by omega : w ≠ s + 4), update_ne _ (by omega : w ≠ s + 3),
               update_ne _ (by omega : w ≠ s + 2), update_ne _ (by omega : w ≠ s + 1),
               update_ne _ (by omega : w ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 14), update_ne _ (by omega : s ≠ s + 13), update_ne _ (by omega : s ≠ s + 12), update_ne _ (by omega : s ≠ s + 11), update_ne _ (by omega : s ≠ s + 10), update_ne _ (by omega : s ≠ s + 9), update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 14), update_ne _ (by omega : s + 1 ≠ s + 13), update_ne _ (by omega : s + 1 ≠ s + 12), update_ne _ (by omega : s + 1 ≠ s + 11), update_ne _ (by omega : s + 1 ≠ s + 10), update_ne _ (by omega : s + 1 ≠ s + 9), update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 14), update_ne _ (by omega : s + 2 ≠ s + 13), update_ne _ (by omega : s + 2 ≠ s + 12), update_ne _ (by omega : s + 2 ≠ s + 11), update_ne _ (by omega : s + 2 ≠ s + 10), update_ne _ (by omega : s + 2 ≠ s + 9), update_ne _ (by omega : s + 2 ≠ s + 8), update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 14), update_ne _ (by omega : s + 3 ≠ s + 13), update_ne _ (by omega : s + 3 ≠ s + 12), update_ne _ (by omega : s + 3 ≠ s + 11), update_ne _ (by omega : s + 3 ≠ s + 10), update_ne _ (by omega : s + 3 ≠ s + 9), update_ne _ (by omega : s + 3 ≠ s + 8), update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 14), update_ne _ (by omega : s + 4 ≠ s + 13), update_ne _ (by omega : s + 4 ≠ s + 12), update_ne _ (by omega : s + 4 ≠ s + 11), update_ne _ (by omega : s + 4 ≠ s + 10), update_ne _ (by omega : s + 4 ≠ s + 9), update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 14), update_ne _ (by omega : s + 5 ≠ s + 13), update_ne _ (by omega : s + 5 ≠ s + 12), update_ne _ (by omega : s + 5 ≠ s + 11), update_ne _ (by omega : s + 5 ≠ s + 10), update_ne _ (by omega : s + 5 ≠ s + 9), update_ne _ (by omega : s + 5 ≠ s + 8), update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
  have hz0 : ρ' (s + 6) = z.d0 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 14), update_ne _ (by omega : s + 6 ≠ s + 13), update_ne _ (by omega : s + 6 ≠ s + 12), update_ne _ (by omega : s + 6 ≠ s + 11), update_ne _ (by omega : s + 6 ≠ s + 10), update_ne _ (by omega : s + 6 ≠ s + 9), update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
  have hz1 : ρ' (s + 7) = z.d1 := by simp [ρ', update_ne _ (by omega : s + 7 ≠ s + 14), update_ne _ (by omega : s + 7 ≠ s + 13), update_ne _ (by omega : s + 7 ≠ s + 12), update_ne _ (by omega : s + 7 ≠ s + 11), update_ne _ (by omega : s + 7 ≠ s + 10), update_ne _ (by omega : s + 7 ≠ s + 9), update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
  have hz2 : ρ' (s + 8) = z.d2 := by simp [ρ', update_ne _ (by omega : s + 8 ≠ s + 14), update_ne _ (by omega : s + 8 ≠ s + 13), update_ne _ (by omega : s + 8 ≠ s + 12), update_ne _ (by omega : s + 8 ≠ s + 11), update_ne _ (by omega : s + 8 ≠ s + 10), update_ne _ (by omega : s + 8 ≠ s + 9), update_self]
  have hu0 : ρ' (s + 9) = u.d0 := by simp [ρ', update_ne _ (by omega : s + 9 ≠ s + 14), update_ne _ (by omega : s + 9 ≠ s + 13), update_ne _ (by omega : s + 9 ≠ s + 12), update_ne _ (by omega : s + 9 ≠ s + 11), update_ne _ (by omega : s + 9 ≠ s + 10), update_self]
  have hu1 : ρ' (s + 10) = u.d1 := by simp [ρ', update_ne _ (by omega : s + 10 ≠ s + 14), update_ne _ (by omega : s + 10 ≠ s + 13), update_ne _ (by omega : s + 10 ≠ s + 12), update_ne _ (by omega : s + 10 ≠ s + 11), update_self]
  have hu2 : ρ' (s + 11) = u.d2 := by simp [ρ', update_ne _ (by omega : s + 11 ≠ s + 14), update_ne _ (by omega : s + 11 ≠ s + 13), update_ne _ (by omega : s + 11 ≠ s + 12), update_self]
  have hv0 : ρ' (s + 12) = v.d0 := by simp [ρ', update_ne _ (by omega : s + 12 ≠ s + 14), update_ne _ (by omega : s + 12 ≠ s + 13), update_self]
  have hv1 : ρ' (s + 13) = v.d1 := by simp [ρ', update_ne _ (by omega : s + 13 ≠ s + 14), update_self]
  have hv2 : ρ' (s + 14) = v.d2 := by simp [ρ', update_self]
  have hNeP : s + 369 ≠ A.tAdd.pos := by have hlt : A.tAdd.pos < s := (by avLt hA); omega
  rw [eval_andList_iff, eval_fRelPi P hNeP (by omega) (by omega) (by omega),
      hLt' A.tAdd.pos (by avLt hA), hx0, hu1, hv2] at h1
  apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  have hNe1 : s + 366 ≠ A.tAdd.neg := by have hlt : A.tAdd.neg < s := (by avLt hA); omega
  have hNe2 : s + 367 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  have hNe3 : s + 368 ≠ A.tSucc.neg := by have hlt : A.tSucc.neg < s := (by avLt hA); omega
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hx0, hx1, hx2]; exact x.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hy0, hy1, hy2]; exact y.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hz0, hz1, hz2]; exact z.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hu0, hu1, hu2]; exact u.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
        semElemN_congr P (fun w hw => hLt' w (hA w hw)), hv0, hv1, hv2]; exact v.ok
  · rw [eval_fRelSig P hNe1 (by omega) (by omega) (by omega), hLt' A.tAdd.neg (by avLt hA), hx0, hy1, hz2]; exact hAdd
  · rw [eval_fRel2Sig P hNe2 (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hy0, hu1]; exact hSy
  · rw [eval_fRel2Sig P hNe3 (by omega) (by omega), hLt' A.tSucc.neg (by avLt hA), hz0, hv1]; exact hSz

private theorem eval_qplus_lt_of_add {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∀ x d y : CodedNat P A ρ, d.d0 ≠ ρ A.n0_0 →
      SemRel3Sig P (ρ A.tAdd.neg) x.d0 d.d1 y.d2 →
      SemRel2Pi P (ρ A.tLtN.pos) x.d0 y.d1 := by
  have hQP := eval_andList_at hEval 3 (by simp)
  dsimp only [Assign, axQPlusAndPair, List.getElem_cons_succ, List.getElem_cons_zero] at hQP
  intro x d y hdNe0 hAddXY
  have hC := eval_andList_at hQP 15 (by simp)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
  have h1 := hC x.d0 x.d1 x.d2 y.d0 y.d1 y.d2 d.d0 d.d1 d.d2
  let ρ' := update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) d.d0) (s + 7) d.d1) (s + 8) d.d2
  rw [show update (update (update (update (update (update (update (update (update ρ
    s x.d0) (s + 1) x.d1) (s + 2) x.d2) (s + 3) y.d0) (s + 4) y.d1) (s + 5) y.d2)
    (s + 6) d.d0) (s + 7) d.d1) (s + 8) d.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 8), update_ne _ (by omega : v ≠ s + 7),
               update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 5),
               update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3),
               update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1),
               update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = x.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = x.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = x.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 8), update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 8), update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = y.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 8), update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
  have hd0 : ρ' (s + 6) = d.d0 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
  have hd1 : ρ' (s + 7) = d.d1 := by simp [ρ', update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
  have hd2 : ρ' (s + 8) = d.d2 := by simp [ρ', update_self]
  have hNeP : s + 590 ≠ A.tLtN.pos := by have hlt : A.tLtN.pos < s := (by avLt hA); omega
  rw [eval_andList_iff, eval_fRel2Pi P hNeP (by omega) (by omega),
      hLt' A.tLtN.pos (by avLt hA), hx0, hy1] at h1
  apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  have hNeA : s + 589 ≠ A.tAdd.neg := by have hlt : A.tAdd.neg < s := (by avLt hA); omega
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact x.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact y.ok
  · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt' v (hA v hv)), hd0, hd1, hd2]; exact d.ok
  · rw [eval_neg, eval_fEq P, hd0, hLt' A.n0_0 (by avLt hA)]; exact hdNe0
  · rw [eval_fRelSig P hNeA (by omega) (by omega) (by omega), hLt' A.tAdd.neg (by avLt hA), hx0, hd1, hy2]; exact hAddXY

private theorem eval_indepU_all {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    let Urel : CodedNat P A ρ → D → Prop := fun n w =>
      InIdeal P (ρ A.aL) (ρ A.bL) w ∧ SemBridge P ρ A.bpU n.d0 w
    (∀ n, ∃ w, Urel n w) ∧
    (∀ k n w1 w2, SemRel2Sig P (ρ A.tLtN.neg) k.d0 n.d1 → Urel k w1 → Urel n w2 → P.le k.d0 w2) ∧
    (∀ n w, Urel n w → ¬ P.le n.d0 w) := by
  have hIndep := eval_andList_at hEval 6 (by simp)
  dsimp only [Assign, axIndepU, List.getElem_cons_succ, List.getElem_cons_zero] at hIndep
  have hbpU : ∀ v ∈ A.bpU.vars, v < s := fun v hv =>
    hA v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inr hv))
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hC := eval_andList_at hIndep 0 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    have h1 := hC n.d0 n.d1 n.d2
    let ρ' := update (update (update ρ s n.d0) (s + 1) n.d1) (s + 2) n.d2
    rw [show update (update (update ρ s n.d0) (s + 1) n.d1) (s + 2) n.d2 = ρ' from rfl] at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have hPrem : eval P.le (fElemN A s (s + 1) (s + 2) (s + 8)) ρ' := by
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv))]
      have h0 : ρ' s = n.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
      have h1' : ρ' (s + 1) = n.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
      have h2' : ρ' (s + 2) = n.d2 := by simp [ρ', update_self]
      rw [h0, h1', h2']; exact n.ok
    rcases h1 hPrem with ⟨w, hw⟩
    let ρ'' := update ρ' (s + 6) w
    rw [show update ρ' (s + 6) w = ρ'' from rfl] at hw
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s + 6)]; exact hLt' v hlt
    rw [eval_and, eval_fInIdeal P,
        eval_fBridgeGraph P A.bpU (by omega) (by omega) (fun v hv => by have := hbpU v hv; omega)] at hw
    have hn0 : ρ'' s = n.d0 := by simp [ρ'', ρ', update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have hw0 : ρ'' (s + 6) = w := by simp [ρ'', update_self]
    have hL : InIdeal P (ρ A.aL) (ρ A.bL) w := by
      have h := hw.1; rw [hw0, hLt'' A.aL (by avLt hA), hLt'' A.bL (by avLt hA)] at h; exact h
    have hBr : SemBridge P ρ A.bpU n.d0 w := by
      have h := hw.2; rw [semBridge_congr P (fun v hv => hLt'' v (hbpU v hv)), hn0, hw0] at h; exact h
    exact ⟨w, hL, hBr⟩
  · intro k n w1 w2 hlt hk hn
    have hC := eval_andList_at hIndep 1 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    have h1 := hC k.d0 k.d1 k.d2 n.d0 n.d1 n.d2 w1 w2
    let ρ' := update (update (update (update (update (update (update (update ρ
      (s + 3) k.d0) (s + 4) k.d1) (s + 5) k.d2) s n.d0) (s + 1) n.d1) (s + 2) n.d2)
      (s + 6) w1) (s + 7) w2
    rw [show update (update (update (update (update (update (update (update ρ
      (s + 3) k.d0) (s + 4) k.d1) (s + 5) k.d2) s n.d0) (s + 1) n.d1) (s + 2) n.d2)
      (s + 6) w1) (s + 7) w2 = ρ' from rfl] at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 7), update_ne _ (by omega : v ≠ s + 6),
                 update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1),
                 update_ne _ (by omega : v ≠ s), update_ne _ (by omega : v ≠ s + 5),
                 update_ne _ (by omega : v ≠ s + 4), update_ne _ (by omega : v ≠ s + 3)]
    have hk0 : ρ' (s + 3) = k.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 7), update_ne _ (by omega : s + 3 ≠ s + 6), update_ne _ (by omega : s + 3 ≠ s + 2), update_ne _ (by omega : s + 3 ≠ s + 1), update_ne _ (by omega : s + 3 ≠ s), update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
    have hk1 : ρ' (s + 4) = k.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), update_ne _ (by omega : s + 4 ≠ s + 2), update_ne _ (by omega : s + 4 ≠ s + 1), update_ne _ (by omega : s + 4 ≠ s), update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
    have hk2 : ρ' (s + 5) = k.d2 := by simp [ρ', update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_ne _ (by omega : s + 5 ≠ s + 2), update_ne _ (by omega : s + 5 ≠ s + 1), update_ne _ (by omega : s + 5 ≠ s), update_self]
    have hn0 : ρ' s = n.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have hn1 : ρ' (s + 1) = n.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have hn2 : ρ' (s + 2) = n.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 7), update_ne _ (by omega : s + 2 ≠ s + 6), update_self]
    have hw1 : ρ' (s + 6) = w1 := by simp [ρ', update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
    have hw2 : ρ' (s + 7) = w2 := by simp [ρ', update_self]
    rw [eval_andList_iff, eval_and, eval, eval, hk0, hw2] at h1
    have hRes := h1 (by
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      have hNeL : s + 48 ≠ A.tLtN.neg := by have hlt' : A.tLtN.neg < s := (by avLt hA); omega
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hk0, hk1, hk2]; exact k.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hn0, hn1, hn2]; exact n.ok
      · rw [eval_fInIdeal P, hw1, hLt' A.aL (by avLt hA), hLt' A.bL (by avLt hA)]; exact hk.1
      · rw [eval_fInIdeal P, hw2, hLt' A.aL (by avLt hA), hLt' A.bL (by avLt hA)]; exact hn.1
      · rw [eval_fRel2Sig P hNeL (by omega) (by omega), hLt' A.tLtN.neg (by avLt hA), hk0, hn1]; exact hlt
      · rw [eval_fBridgeGraph P A.bpU (by omega) (by omega) (fun v hv => by have := hbpU v hv; omega),
            semBridge_congr P (fun v hv => hLt' v (hbpU v hv)), hk0, hw1]; exact hk.2
      · rw [eval_fBridgeGraph P A.bpU (by omega) (by omega) (fun v hv => by have := hbpU v hv; omega),
            semBridge_congr P (fun v hv => hLt' v (hbpU v hv)), hn0, hw2]; exact hn.2)
    exact hRes.1
  · intro n w hn
    have hC := eval_andList_at hIndep 2 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hC
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    have h1 := hC n.d0 n.d1 n.d2 w
    let ρ' := update (update (update (update ρ s n.d0) (s + 1) n.d1) (s + 2) n.d2) (s + 6) w
    rw [show update (update (update (update ρ s n.d0) (s + 1) n.d1) (s + 2) n.d2) (s + 6) w = ρ' from rfl] at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 6), update_ne _ (by omega : v ≠ s + 2),
                 update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have hn0 : ρ' s = n.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have hn1 : ρ' (s + 1) = n.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have hn2 : ρ' (s + 2) = n.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 6), update_self]
    have hw0 : ρ' (s + 6) = w := by simp [ρ', update_self]
    rw [eval_andList_iff, eval_neg, eval, hn0, hw0] at h1
    apply h1; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv)), hn0, hn1, hn2]; exact n.ok
    · rw [eval_fInIdeal P, hw0, hLt' A.aL (by avLt hA), hLt' A.bL (by avLt hA)]; exact hn.1
    · rw [eval_fBridgeGraph P A.bpU (by omega) (by omega) (fun v hv => by have := hbpU v hv; omega),
          semBridge_congr P (fun v hv => hLt' v (hbpU v hv)), hn0, hw0]; exact hn.2

private theorem eval_induction2nd_all {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (succN : CodedNat P A ρ → CodedNat P A ρ)
    (hSuccSpec : ∀ x, SemRel2Sig P (ρ A.tSucc.neg) x.d0 (succN x).d1) :
    ∀ u v : D,
      (P.le (ρ A.n0_0) u ∧ P.le (ρ A.n0_0) v) →
      (∀ k : CodedNat P A ρ, (P.le k.d0 u ∧ P.le k.d0 v) → (P.le (succN k).d0 u ∧ P.le (succN k).d0 v)) →
      ∀ n : CodedNat P A ρ, P.le n.d0 u ∧ P.le n.d0 v := by
  have hInd := eval_andList_at hEval 5 (by simp)
  dsimp only [Assign, List.getElem_cons_succ, List.getElem_cons_zero] at hInd
  have hSuccFuncSig := eval_qplus_succ_func P A mrdp s hA ρ hEval
  intro u v hBase hStep n
  simp only [axInduction2nd, allList, List.foldr_cons, List.foldr_nil, eval] at hInd
  have h1 := hInd u v n.d0 n.d1 n.d2
  let ρ' := update (update (update (update (update ρ s u) (s + 1) v) (s + 2) n.d0) (s + 3) n.d1) (s + 4) n.d2
  rw [show update (update (update (update (update ρ s u) (s + 1) v) (s + 2) n.d0) (s + 3) n.d1) (s + 4) n.d2 = ρ' from rfl] at h1
  have hLt' : ∀ w, w < s → ρ' w = ρ w := fun w hlt => by
    simp only [ρ', update_ne _ (by omega : w ≠ s + 4), update_ne _ (by omega : w ≠ s + 3),
               update_ne _ (by omega : w ≠ s + 2), update_ne _ (by omega : w ≠ s + 1),
               update_ne _ (by omega : w ≠ s)]
  have hu : ρ' s = u := by simp [ρ', update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hv : ρ' (s + 1) = v := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hn0 : ρ' (s + 2) = n.d0 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hn1 : ρ' (s + 3) = n.d1 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hn2 : ρ' (s + 4) = n.d2 := by simp [ρ', update_self]
  rw [eval_and, eval_fInIdeal P, eval_fInIdeal P,
      eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
      semElemN_congr P (fun w hw => hLt' w (hA w hw)),
      hLt' A.n0_0 (by avLt hA), hu, hv, hn0, hn1, hn2] at h1
  have hStepEval : eval P.le
      (allList [s + 5, s + 6, s + 7, s + 8, s + 9, s + 10]
        (imp (andList [fElemN A (s + 5) (s + 6) (s + 7) (s + 11),
                       fElemN A (s + 8) (s + 9) (s + 10) (s + 22),
                       fRel2Sig A.tSucc.neg (s + 5) (s + 9) (s + 33),
                       fInIdeal (s + 5) s (s + 1)])
             (fInIdeal (s + 8) s (s + 1)))) ρ' := by
    simp only [allList, List.foldr_cons, List.foldr_nil, eval]
    intro k0 k1 k2 m0 m1 m2 hPrem
    let ρ'' := update (update (update (update (update (update ρ' (s + 5) k0) (s + 6) k1) (s + 7) k2)
      (s + 8) m0) (s + 9) m1) (s + 10) m2
    rw [show update (update (update (update (update (update ρ' (s + 5) k0) (s + 6) k1) (s + 7) k2)
      (s + 8) m0) (s + 9) m1) (s + 10) m2 = ρ'' from rfl] at hPrem ⊢
    have hLt'' : ∀ w, w < s → ρ'' w = ρ w := fun w hlt => by
      simp only [ρ'', update_ne _ (by omega : w ≠ s + 10), update_ne _ (by omega : w ≠ s + 9),
                 update_ne _ (by omega : w ≠ s + 8), update_ne _ (by omega : w ≠ s + 7),
                 update_ne _ (by omega : w ≠ s + 6), update_ne _ (by omega : w ≠ s + 5)]
      exact hLt' w hlt
    have hu'' : ρ'' s = u := by simp [ρ'', update_ne _ (by omega : s ≠ s + 10), update_ne _ (by omega : s ≠ s + 9), update_ne _ (by omega : s ≠ s + 8), update_ne _ (by omega : s ≠ s + 7), update_ne _ (by omega : s ≠ s + 6), update_ne _ (by omega : s ≠ s + 5), hu]
    have hv'' : ρ'' (s + 1) = v := by simp [ρ'', update_ne _ (by omega : s + 1 ≠ s + 10), update_ne _ (by omega : s + 1 ≠ s + 9), update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), update_ne _ (by omega : s + 1 ≠ s + 5), hv]
    have hk0 : ρ'' (s + 5) = k0 := by simp [ρ'', update_ne _ (by omega : s + 5 ≠ s + 10), update_ne _ (by omega : s + 5 ≠ s + 9), update_ne _ (by omega : s + 5 ≠ s + 8), update_ne _ (by omega : s + 5 ≠ s + 7), update_ne _ (by omega : s + 5 ≠ s + 6), update_self]
    have hk1 : ρ'' (s + 6) = k1 := by simp [ρ'', update_ne _ (by omega : s + 6 ≠ s + 10), update_ne _ (by omega : s + 6 ≠ s + 9), update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
    have hk2 : ρ'' (s + 7) = k2 := by simp [ρ'', update_ne _ (by omega : s + 7 ≠ s + 10), update_ne _ (by omega : s + 7 ≠ s + 9), update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
    have hm0 : ρ'' (s + 8) = m0 := by simp [ρ'', update_ne _ (by omega : s + 8 ≠ s + 10), update_ne _ (by omega : s + 8 ≠ s + 9), update_self]
    have hm1 : ρ'' (s + 9) = m1 := by simp [ρ'', update_ne _ (by omega : s + 9 ≠ s + 10), update_self]
    have hm2 : ρ'' (s + 10) = m2 := by simp [ρ'', update_self]
    rw [eval_andList_iff] at hPrem
    have hK : SemElemN P A ρ k0 k1 k2 := by
      have h := hPrem (fElemN A (s + 5) (s + 6) (s + 7) (s + 11)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
          semElemN_congr P (fun w hw => hLt'' w (hA w hw)), hk0, hk1, hk2] at h; exact h
    have hM : SemElemN P A ρ m0 m1 m2 := by
      have h := hPrem (fElemN A (s + 8) (s + 9) (s + 10) (s + 22)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun w hw => by have := hA w hw; omega),
          semElemN_congr P (fun w hw => hLt'' w (hA w hw)), hm0, hm1, hm2] at h; exact h
    have hS : SemRel2Sig P (ρ A.tSucc.neg) k0 m1 := by
      have h := hPrem (fRel2Sig A.tSucc.neg (s + 5) (s + 9) (s + 33)) (by simp)
      have hNeS : s + 33 ≠ A.tSucc.neg := by have hlt' : A.tSucc.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hNeS (by omega) (by omega), hLt'' A.tSucc.neg (by avLt hA), hk0, hm1] at h; exact h
    have hKI : P.le k0 u ∧ P.le k0 v := by
      have h := hPrem (fInIdeal (s + 5) s (s + 1)) (by simp)
      rw [eval_fInIdeal P, hk0, hu'', hv''] at h; exact h
    let kC : CodedNat P A ρ := ⟨k0, k1, k2, hK⟩
    let mC : CodedNat P A ρ := ⟨m0, m1, m2, hM⟩
    have hmEq : mC = succN kC := hSuccFuncSig kC mC (succN kC) hS (hSuccSpec kC)
    rw [eval_fInIdeal P, hm0, hu'', hv'']
    have hRes := hStep kC hKI
    rw [← congrArg CodedNat.d0 hmEq] at hRes
    exact hRes
  exact h1 ⟨hBase, hStepEval⟩ n.ok

/--
  **TARSKI ANTI-CHEAT STANDARDNESS THEOREM (Zero Custom Axioms):**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` (with `A.vars < s`),
  we construct an `Algebra.CodedArith P.toDegreePoset (CodedNat P A ρ)` whose
  zero is `(ρ A.n0_0, ρ A.n0_1, ρ A.n0_2)`, whose successor satisfies `A.tSucc`,
  and whose `is_standard` proof forces **every** coded natural number `n : CodedNat P A ρ`
  to equal `M.numeral k` for some standard `k : ℕ`!
-/
theorem eval_assign_standard_nat {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ) :
    ∃ M : CodedArith P.toDegreePoset (CodedNat P A ρ),
      M.code = CodedNat.d0 ∧
      M.zero.d0 = ρ A.n0_0 ∧
      (∀ x : CodedNat P A ρ, SemRel2Sig P (ρ A.tSucc.neg) x.d0 (M.succ x).d1) ∧
      (∀ x : CodedNat P A ρ, SemRel2Pi P (ρ A.tSucc.pos) x.d0 (M.succ x).d1) ∧
      (∀ x y z : CodedNat P A ρ,
        SemRel2Pi P (ρ A.tSucc.pos) x.d0 y.d1 →
        SemRel2Pi P (ρ A.tSucc.pos) x.d0 z.d1 → y = z) ∧
      (∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k) := by
  have hConst := eval_andList_at hEval 0 (by simp)
  have hComp  := eval_andList_at hEval 1 (by simp)
  dsimp only [Assign, axConstants, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hConst hComp
  have hCompSucc := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 4 (by simp))
  have hCompAdd := eval_axComp3_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 5 (by simp))
  have hCompLtN := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 8 (by simp))
  have hZeroOk : SemElemN P A ρ (ρ A.n0_0) (ρ A.n0_1) (ρ A.n0_2) := by
    have h0 := eval_andList_at hConst 0 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    exact (eval_fElemN P A (by avLt hA) (by avLt hA) (by avLt hA)
      (fun v hv => by have := hA v hv; omega) ρ).mp h0
  let zeroN : CodedNat P A ρ := ⟨ρ A.n0_0, ρ A.n0_1, ρ A.n0_2, hZeroOk⟩
  have hSuccTot  := eval_qplus_succ_tot P A mrdp s hA ρ hEval
  have hSuccFunc := eval_qplus_succ_func P A mrdp s hA ρ hEval
  let succN : CodedNat P A ρ → CodedNat P A ρ := fun x => Classical.choose (hSuccTot x)
  have hSuccSpec : ∀ x, SemRel2Sig P (ρ A.tSucc.neg) x.d0 (succN x).d1 :=
    fun x => Classical.choose_spec (hSuccTot x)
  have hSuccSpecPi : ∀ x, SemRel2Pi P (ρ A.tSucc.pos) x.d0 (succN x).d1 :=
    fun x => (hCompSucc x.d0 (succN x).d1 x.ok.1 (succN x).ok.2.1).mpr (hSuccSpec x)
  have hSuccFuncPi : ∀ x y z : CodedNat P A ρ,
      SemRel2Pi P (ρ A.tSucc.pos) x.d0 y.d1 → SemRel2Pi P (ρ A.tSucc.pos) x.d0 z.d1 → y = z :=
    fun x y z h1 h2 => hSuccFunc x y z
      ((hCompSucc x.d0 y.d1 x.ok.1 y.ok.2.1).mp h1)
      ((hCompSucc x.d0 z.d1 x.ok.1 z.ok.2.1).mp h2)
  have hAddTot  := eval_qplus_add_tot P A mrdp s hA ρ hEval
  have hAddFunc := eval_qplus_add_func P A mrdp s hA ρ hEval
  let addN : CodedNat P A ρ → CodedNat P A ρ → CodedNat P A ρ :=
    fun x y => Classical.choose (hAddTot x y)
  have hAddSpec : ∀ x y, SemRel3Sig P (ρ A.tAdd.neg) x.d0 y.d1 (addN x y).d2 :=
    fun x y => Classical.choose_spec (hAddTot x y)
  rcases eval_indepU_all P A mrdp s hA ρ hEval with ⟨hUTot, hUMono, hUNonmem⟩
  let M : CodedArith P.toDegreePoset (CodedNat P A ρ) := {
    code := CodedNat.d0
    zero := zeroN
    succ := succN
    add  := addN
    ltN  := fun x y => SemRel2Sig P (ρ A.tLtN.neg) x.d0 y.d1
    succ_ne_zero := fun x heq =>
      eval_qplus_succ_ne_zero P A mrdp s hA ρ hEval x (succN x) (hSuccSpec x) (congrArg CodedNat.d0 heq)
    pred_exists := fun x hne => by
      have hne0 : x.d0 ≠ ρ A.n0_0 := fun h0 => hne (codedNat_ext_of_eval P A mrdp s hA ρ hEval h0)
      rcases eval_qplus_pred P A mrdp s hA ρ hEval x hne0 with ⟨y, hy⟩
      exact ⟨y, hSuccFunc y (succN y) x (hSuccSpec y) hy⟩
    zero_add := fun x =>
      hAddFunc zeroN x (addN zeroN x) x (hAddSpec zeroN x)
        ((hCompAdd zeroN.d0 x.d1 x.d2 zeroN.ok.1 x.ok.2.1 x.ok.2.2.1).mp
          (eval_qplus_zero_add P A mrdp s hA ρ hEval x))
    succ_add := fun x y =>
      hAddFunc (succN x) y (addN (succN x) y) (succN (addN x y)) (hAddSpec (succN x) y)
        ((hCompAdd (succN x).d0 y.d1 (succN (addN x y)).d2 (succN x).ok.1 y.ok.2.1 (succN (addN x y)).ok.2.2.1).mp
          (eval_qplus_succ_add P A mrdp s hA ρ hEval x y (addN x y) (succN x) (succN (addN x y))
            (hAddSpec x y) (hSuccSpec x) (hSuccSpec (addN x y))))
    add_succ := fun x y =>
      hAddFunc x (succN y) (addN x (succN y)) (succN (addN x y)) (hAddSpec x (succN y))
        ((hCompAdd x.d0 (succN y).d1 (succN (addN x y)).d2 x.ok.1 (succN y).ok.2.1 (succN (addN x y)).ok.2.2.1).mp
          (eval_qplus_add_succ P A mrdp s hA ρ hEval x y (addN x y) (succN y) (succN (addN x y))
            (hAddSpec x y) (hSuccSpec y) (hSuccSpec (addN x y))))
    lt_of_add := fun x d y hdNe hEqY => by
      have hdNe0 : d.d0 ≠ ρ A.n0_0 := fun h0 => hdNe (codedNat_ext_of_eval P A mrdp s hA ρ hEval h0)
      have hAddXY : SemRel3Sig P (ρ A.tAdd.neg) x.d0 d.d1 y.d2 := by rw [← hEqY]; exact hAddSpec x d
      exact (hCompLtN x.d0 y.d1 x.ok.1 y.ok.2.1).mp
        (eval_qplus_lt_of_add P A mrdp s hA ρ hEval x d y hdNe0 hAddXY)
    U            := fun n w => InIdeal P (ρ A.aL) (ρ A.bL) w ∧ SemBridge P ρ A.bpU n.d0 w
    U_tot        := hUTot
    U_mono       := hUMono
    U_nonmem     := hUNonmem
    ind_exact_pair := eval_induction2nd_all P A mrdp s hA ρ hEval succN hSuccSpec
  }
  exact ⟨M, rfl, rfl, hSuccSpec, hSuccSpecPi, hSuccFuncPi, M.is_standard⟩

/--
  **AUTOMATIC STANDARD REAL-PRESERVATION COROLLARY (Zero External Numeral Hypotheses!):**
  Composes `eval_assign_standard_nat` + `eval_extends_preserves_reals`:
  from **ONLY** `eval P.le (Assign A1 mrdp s) ρ`, `eval P.le (Assign A2 mrdp s) ρ`,
  and `eval P.le (Extends A1 A2 bpIota s) ρ`, both models automatically have canonical
  standard numeral bijections `M1.numeral : ℕ ≃ CodedNat P A1 ρ` and
  `M2.numeral : ℕ ≃ CodedNat P A2 ρ`, AND `ι` preserves every natural number,
  every coded real's exact bit-set, and every ideal value `f₂(ι(X)) = f₁(X)`!
-/
theorem eval_extends_preserves_reals_standard {D : Type} (P : DegreePosetZero D)
    (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA1 : ∀ v ∈ A1.vars, v < s) (hA2 : ∀ v ∈ A2.vars, v < s) (hbp : ∀ v ∈ bpIota.vars, v < s)
    (ρ : Nat → D)
    (hEval1 : eval P.le (Assign A1 mrdp s) ρ)
    (hEval2 : eval P.le (Assign A2 mrdp s) ρ)
    (hExt   : eval P.le (Extends A1 A2 bpIota s) ρ) :
    ∃ (M1 : CodedArith P.toDegreePoset (CodedNat P A1 ρ))
      (M2 : CodedArith P.toDegreePoset (CodedNat P A2 ρ)),
      (∀ n : CodedNat P A1 ρ, ∃ k : Nat, n = M1.numeral k) ∧
      (∀ n : CodedNat P A2 ρ, ∃ k : Nat, n = M2.numeral k) ∧
      (∀ k : Nat, SemBridge P ρ bpIota (M1.numeral k).d0 (M2.numeral k).d0) ∧
      (∀ X : CodedReal P A1 ρ, ∃ Y : CodedReal P A2 ρ,
        SemBridge P ρ bpIota X.d0 Y.d0 ∧
        (∀ k : Nat, SemRel2Sig P (ρ A1.tMem.neg) (M1.numeral k).d0 X.d1 ↔
                    SemRel2Sig P (ρ A2.tMem.neg) (M2.numeral k).d0 Y.d1) ∧
        (∀ d1 d2, InIdeal P (ρ A1.aI) (ρ A1.bI) d1 → InIdeal P (ρ A2.aI) (ρ A2.bI) d2 →
          SemBridge P ρ A1.bpF X.d0 d1 → SemBridge P ρ A2.bpF Y.d0 d2 → d1 = d2)) := by
  rcases eval_assign_standard_nat P A1 mrdp s hA1 ρ hEval1 with
    ⟨M1, _, hZ1, hS1Sig, _, _, hStd1⟩
  rcases eval_assign_standard_nat P A2 mrdp s hA2 ρ hEval2 with
    ⟨M2, _, hZ2, _, hS2Pi, hFunc2, hStd2⟩
  rcases eval_extends_preserves_reals P A1 A2 bpIota mrdp s hA1 hA2 hbp ρ hEval1 hEval2 hExt
      M1.numeral M2.numeral hZ1 hZ2 (fun k => hS1Sig (M1.numeral k))
      (fun k => hS2Pi (M2.numeral k)) hFunc2 with ⟨hNum, hReal⟩
  exact ⟨M1, M2, hStd1, hStd2, hNum, hReal⟩

/-! ### 7. End-to-End Tarski Evaluation Bridge for `PhiSigma6_d` and `PhiPi6_d` -/

theorem eval_exList_iff {D : Type} (leR : D → D → Prop) (vs : List Nat) (φ : Formula) (ρ : Nat → D) :
    eval leR (exList vs φ) ρ ↔ ∃ ρ' : Nat → D, (∀ v, v ∉ vs → ρ' v = ρ v) ∧ eval leR φ ρ' := by
  induction vs generalizing ρ with
  | nil =>
    simp only [exList, List.foldr_nil]
    exact ⟨fun h => ⟨ρ, fun _ _ => rfl, h⟩, fun ⟨ρ', hEq, h⟩ => by
      have : ρ' = ρ := funext fun v => hEq v (by simp)
      rw [← this]; exact h⟩
  | cons x xs ih =>
    simp only [exList, List.foldr_cons, eval, List.mem_cons, not_or]
    constructor
    · rintro ⟨a, ha⟩
      rcases (ih (update ρ x a)).mp ha with ⟨ρ', hAgree, hEval⟩
      refine ⟨ρ', fun v ⟨hvx, hvxs⟩ => ?_, hEval⟩
      rw [hAgree v hvxs, update_ne _ hvx]
    · rintro ⟨ρ', hAgree, hEval⟩
      refine ⟨ρ' x, (ih (update ρ x (ρ' x))).mpr ⟨ρ', fun v hvxs => ?_, hEval⟩⟩
      by_cases hvx : v = x
      · subst hvx; simp [update_self]
      · rw [update_ne _ hvx]; exact hAgree v ⟨hvx, hvxs⟩

theorem eval_allList_iff {D : Type} (leR : D → D → Prop) (vs : List Nat) (φ : Formula) (ρ : Nat → D) :
    eval leR (allList vs φ) ρ ↔ ∀ ρ' : Nat → D, (∀ v, v ∉ vs → ρ' v = ρ v) → eval leR φ ρ' := by
  induction vs generalizing ρ with
  | nil =>
    simp only [allList, List.foldr_nil]
    exact ⟨fun h ρ' hEq => by
      have : ρ' = ρ := funext fun v => hEq v (by simp)
      rw [this]; exact h,
           fun h => h ρ (fun _ _ => rfl)⟩
  | cons x xs ih =>
    simp only [allList, List.foldr_cons, eval, List.mem_cons, not_or]
    constructor
    · intro h ρ' hAgree
      apply (ih (update ρ x (ρ' x))).mp (h (ρ' x))
      intro v hvxs
      by_cases hvx : v = x
      · subst hvx; simp [update_self]
      · rw [update_ne _ hvx]; exact hAgree v ⟨hvx, hvxs⟩
    · intro h a
      apply (ih (update ρ x a)).mpr
      intro ρ' hAgree
      apply h ρ'
      intro v ⟨hvx, hvxs⟩
      rw [hAgree v hvxs, update_ne _ hvx]

/-! ### 7. Tarski Extensionality (`axMExt`) & Standard Pinning (`PinArith`) -/

/--
  **TARSKI EXTENSIONALITY OF `M` (`eval_axMExt` — Zero Custom Axioms):**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` (using Clause 11, `axMExt`),
  two coded reals `X, Y : CodedReal P A ρ` with the exact same members over `CodedNat P A ρ`
  are **equal** (`X = Y`). Combined with `eval_assign_standard_nat`, agreement on all
  standard numerals `M.numeral k` (`k : ℕ`) already forces `X = Y`!
-/
theorem eval_axMExt {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (X Y : CodedReal P A ρ)
    (hSame : ∀ k : CodedNat P A ρ,
      SemRel2Sig P (ρ A.tMem.neg) k.d0 X.d1 ↔ SemRel2Sig P (ρ A.tMem.neg) k.d0 Y.d1) :
    X = Y := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hExtM := eval_andList_at hEval 11 (by simp)
  dsimp only [Assign, axAllComp, axMExt, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hExtM
  have hCompMem := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 9 (by simp))
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hExtM
  have h1 := hExtM X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2
  let ρ' := update (update (update (update (update (update ρ s X.d0) (s + 1) X.d1) (s + 2) X.d2)
    (s + 3) Y.d0) (s + 4) Y.d1) (s + 5) Y.d2
  rw [show update (update (update (update (update (update ρ s X.d0) (s + 1) X.d1) (s + 2) X.d2)
    (s + 3) Y.d0) (s + 4) Y.d1) (s + 5) Y.d2 = ρ' from rfl] at h1
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4),
               update_ne _ (by omega : v ≠ s + 3), update_ne _ (by omega : v ≠ s + 2),
               update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = X.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 5), update_ne _ (by omega : s ≠ s + 4), update_ne _ (by omega : s ≠ s + 3), update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
  have hx1 : ρ' (s + 1) = X.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 5), update_ne _ (by omega : s + 1 ≠ s + 4), update_ne _ (by omega : s + 1 ≠ s + 3), update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
  have hx2 : ρ' (s + 2) = X.d2 := by simp [ρ', update_ne _ (by omega : s + 2 ≠ s + 5), update_ne _ (by omega : s + 2 ≠ s + 4), update_ne _ (by omega : s + 2 ≠ s + 3), update_self]
  have hy0 : ρ' (s + 3) = Y.d0 := by simp [ρ', update_ne _ (by omega : s + 3 ≠ s + 5), update_ne _ (by omega : s + 3 ≠ s + 4), update_self]
  have hy1 : ρ' (s + 4) = Y.d1 := by simp [ρ', update_ne _ (by omega : s + 4 ≠ s + 5), update_self]
  have hy2 : ρ' (s + 5) = Y.d2 := by simp [ρ', update_self]
  rw [eval_andList_iff, eval_fEq P, hx0, hy0] at h1
  apply codedReal_ext_of_eval P A mrdp s hA ρ hEval
  apply h1
  intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
  · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok
  · simp only [eval]
    intro n0 n1 n2 hN
    let ρ'' := update (update (update ρ' (s + 6) n0) (s + 7) n1) (s + 8) n2
    rw [show update (update (update ρ' (s + 6) n0) (s + 7) n1) (s + 8) n2 = ρ'' from rfl] at hN ⊢
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hlt => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s + 8), update_ne _ (by omega : v ≠ s + 7),
                 update_ne _ (by omega : v ≠ s + 6)]
      exact hLt' v hlt
    have hn0 : ρ'' (s + 6) = n0 := by simp [ρ'', update_ne _ (by omega : s + 6 ≠ s + 8), update_ne _ (by omega : s + 6 ≠ s + 7), update_self]
    have hn1 : ρ'' (s + 7) = n1 := by simp [ρ'', update_ne _ (by omega : s + 7 ≠ s + 8), update_self]
    have hn2 : ρ'' (s + 8) = n2 := by simp [ρ'', update_self]
    have hx1'' : ρ'' (s + 1) = X.d1 := by simp [ρ'', update_ne _ (by omega : s + 1 ≠ s + 8), update_ne _ (by omega : s + 1 ≠ s + 7), update_ne _ (by omega : s + 1 ≠ s + 6), hx1]
    have hy1'' : ρ'' (s + 4) = Y.d1 := by simp [ρ'', update_ne _ (by omega : s + 4 ≠ s + 8), update_ne _ (by omega : s + 4 ≠ s + 7), update_ne _ (by omega : s + 4 ≠ s + 6), hy1]
    rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hn0, hn1, hn2] at hN
    let kC : CodedNat P A ρ := ⟨n0, n1, n2, hN⟩
    have hNeg20 : s + 20 ≠ A.tMem.neg := by have hlt : A.tMem.neg < s := (by avLt hA); omega
    have hPos21 : s + 21 ≠ A.tMem.pos := by have hlt : A.tMem.pos < s := (by avLt hA); omega
    have hNeg22 : s + 22 ≠ A.tMem.neg := by have hlt : A.tMem.neg < s := (by avLt hA); omega
    have hPos23 : s + 23 ≠ A.tMem.pos := by have hlt : A.tMem.pos < s := (by avLt hA); omega
    simp only [fIff2Delta1Pi1, eval_and, eval]
    rw [eval_fRel2Sig P hNeg20 (by omega) (by omega),
        eval_fRel2Pi  P hPos21 (by omega) (by omega),
        eval_fRel2Sig P hNeg22 (by omega) (by omega),
        eval_fRel2Pi  P hPos23 (by omega) (by omega),
        hLt'' A.tMem.neg (by avLt hA), hLt'' A.tMem.pos (by avLt hA), hn0, hx1'', hy1'']
    exact ⟨fun h => (hCompMem n0 Y.d1 hN.1 Y.ok.2.1).mpr ((hSame kC).mp h),
           fun h => (hCompMem n0 X.d1 hN.1 X.ok.2.1).mpr ((hSame kC).mpr h)⟩

/-- Helper: walking a successor chain `hd :: tl` in `M` lands at `M.numeral (k + tl.length)`. -/
private theorem walk_succ_chain {D : Type} (P : DegreePosetZero D) (A : AssignParams)
    (ρ : Nat → D) (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hSuccPi : ∀ x, SemRel2Pi P (ρ A.tSucc.pos) x.d0 (M.succ x).d1)
    (hSuccFunc : ∀ x y z : CodedNat P A ρ,
      SemRel2Pi P (ρ A.tSucc.pos) x.d0 y.d1 → SemRel2Pi P (ρ A.tSucc.pos) x.d0 z.d1 → y = z)
    (hd : Nat × Nat × Nat) (tl : List (Nat × Nat × Nat)) (k : Nat)
    (hHdOk : SemElemN P A ρ (ρ hd.1) (ρ hd.2.1) (ρ hd.2.2))
    (hHdEq : (⟨ρ hd.1, ρ hd.2.1, ρ hd.2.2, hHdOk⟩ : CodedNat P A ρ) = M.numeral k)
    (hTlOk : ∀ t ∈ tl, SemElemN P A ρ (ρ t.1) (ρ t.2.1) (ρ t.2.2))
    (hLinks : ∀ p ∈ (hd :: tl).zip ((hd :: tl).drop 1),
      SemRel2Pi P (ρ A.tSucc.pos) (ρ p.1.1) (ρ p.2.2.1)) :
    ∃ hLastOk : SemElemN P A ρ (ρ (chainLast hd tl).1) (ρ (chainLast hd tl).2.1) (ρ (chainLast hd tl).2.2),
      (⟨ρ (chainLast hd tl).1, ρ (chainLast hd tl).2.1, ρ (chainLast hd tl).2.2, hLastOk⟩ : CodedNat P A ρ) =
        M.numeral (k + tl.length) := by
  induction tl generalizing hd k with
  | nil => exact ⟨hHdOk, by simpa [chainLast] using hHdEq⟩
  | cons x xs ih =>
    have hxOk : SemElemN P A ρ (ρ x.1) (ρ x.2.1) (ρ x.2.2) := hTlOk x (by simp)
    have hLink0 : SemRel2Pi P (ρ A.tSucc.pos) (ρ hd.1) (ρ x.2.1) := by
      apply hLinks (hd, x)
      simp [List.drop, List.zip]
    let hdC : CodedNat P A ρ := ⟨ρ hd.1, ρ hd.2.1, ρ hd.2.2, hHdOk⟩
    let xC  : CodedNat P A ρ := ⟨ρ x.1, ρ x.2.1, ρ x.2.2, hxOk⟩
    have hxEq : xC = M.numeral (k + 1) := by
      have h1 : xC = M.succ hdC := hSuccFunc hdC xC (M.succ hdC) hLink0 (hSuccPi hdC)
      rw [h1]; dsimp only [hdC]; rw [hHdEq]; rfl
    have hSubLinks : ∀ p ∈ (x :: xs).zip ((x :: xs).drop 1),
        SemRel2Pi P (ρ A.tSucc.pos) (ρ p.1.1) (ρ p.2.2.1) := by
      intro p hp
      apply hLinks p
      cases xs with
      | nil => simp [List.drop, List.zip] at hp
      | cons y ys =>
        simp only [List.drop, List.zip, List.zipWith_cons_cons, List.mem_cons] at hp ⊢
        exact Or.inr hp
    rcases ih x (k + 1) hxOk hxEq (fun t ht => hTlOk t (by simp [ht])) hSubLinks with ⟨hL, hLEq⟩
    refine ⟨hL, ?_⟩
    simp only [chainLast, List.length_cons] at hLEq ⊢
    rw [show k + (xs.length + 1) = k + 1 + xs.length from by omega]
    exact hLEq

/--
  **TARSKI STANDARD PINNING THEOREM (`eval_pinArith_standard` — Zero Custom Axioms):**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` and
  `Formula.eval P.le (PinArith A jumps nums zd0 zd1 zd2 s) ρ` (with all vars `< s`),
  proves that in the standard `CodedArith` model `M` (`N ≃ ℕ`):
    1. `nums` pins `nLast` to the **exact standard numeral** `M.numeral nums.length` (`= e`);
    2. `A.z0` is empty (`∀ k : ℕ, ¬ (M.numeral k ∈_{M} z0)`);
    3. Every adjacent pair in `(A.z0 :: jumps)` satisfies `tJump`;
    4. `zd = (ρ zd0, ρ zd1, ρ zd2)` is a coded real in `M` satisfying
       `Tot(jLast, M.numeral nums.length)` and `Comp(jLast, M.numeral nums.length, zd)`!
-/
theorem eval_pinArith_standard {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs)
    (jumps nums : List (Nat × Nat × Nat)) (zd0 zd1 zd2 s : Nat)
    (hA : ∀ v ∈ A.vars, v < s)
    (hJ : ∀ t ∈ jumps, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s)
    (hN : ∀ t ∈ nums, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s)
    (hzd0 : zd0 < s) (hzd1 : zd1 < s) (hzd2 : zd2 < s)
    (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (hPin  : eval P.le (PinArith A jumps nums zd0 zd1 zd2 s) ρ) :
    ∃ (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
      (zd : CodedReal P A ρ),
      (∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k) ∧
      zd.d0 = ρ zd0 ∧ zd.d1 = ρ zd1 ∧ zd.d2 = ρ zd2 ∧
      (∀ k : Nat, ¬ SemRel2Sig P (ρ A.tMem.neg) (M.numeral k).d0 (ρ A.z0_1)) ∧
      (let z0t := (A.z0_0, A.z0_1, A.z0_2)
       let n0t := (A.n0_0, A.n0_1, A.n0_2)
       let jLast := chainLast z0t jumps
       let nLast := chainLast n0t nums
       ρ nLast.1 = (M.numeral nums.length).d0 ∧
       ρ nLast.2.1 = (M.numeral nums.length).d1 ∧
       (∀ p ∈ (z0t :: jumps).zip ((z0t :: jumps).drop 1),
         SemRel2Pi P (ρ A.tJump.pos) (ρ p.1.1) (ρ p.2.2.1)) ∧
       SemRel2Pi P (ρ A.tTot.pos) (ρ jLast.1) (M.numeral nums.length).d1 ∧
       SemRel3Pi P (ρ A.tComp.pos) (ρ jLast.1) (M.numeral nums.length).d1 zd.d2) := by
  rcases eval_assign_standard_nat P A mrdp s hA ρ hEval with
    ⟨M, _, hZ0, _, hSuccPi, hSuccFunc, hStd⟩
  rw [PinArith, eval_andList_iff] at hPin
  let z0t := (A.z0_0, A.z0_1, A.z0_2)
  let n0t := (A.n0_0, A.n0_1, A.n0_2)
  let jLast := chainLast z0t jumps
  let nLast := chainLast n0t nums
  have hjLastLt : jLast.1 < s ∧ jLast.2.1 < s ∧ jLast.2.2 < s := by
    have hmem := chainLast_mem z0t jumps
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · dsimp only [jLast]; rw [h]; dsimp only [z0t]; exact ⟨by avLt hA, by avLt hA, by avLt hA⟩
    · exact hJ _ h
  have hnLastLt : nLast.1 < s ∧ nLast.2.1 < s ∧ nLast.2.2 < s := by
    have hmem := chainLast_mem n0t nums
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · dsimp only [nLast]; rw [h]; dsimp only [n0t]; exact ⟨by avLt hA, by avLt hA, by avLt hA⟩
    · exact hN _ h
  -- 1. zd ∈ M
  have hZdOk : SemElemM P A ρ (ρ zd0) (ρ zd1) (ρ zd2) := by
    have h := hPin (fElemM A zd0 zd1 zd2 (s + 41)) (by simp)
    exact (eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega) ρ).mp h
  let zd : CodedReal P A ρ := ⟨ρ zd0, ρ zd1, ρ zd2, hZdOk⟩
  -- 2. z0 is empty
  have hZ0Empty : ∀ k : Nat, ¬ SemRel2Sig P (ρ A.tMem.neg) (M.numeral k).d0 (ρ A.z0_1) := by
    intro k
    have hC := hPin (allList [s, s + 1, s + 2]
      (imp (fElemN A s (s + 1) (s + 2) (s + 3)) (neg (fRel2Sig A.tMem.neg s A.z0_1 (s + 14))))) (by simp)
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    let nk := M.numeral k
    have h1 := hC nk.d0 nk.d1 nk.d2
    let ρ' := update (update (update ρ s nk.d0) (s + 1) nk.d1) (s + 2) nk.d2
    rw [show update (update (update ρ s nk.d0) (s + 1) nk.d1) (s + 2) nk.d2 = ρ' from rfl] at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have h0 : ρ' s = nk.d0 := by simp [ρ', update_ne _ (by omega : s ≠ s + 2), update_ne _ (by omega : s ≠ s + 1), update_self]
    have h1' : ρ' (s + 1) = nk.d1 := by simp [ρ', update_ne _ (by omega : s + 1 ≠ s + 2), update_self]
    have h2' : ρ' (s + 2) = nk.d2 := by simp [ρ', update_self]
    have hPrem : eval P.le (fElemN A s (s + 1) (s + 2) (s + 3)) ρ' := by
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv)), h0, h1', h2']; exact nk.ok
    have hNeg := h1 hPrem
    have hNeM : s + 14 ≠ A.tMem.neg := by have hlt : A.tMem.neg < s := (by avLt hA); omega
    have hNeZ : s + 14 ≠ A.z0_1 := by have hlt : A.z0_1 < s := (by avLt hA); omega
    rw [eval_neg, eval_fRel2Sig P hNeM (by omega) hNeZ,
        hLt' A.tMem.neg (by avLt hA), h0, hLt' A.z0_1 (by avLt hA)] at hNeg
    exact hNeg
  -- 3. nums chain pins nLast = M.numeral nums.length
  have hN0Ok : SemElemN P A ρ (ρ n0t.1) (ρ n0t.2.1) (ρ n0t.2.2) := by
    have hConst := eval_andList_at hEval 0 (by simp)
    dsimp only [Assign, axConstants, List.getElem_cons_succ, List.getElem_cons_zero] at hConst
    have h0 := eval_andList_at hConst 0 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    dsimp only [n0t]
    exact (eval_fElemN P A (by avLt hA) (by avLt hA) (by avLt hA)
      (fun v hv => by have := hA v hv; omega) ρ).mp h0
  have hN0Eq : (⟨ρ n0t.1, ρ n0t.2.1, ρ n0t.2.2, hN0Ok⟩ : CodedNat P A ρ) = M.numeral 0 :=
    codedNat_ext_of_eval P A mrdp s hA ρ hEval hZ0.symm
  have hNumElems : ∀ t ∈ nums, SemElemN P A ρ (ρ t.1) (ρ t.2.1) (ρ t.2.2) := by
    intro t ht
    have h := hPin (fElemN A t.1 t.2.1 t.2.2 (s + 26)) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
    have hlt := hN t ht
    exact (eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega) ρ).mp h
  have hNumLinks : ∀ p ∈ (n0t :: nums).zip ((n0t :: nums).drop 1),
      SemRel2Pi P (ρ A.tSucc.pos) (ρ p.1.1) (ρ p.2.2.1) := by
    intro p hp
    have h := hPin (fRel2Pi A.tSucc.pos p.1.1 p.2.2.1 (s + 38)) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨p, hp, rfl⟩)
    have h1m := List.of_mem_zip hp
    have hlt1 : p.1.1 < s := by
      rcases List.mem_cons.mp h1m.1 with heq | hmem
      · rw [heq]; dsimp only [n0t]; avLt hA
      · exact (hN _ hmem).1
    have hlt2 : p.2.2.1 < s := by
      rcases List.mem_cons.mp (List.mem_of_mem_drop h1m.2) with heq | hmem
      · rw [heq]; dsimp only [n0t]; avLt hA
      · exact (hN _ hmem).2.1
    have hNeS : s + 38 ≠ A.tSucc.pos := by have hlt : A.tSucc.pos < s := (by avLt hA); omega
    exact (eval_fRel2Pi P hNeS (by omega) (by omega) ρ).mp h
  rcases walk_succ_chain P A ρ M hSuccPi hSuccFunc n0t nums 0 hN0Ok hN0Eq hNumElems hNumLinks with
    ⟨_, hNLastEq⟩
  have hNLast0 : ρ nLast.1 = (M.numeral nums.length).d0 := by
    have := congrArg CodedNat.d0 hNLastEq; simpa [nLast] using this
  have hNLast1 : ρ nLast.2.1 = (M.numeral nums.length).d1 := by
    have := congrArg CodedNat.d1 hNLastEq; simpa [nLast] using this
  -- 4. jump links
  have hJumpLinks : ∀ p ∈ (z0t :: jumps).zip ((z0t :: jumps).drop 1),
      SemRel2Pi P (ρ A.tJump.pos) (ρ p.1.1) (ρ p.2.2.1) := by
    intro p hp
    have h := hPin (fRel2Pi A.tJump.pos p.1.1 p.2.2.1 (s + 37)) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨p, hp, rfl⟩))
    have h1m := List.of_mem_zip hp
    have hlt1 : p.1.1 < s := by
      rcases List.mem_cons.mp h1m.1 with heq | hmem
      · rw [heq]; dsimp only [z0t]; avLt hA
      · exact (hJ _ hmem).1
    have hlt2 : p.2.2.1 < s := by
      rcases List.mem_cons.mp (List.mem_of_mem_drop h1m.2) with heq | hmem
      · rw [heq]; dsimp only [z0t]; avLt hA
      · exact (hJ _ hmem).2.1
    have hNeJ : s + 37 ≠ A.tJump.pos := by have hlt : A.tJump.pos < s := (by avLt hA); omega
    exact (eval_fRel2Pi P hNeJ (by omega) (by omega) ρ).mp h
  -- 5. finalTot and finalComp
  have hTot : SemRel2Pi P (ρ A.tTot.pos) (ρ jLast.1) (M.numeral nums.length).d1 := by
    have h := hPin (fRel2Pi A.tTot.pos jLast.1 nLast.2.1 (s + 39)) (by simp [jLast, nLast, z0t, n0t])
    have hNeT : s + 39 ≠ A.tTot.pos := by have hlt : A.tTot.pos < s := (by avLt hA); omega
    rw [eval_fRel2Pi P hNeT (by omega) (by omega)] at h
    rw [← hNLast1]; exact h
  have hComp : SemRel3Pi P (ρ A.tComp.pos) (ρ jLast.1) (M.numeral nums.length).d1 zd.d2 := by
    have h := hPin (fRelPi A.tComp.pos jLast.1 nLast.2.1 zd2 (s + 40)) (by simp [jLast, nLast, z0t, n0t])
    have hNeC : s + 40 ≠ A.tComp.pos := by have hlt : A.tComp.pos < s := (by avLt hA); omega
    rw [eval_fRelPi P hNeC (by omega) (by omega) (by omega)] at h
    rw [← hNLast1]; exact h
  exact ⟨M, zd, hStd, rfl, rfl, rfl, hZ0Empty, hNLast0, hNLast1, hJumpLinks, hTot, hComp⟩

/--
  **DIRECT TARSKI DECODING OF `PinArith` INTO A TYPED `CodedReal` JUMP CHAIN (`eval_pinArith_chain`):**
  For ANY standard arithmetic model `M` of `Assign A mrdp s` at `ρ` satisfying `PinArith A jumps nums zd0 zd1 zd2 s`,
  unpacks `z0 :: jumps` into a `CodedReal` chain `X : Fin (jumps.length + 1) → CodedReal P A ρ`
  and `zd : CodedReal P A ρ`, converting all `Pi`-tagged `tJump`, `tTot`, `tComp` links to `Sig`
  via `axAllComp` (`Assign` conjunct 1).
-/
theorem eval_pinArith_chain {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs)
    (jumps nums : List (Nat × Nat × Nat)) (zd0 zd1 zd2 s : Nat)
    (hA : ∀ v ∈ A.vars, v < s)
    (hJ : ∀ t ∈ jumps, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s)
    (hN : ∀ t ∈ nums, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s)
    (hzd0 : zd0 < s) (hzd1 : zd1 < s) (hzd2 : zd2 < s)
    (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (hPin  : eval P.le (PinArith A jumps nums zd0 zd1 zd2 s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hZ0 : M.zero.d0 = ρ A.n0_0)
    (hSuccPi : ∀ x : CodedNat P A ρ, SemRel2Pi P (ρ A.tSucc.pos) x.d0 (M.succ x).d1)
    (hSuccFunc : ∀ x y z : CodedNat P A ρ,
      SemRel2Pi P (ρ A.tSucc.pos) x.d0 y.d1 →
      SemRel2Pi P (ρ A.tSucc.pos) x.d0 z.d1 → y = z) :
    ∃ (X : Fin (jumps.length + 1) → CodedReal P A ρ) (zd : CodedReal P A ρ),
      zd.d0 = ρ zd0 ∧ zd.d1 = ρ zd1 ∧ zd.d2 = ρ zd2 ∧
      (∀ k : Nat, ¬ SemRel2Sig P (ρ A.tMem.neg) (M.numeral k).d0 (X ⟨0, Nat.zero_lt_succ _⟩).d1) ∧
      (∀ i : Fin jumps.length,
        SemRel2Sig P (ρ A.tJump.neg) (X ⟨i.val, by omega⟩).d0 (X ⟨i.val + 1, by omega⟩).d1) ∧
      SemRel2Sig P (ρ A.tTot.neg) (X ⟨jumps.length, Nat.lt_succ_self _⟩).d0 (M.numeral nums.length).d1 ∧
      SemRel3Sig P (ρ A.tComp.neg) (X ⟨jumps.length, Nat.lt_succ_self _⟩).d0 (M.numeral nums.length).d1 zd.d2 := by
  have hConst := eval_andList_at hEval 0 (by simp)
  have hComp  := eval_andList_at hEval 1 (by simp)
  dsimp only [Assign, axConstants, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hConst hComp
  have hCompJump := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 17 (by simp))
  have hCompTot  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 19 (by simp))
  have hCompComp := eval_axComp3_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA)
    (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 20 (by simp))
  rw [PinArith, eval_andList_iff] at hPin
  let z0t := (A.z0_0, A.z0_1, A.z0_2)
  let n0t := (A.n0_0, A.n0_1, A.n0_2)
  let fullJumps := z0t :: jumps
  let jLast := chainLast z0t jumps
  let nLast := chainLast n0t nums
  have hFullLen : fullJumps.length = jumps.length + 1 := rfl
  have hChainLastGet : ∀ (hd : Nat × Nat × Nat) (tl : List (Nat × Nat × Nat)),
      chainLast hd tl = (hd :: tl)[tl.length]'(by simp) := by
    intro hd tl
    induction tl generalizing hd with
    | nil => rfl
    | cons x xs ih =>
      simp only [chainLast, List.length_cons, List.getElem_cons_succ]
      exact ih x
  have hJLastEq : jLast = fullJumps[jumps.length]'(by simp [fullJumps]) := hChainLastGet z0t jumps
  have hZ0Ok : SemElemM P A ρ (ρ A.z0_0) (ρ A.z0_1) (ρ A.z0_2) := by
    have h3 := eval_andList_at hConst 3 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
    exact (eval_fElemM P A (by avLt hA) (by avLt hA) (by avLt hA)
      (fun v hv => by have := hA v hv; omega) ρ).mp h3
  have hJumpElem : ∀ (i : Fin (jumps.length + 1)),
      let t := fullJumps[i.val]'(hFullLen.symm ▸ i.isLt)
      SemElemM P A ρ (ρ t.1) (ρ t.2.1) (ρ t.2.2) := by
    intro ⟨idx, hidx⟩
    cases idx with
    | zero => exact hZ0Ok
    | succ k =>
      dsimp only [fullJumps, List.getElem_cons_succ]
      have hk : k < jumps.length := by omega
      have hMem : jumps[k]'hk ∈ jumps := List.getElem_mem hk
      have hEv := hPin (fElemM A (jumps[k]'hk).1 (jumps[k]'hk).2.1 (jumps[k]'hk).2.2 (s + 15)) (by
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hMem, rfl⟩))))
      have hlt := hJ _ hMem
      exact (eval_fElemM P A (by omega) (by omega) (by omega)
        (fun v hv => by have := hA v hv; omega) ρ).mp hEv
  let X : Fin (jumps.length + 1) → CodedReal P A ρ := fun i =>
    let t := fullJumps[i.val]'(hFullLen.symm ▸ i.isLt)
    ⟨ρ t.1, ρ t.2.1, ρ t.2.2, hJumpElem i⟩
  have hZdOk : SemElemM P A ρ (ρ zd0) (ρ zd1) (ρ zd2) := by
    have h := hPin (fElemM A zd0 zd1 zd2 (s + 41)) (by simp)
    exact (eval_fElemM P A (by omega) (by omega) (by omega)
      (fun v hv => by have := hA v hv; omega) ρ).mp h
  let zd : CodedReal P A ρ := ⟨ρ zd0, ρ zd1, ρ zd2, hZdOk⟩
  have hZ0Empty : ∀ k : Nat, ¬ SemRel2Sig P (ρ A.tMem.neg) (M.numeral k).d0 (X ⟨0, Nat.zero_lt_succ _⟩).d1 := by
    intro k
    have hC := hPin (allList [s, s + 1, s + 2]
      (imp (fElemN A s (s + 1) (s + 2) (s + 3)) (neg (fRel2Sig A.tMem.neg s A.z0_1 (s + 14))))) (by simp)
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at hC
    let nk := M.numeral k
    have h1 := hC nk.d0 nk.d1 nk.d2
    let ρ' := update (update (update ρ s nk.d0) (s + 1) nk.d1) (s + 2) nk.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at h1
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hlt => by
      simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1), update_ne _ (by omega : v ≠ s)]
    have h0 : ρ' s = nk.d0 := by simp [ρ', update]
    have h1' : ρ' (s + 1) = nk.d1 := by simp [ρ', update]
    have h2' : ρ' (s + 2) = nk.d2 := by simp [ρ', update]
    have hPrem : eval P.le (fElemN A s (s + 1) (s + 2) (s + 3)) ρ' := by
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv)), h0, h1', h2']; exact nk.ok
    have hNeg := h1 hPrem
    have hNeM : s + 14 ≠ A.tMem.neg := by have hlt : A.tMem.neg < s := (by avLt hA); omega
    have hNeZ : s + 14 ≠ A.z0_1 := by have hlt : A.z0_1 < s := (by avLt hA); omega
    rw [eval_neg, eval_fRel2Sig P hNeM (by omega) hNeZ,
        hLt' A.tMem.neg (by avLt hA), h0, hLt' A.z0_1 (by avLt hA)] at hNeg
    exact hNeg
  -- nums chain pins nLast = M.numeral nums.length
  have hN0Ok : SemElemN P A ρ (ρ n0t.1) (ρ n0t.2.1) (ρ n0t.2.2) := by
    have h0 := eval_andList_at hConst 0 (by simp)
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    dsimp only [n0t]
    exact (eval_fElemN P A (by avLt hA) (by avLt hA) (by avLt hA)
      (fun v hv => by have := hA v hv; omega) ρ).mp h0
  have hN0Eq : (⟨ρ n0t.1, ρ n0t.2.1, ρ n0t.2.2, hN0Ok⟩ : CodedNat P A ρ) = M.numeral 0 :=
    codedNat_ext_of_eval P A mrdp s hA ρ hEval hZ0.symm
  have hNumElems : ∀ t ∈ nums, SemElemN P A ρ (ρ t.1) (ρ t.2.1) (ρ t.2.2) := by
    intro t ht
    have h := hPin (fElemN A t.1 t.2.1 t.2.2 (s + 26)) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
    have hlt := hN t ht
    exact (eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega) ρ).mp h
  have hNumLinks : ∀ p ∈ (n0t :: nums).zip ((n0t :: nums).drop 1),
      SemRel2Pi P (ρ A.tSucc.pos) (ρ p.1.1) (ρ p.2.2.1) := by
    intro p hp
    have h := hPin (fRel2Pi A.tSucc.pos p.1.1 p.2.2.1 (s + 38)) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨p, hp, rfl⟩)
    have h1m := List.of_mem_zip hp
    have hlt1 : p.1.1 < s := by
      rcases List.mem_cons.mp h1m.1 with heq | hmem
      · rw [heq]; dsimp only [n0t]; avLt hA
      · exact (hN _ hmem).1
    have hlt2 : p.2.2.1 < s := by
      rcases List.mem_cons.mp (List.mem_of_mem_drop h1m.2) with heq | hmem
      · rw [heq]; dsimp only [n0t]; avLt hA
      · exact (hN _ hmem).2.1
    have hNeS : s + 38 ≠ A.tSucc.pos := by have hlt : A.tSucc.pos < s := (by avLt hA); omega
    exact (eval_fRel2Pi P hNeS (by omega) (by omega) ρ).mp h
  rcases walk_succ_chain P A ρ M hSuccPi hSuccFunc n0t nums 0 hN0Ok hN0Eq hNumElems hNumLinks with
    ⟨_, hNLastEq⟩
  have hNLast1 : ρ nLast.2.1 = (M.numeral nums.length).d1 := by
    have := congrArg CodedNat.d1 hNLastEq; simpa [nLast] using this
  have hJumpSig : ∀ i : Fin jumps.length,
      SemRel2Sig P (ρ A.tJump.neg) (X ⟨i.val, by omega⟩).d0 (X ⟨i.val + 1, by omega⟩).d1 := by
    intro i
    have hZipLen : (fullJumps.zip (fullJumps.drop 1)).length = jumps.length := by
      simp [List.length_zip, hFullLen]
    have hiZip : i.val < (fullJumps.zip (fullJumps.drop 1)).length := by omega
    have hPairMem : (fullJumps[i.val]'(by omega), fullJumps[i.val + 1]'(by omega)) ∈
        fullJumps.zip (fullJumps.drop 1) := by
      have hget : (fullJumps.zip (fullJumps.drop 1))[i.val]'hiZip =
          (fullJumps[i.val]'(by omega), fullJumps[i.val + 1]'(by omega)) := by
        simp [List.getElem_zip]
      rw [← hget]; exact List.getElem_mem hiZip
    have hEv := hPin (fRel2Pi A.tJump.pos (fullJumps[i.val]'(by omega)).1 (fullJumps[i.val + 1]'(by omega)).2.1 (s + 37)) (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨_, hPairMem, rfl⟩))
    have hlt1 : (fullJumps[i.val]'(by omega)).1 < s := by
      have hm := List.getElem_mem (by omega : i.val < fullJumps.length)
      rcases List.mem_cons.mp hm with heq | hmem
      · rw [heq]; dsimp only [z0t]; avLt hA
      · exact (hJ _ hmem).1
    have hlt2 : (fullJumps[i.val + 1]'(by omega)).2.1 < s := by
      have hm := List.getElem_mem (by omega : i.val + 1 < fullJumps.length)
      rcases List.mem_cons.mp hm with heq | hmem
      · rw [heq]; dsimp only [z0t]; avLt hA
      · exact (hJ _ hmem).2.1
    have hNeJ : s + 37 ≠ A.tJump.pos := by have hlt : A.tJump.pos < s := (by avLt hA); omega
    have hPi : SemRel2Pi P (ρ A.tJump.pos) (X ⟨i.val, by omega⟩).d0 (X ⟨i.val + 1, by omega⟩).d1 := by
      have h := (eval_fRel2Pi P hNeJ (by omega) (by omega) ρ).mp hEv
      exact h
    exact (hCompJump _ _ (X ⟨i.val, by omega⟩).ok.1 (X ⟨i.val + 1, by omega⟩).ok.2.1).mp hPi
  have hjLastLt : jLast.1 < s := by
    have hmem := chainLast_mem z0t jumps
    rcases List.mem_cons.mp hmem with h | h
    · dsimp only [jLast]; rw [h]; dsimp only [z0t]; avLt hA
    · exact (hJ _ h).1
  have hnLastLt : nLast.2.1 < s := by
    have hmem := chainLast_mem n0t nums
    rcases List.mem_cons.mp hmem with h | h
    · dsimp only [nLast]; rw [h]; dsimp only [n0t]; avLt hA
    · exact (hN _ h).2.1
  have hTotSig : SemRel2Sig P (ρ A.tTot.neg) (X ⟨jumps.length, Nat.lt_succ_self _⟩).d0 (M.numeral nums.length).d1 := by
    have hEv := hPin (fRel2Pi A.tTot.pos jLast.1 nLast.2.1 (s + 39)) (by simp [jLast, nLast, z0t, n0t])
    have hNeT : s + 39 ≠ A.tTot.pos := by have hlt : A.tTot.pos < s := (by avLt hA); omega
    have hPi : SemRel2Pi P (ρ A.tTot.pos) (X ⟨jumps.length, Nat.lt_succ_self _⟩).d0 (M.numeral nums.length).d1 := by
      have h := (eval_fRel2Pi P hNeT (by omega) (by omega) ρ).mp hEv
      rw [hNLast1] at h
      simpa [X, hJLastEq] using h
    exact (hCompTot _ _ (X ⟨jumps.length, Nat.lt_succ_self _⟩).ok.1 (M.numeral nums.length).ok.2.1).mp hPi
  have hCompSig : SemRel3Sig P (ρ A.tComp.neg) (X ⟨jumps.length, Nat.lt_succ_self _⟩).d0 (M.numeral nums.length).d1 zd.d2 := by
    have hEv := hPin (fRelPi A.tComp.pos jLast.1 nLast.2.1 zd2 (s + 40)) (by simp [jLast, nLast, z0t, n0t])
    have hNeC : s + 40 ≠ A.tComp.pos := by have hlt : A.tComp.pos < s := (by avLt hA); omega
    have hPi : SemRel3Pi P (ρ A.tComp.pos) (X ⟨jumps.length, Nat.lt_succ_self _⟩).d0 (M.numeral nums.length).d1 zd.d2 := by
      have h := (eval_fRelPi P hNeC (by omega) (by omega) (by omega) ρ).mp hEv
      rw [hNLast1] at h
      simpa [X, hJLastEq, zd] using h
    exact (hCompComp _ _ _ (X ⟨jumps.length, Nat.lt_succ_self _⟩).ok.1 (M.numeral nums.length).ok.2.1 zd.ok.2.2.1).mp hPi
  exact ⟨X, zd, rfl, rfl, rfl, hZ0Empty, hJumpSig, hTotSig, hCompSig⟩

/-! ### 8. Load-Bearing End-to-End Tarski Adequacy (`PhiSigma6_d`/`PhiPi6_d` & `JumpSigma6_c`/`JumpPi6_c`) -/

private theorem assignParams_mkAt_bounds (base : Nat) :
    ∀ v ∈ (AssignParams.mkAt base).vars, base ≤ v ∧ v < base + 79 := by
  intro v hv
  simp only [AssignParams.mkAt, AssignParams.vars, AssignParams.allTags, TagPair.vars,
             BridgeParams.mkAt, BridgeParams.vars, List.mem_append, List.flatMap_cons,
             List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

private theorem bridgeParams_mkAt_bounds (base : Nat) :
    ∀ v ∈ (BridgeParams.mkAt base).vars, base ≤ v ∧ v < base + 7 := by
  intro v hv
  simp only [BridgeParams.mkAt, BridgeParams.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

private theorem mkTriples_bounds (base k : Nat) :
    ∀ t ∈ mkTriples base k,
      (base ≤ t.1 ∧ t.1 < base + 3 * k) ∧
      (base ≤ t.2.1 ∧ t.2.1 < base + 3 * k) ∧
      (base ≤ t.2.2 ∧ t.2.2 < base + 3 * k) := by
  induction k generalizing base with
  | zero => intro _ ht; simp [mkTriples] at ht
  | succ k ih =>
    intro t ht
    simp only [mkTriples, List.mem_cons] at ht
    rcases ht with rfl | htl
    · dsimp only; omega
    · have h := ih (base + 3) t htl; omega

private theorem zero_not_mem_outerVars (n e : Nat) :
    0 ∉ outerVars (AssignParams.mkAt 1) (mkTriples 83 n) (mkTriples (83 + 3 * n) e) 80 81 82 := by
  have hTriples : ∀ base k v, v ∈ triplesVars (mkTriples base k) → base ≤ v := by
    intro base k
    induction k generalizing base with
    | zero => intro v hv; simp [mkTriples, triplesVars] at hv
    | succ k ih =>
      intro v hv
      simp only [mkTriples, triplesVars, List.flatMap_cons, List.mem_append, List.mem_cons,
                 List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl | rfl) | htl <;> try omega
      have := ih (base + 3) v htl; omega
  intro hmem
  simp only [outerVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((h1 | (h2 | h3 | h4)) | h5) | h6
  · have := (assignParams_mkAt_bounds 1 0 h1).1; omega
  · omega
  · omega
  · omega
  · have := hTriples 83 n 0 h5; omega
  · have := hTriples (83 + 3 * n) e 0 h6; omega

/--
  **Unpacked Standard Extension Witness (Derived in Lean via `eval_extends_preserves_reals_standard`):**
  Whenever `ExtClause A1 A2 bpIota mrdp z2 s` holds at `σ` (with `A1.vars` disjoint from
  `z2 :: (A2.vars ++ bpIota.vars)` and all `< s`), for EVERY `z : D` there is an extension
  assignment `σ2` matching `σ` on `A1.vars`, placing `z ∈ I(A2)`, with standard `M1, M2` and
  exact bit-set & ideal-value preservation (`f₂(ι(X)) = f₁(X)`).
-/
def StandardExtWitness {D : Type} (P : DegreePosetZero D)
    (A1 A2 : AssignParams) (bpIota : BridgeParams) (σ : Nat → D) (z : D) : Prop :=
  ∃ σ2 : Nat → D,
    (∀ v ∈ A1.vars, σ2 v = σ v) ∧
    InIdeal P (σ2 A2.aI) (σ2 A2.bI) z ∧
    ∃ (M1 : CodedArith P.toDegreePoset (CodedNat P A1 σ2))
      (M2 : CodedArith P.toDegreePoset (CodedNat P A2 σ2)),
      (∀ n : CodedNat P A1 σ2, ∃ k : Nat, n = M1.numeral k) ∧
      (∀ n : CodedNat P A2 σ2, ∃ k : Nat, n = M2.numeral k) ∧
      (∀ k : Nat, SemBridge P σ2 bpIota (M1.numeral k).d0 (M2.numeral k).d0) ∧
      (∀ X : CodedReal P A1 σ2, ∃ Y : CodedReal P A2 σ2,
        SemBridge P σ2 bpIota X.d0 Y.d0 ∧
        (∀ k : Nat, SemRel2Sig P (σ2 A1.tMem.neg) (M1.numeral k).d0 X.d1 ↔
                    SemRel2Sig P (σ2 A2.tMem.neg) (M2.numeral k).d0 Y.d1) ∧
        (∀ d1 d2, InIdeal P (σ2 A1.aI) (σ2 A1.bI) d1 → InIdeal P (σ2 A2.aI) (σ2 A2.bI) d2 →
          SemBridge P σ2 A1.bpF X.d0 d1 → SemBridge P σ2 A2.bpF Y.d0 d2 → d1 = d2))

theorem eval_extClause_standard {D : Type} (P : DegreePosetZero D)
    (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs) (z2 s : Nat)
    (hA1 : ∀ v ∈ A1.vars, v < s) (hA2 : ∀ v ∈ A2.vars, v < s) (hbp : ∀ v ∈ bpIota.vars, v < s)
    (hz2NotA1 : z2 ∉ A1.vars)
    (hDisjA2 : ∀ v ∈ A1.vars, v ∉ A2.vars)
    (hDisjBp : ∀ v ∈ A1.vars, v ∉ bpIota.vars)
    (hz2NotA2 : z2 ∉ A2.vars) (hz2NotBp : z2 ∉ bpIota.vars)
    (σ : Nat → D)
    (hAs1 : eval P.le (Assign A1 mrdp s) σ)
    (hExt : eval P.le (ExtClause A1 A2 bpIota mrdp z2 s) σ) :
    ∀ z : D, StandardExtWitness P A1 A2 bpIota σ z := by
  intro z
  simp only [ExtClause, eval] at hExt
  have h1 := hExt z
  rw [eval_exList_iff] at h1
  rcases h1 with ⟨σ2, hAgreeOut, hConj⟩
  rw [eval_andList_iff] at hConj
  have hAs2 : eval P.le (Assign A2 mrdp s) σ2 := hConj _ (by simp)
  have hExt12 : eval P.le (Extends A1 A2 bpIota s) σ2 := hConj _ (by simp)
  have hInZ : InIdeal P (σ2 A2.aI) (σ2 A2.bI) z := by
    have h := hConj (fInIdeal z2 A2.aI A2.bI) (by simp)
    rw [eval_fInIdeal P] at h
    have hz2Eq : σ2 z2 = z := by
      have hnot : z2 ∉ A2.vars ++ bpIota.vars := by
        simp [List.mem_append, hz2NotA2, hz2NotBp]
      rw [hAgreeOut z2 hnot, update_self]
    rw [hz2Eq] at h
    exact h
  have hAgreeA1 : ∀ v ∈ A1.vars, σ2 v = σ v := by
    intro v hv
    have hnot : v ∉ A2.vars ++ bpIota.vars := by
      simp [List.mem_append, hDisjA2 v hv, hDisjBp v hv]
    have hne : v ≠ z2 := fun heq => hz2NotA1 (heq ▸ hv)
    rw [hAgreeOut v hnot, update_ne _ hne]
  have hAs1_σ2 : eval P.le (Assign A1 mrdp s) σ2 :=
    (eval_congr P.le (Assign A1 mrdp s) σ σ2 (fun v hv =>
      (hAgreeA1 v (freeIn_assign A1 mrdp s v hv)).symm)).mp hAs1
  rcases eval_extends_preserves_reals_standard P A1 A2 bpIota mrdp s hA1 hA2 hbp σ2 hAs1_σ2 hAs2 hExt12 with
    ⟨M1, M2, hStd1, hStd2, hNum, hReal⟩
  exact ⟨σ2, hAgreeA1, hInZ, M1, M2, hStd1, hStd2, hNum, hReal⟩

/-- The actual subset of `ℕ` (`Nat → Prop`) coded by `X : CodedReal P A ρ` over `M.numeral`. -/
def bitsOf {D : Type} (P : DegreePosetZero D) (A : AssignParams) (ρ : Nat → D)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ)) (X : CodedReal P A ρ) : Nat → Prop :=
  fun k => SemRel2Sig P (ρ A.tMem.neg) (M.numeral k).d0 X.d1

/--
  **DIRECT TARSKI TOTALLY-CODED JUMP (`eval_assign_jump_tot` — Zero Custom Axioms):**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` (conjunct 7 = `axACA0`, conjunct 6),
  every coded real `X : CodedReal P A ρ` has a coded jump `Y : CodedReal P A ρ` satisfying
  `SemRel2Sig P (ρ A.tJump.neg) X.d0 Y.d1`.
-/
theorem eval_assign_jump_tot {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (X : CodedReal P A ρ) :
    ∃ Y : CodedReal P A ρ, SemRel2Sig P (ρ A.tJump.neg) X.d0 Y.d1 := by
  have hACA := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, List.getElem_cons_succ, List.getElem_cons_zero] at hACA
  have h6 := eval_andList_at hACA 6 (by simp)
  dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h6
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h6
  let ρ' := update (update (update ρ s X.d0) (s + 1) X.d1) (s + 2) X.d2
  have hInst := h6 X.d0 X.d1 X.d2
  change eval P.le _ ρ' → eval P.le _ ρ' at hInst
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
    simp only [ρ', update_ne _ (by omega : v ≠ s + 2), update_ne _ (by omega : v ≠ s + 1),
               update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = X.d0 := by simp [ρ', update]
  have hx1 : ρ' (s + 1) = X.d1 := by simp [ρ', update]
  have hx2 : ρ' (s + 2) = X.d2 := by simp [ρ', update]
  have hEx := hInst (by
    rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok)
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨y0, y1, y2, hW⟩
  let ρ'' := update (update (update ρ' (s + 3) y0) (s + 4) y1) (s + 5) y2
  change eval P.le _ ρ'' at hW
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s + 5), update_ne _ (by omega : v ≠ s + 4),
               update_ne _ (by omega : v ≠ s + 3)]
    exact hLt' v hv
  have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
  have hy0'' : ρ'' (s + 3) = y0 := by simp [ρ'', update]
  have hy1'' : ρ'' (s + 4) = y1 := by simp [ρ'', update]
  have hy2'' : ρ'' (s + 5) = y2 := by simp [ρ'', update]
  rw [eval_and] at hW
  have hyOk : SemElemM P A ρ y0 y1 y2 := by
    have h := hW.1
    rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt'' v (hA v hv)), hy0'', hy1'', hy2''] at h; exact h
  have hJOk : SemRel2Sig P (ρ A.tJump.neg) X.d0 y1 := by
    have h := hW.2
    have hne : s + 424 ≠ A.tJump.neg := by have : A.tJump.neg < s := (by avLt hA); omega
    rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tJump.neg (by avLt hA), hx0'', hy1''] at h; exact h
  exact ⟨⟨y0, y1, y2, hyOk⟩, hJOk⟩

/-- `Extends` clause 0 (`I₁ ⊆ I₂`), decoded directly from the literal AST. -/
theorem extends_I_sub {D : Type} (P : DegreePosetZero D) (A1 A2 : AssignParams)
    (bpIota : BridgeParams) (s : Nat)
    (hA1 : ∀ v ∈ A1.vars, v < s) (hA2 : ∀ v ∈ A2.vars, v < s) (ρ : Nat → D)
    (hExt : eval P.le (Extends A1 A2 bpIota s) ρ) :
    ∀ d, InIdeal P (ρ A1.aI) (ρ A1.bI) d → InIdeal P (ρ A2.aI) (ρ A2.bI) d := by
  intro d hd
  have hC := eval_andList_at hExt 0 (by simp)
  dsimp only [Extends, List.getElem_cons_zero] at hC
  simp only [eval] at hC
  have h := hC d
  rw [eval_fInIdeal P, eval_fInIdeal P] at h
  have h1 : A1.aI < s := by avLt hA1
  have h2 : A1.bI < s := by avLt hA1
  have h3 : A2.aI < s := by avLt hA2
  have h4 : A2.bI < s := by avLt hA2
  simp only [update_self, update_ne _ (by omega : A1.aI ≠ s), update_ne _ (by omega : A1.bI ≠ s),
             update_ne _ (by omega : A2.aI ≠ s), update_ne _ (by omega : A2.bI ≠ s)] at h
  exact h hd

/-- Build an abstract `Assignment T` from coded reals `Mσ`, an order-isomorphism `fσ : Mσ ≃ Iσ`,
    and a realization map `realize : Mσ → D` whose pullback of `P.le` matches `Red`. -/
theorem assignment_of_codes {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (hLe : T.le = P.le)
    {Mσ : Type} (Iσ : D → Prop) (Red : Mσ → Mσ → Prop)
    (fσ : Mσ → { d : D // Iσ d })
    (hfSurj : ∀ d, ∃ x, fσ x = d)
    (hfOrd : ∀ x y, Red x y ↔ P.le (fσ x).1 (fσ y).1)
    (realize : Mσ → D)
    (hRed : ∀ x y, Red x y ↔ P.le (realize x) (realize y))
    (hJump : T.IsJumpIdeal (fun d => ∃ x, realize x = d))
    (hIdeal : T.IsCountableIdeal Iσ) :
    ∃ A : Assignment T, (∀ d, A.DM d ↔ ∃ x, realize x = d) ∧ (∀ d, A.I d ↔ Iσ d) ∧
      (∀ x, A.f (realize x) = (fσ x).1) := by
  classical
  let f : D → D := fun d => if h : ∃ x, realize x = d then (fσ (Classical.choose h)).1 else d
  have hWD : ∀ x, f (realize x) = (fσ x).1 := by
    intro x
    have h : ∃ y, realize y = realize x := ⟨x, rfl⟩
    have hdef : f (realize x) = (fσ (Classical.choose h)).1 := by simp [f, h]
    rw [hdef]
    have hy := Classical.choose_spec h
    apply P.le_antisymm
    · exact (hfOrd _ _).mp ((hRed _ _).mpr (by rw [hy]; exact P.le_refl _))
    · exact (hfOrd _ _).mp ((hRed _ _).mpr (by rw [hy]; exact P.le_refl _))
  refine ⟨{ DM := fun d => ∃ x, realize x = d, I := Iσ, f := f, hDM := hJump, hI := hIdeal,
            hf_maps := ?_, hf_surj := ?_, hf_iso := ?_ }, fun _ => Iff.rfl, fun _ => Iff.rfl, hWD⟩
  · rintro d ⟨x, rfl⟩
    rw [hWD x]; exact (fσ x).2
  · intro y hy
    rcases hfSurj ⟨y, hy⟩ with ⟨x, hx⟩
    exact ⟨realize x, ⟨x, rfl⟩, by rw [hWD x, hx]⟩
  · rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [hLe, hWD x, hWD y, ← hRed, hfOrd]

/-- Standard numerals of the same `A` under two assignments agreeing on `A.vars` have identical
    copy-0 atoms. -/
theorem numeral_d0_congr {D : Type} (P : DegreePosetZero D) (A : AssignParams)
    (ρ ρ' : Nat → D) (hAg : ∀ v ∈ A.vars, ρ v = ρ' v)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (M' : CodedArith P.toDegreePoset (CodedNat P A ρ'))
    (hZ : M.zero.d0 = ρ A.n0_0) (hZ' : M'.zero.d0 = ρ' A.n0_0)
    (hSPi : ∀ x, SemRel2Pi P (ρ A.tSucc.pos) x.d0 (M.succ x).d1)
    (hSPi' : ∀ x, SemRel2Pi P (ρ' A.tSucc.pos) x.d0 (M'.succ x).d1)
    (hFunc : ∀ x y z : CodedNat P A ρ, SemRel2Pi P (ρ A.tSucc.pos) x.d0 y.d1 →
      SemRel2Pi P (ρ A.tSucc.pos) x.d0 z.d1 → y = z) :
    ∀ k, (M.numeral k).d0 = (M'.numeral k).d0 := by
  have hn0 : A.n0_0 ∈ A.vars := by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp)))
  have hsp : A.tSucc.pos ∈ A.vars := by
    simp only [AssignParams.vars, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inr ⟨A.tSucc, by simp [AssignParams.allTags], by simp [TagPair.vars]⟩))
  intro k
  induction k with
  | zero =>
    show M.zero.d0 = M'.zero.d0
    rw [hZ, hZ', hAg _ hn0]
  | succ k ih =>
    show (M.succ (M.numeral k)).d0 = (M'.succ (M'.numeral k)).d0
    let y' := M'.succ (M'.numeral k)
    let y'' : CodedNat P A ρ := ⟨y'.d0, y'.d1, y'.d2, (semElemN_congr P hAg _ _ _).mpr y'.ok⟩
    have hPi : SemRel2Pi P (ρ A.tSucc.pos) (M.numeral k).d0 y''.d1 := by
      have h := hSPi' (M'.numeral k)
      show SemRel2Pi P (ρ A.tSucc.pos) (M.numeral k).d0 y'.d1
      rw [ih, hAg _ hsp]; exact h
    have hEq := hFunc (M.numeral k) (M.succ (M.numeral k)) y'' (hSPi _) hPi
    rw [hEq]

/--
  **Per-Model Semantic Realization Interface (`AssignRealization` — Non-Circular, Non-Vacuous):**
  States ONLY per-`Assign` computability properties of a single model at a time (never mentions
  `PinArith`, `Extends`, `ExtClause`, `TargetMatch`, `TargetJumpIter`, `bpIota`, or `Assignment`):
    - `hLe`   : `T.le = P.le`
    - `ideal` : every exact-pair ideal `InIdeal P a b` is a countable ideal in `T`
    - `red`   : in any model of `Assign A mrdp s` with standard `M`, `tRed` agrees with `P.le` on `degOf ∘ bitsOf`
    - `jump`  : the degrees `{degOf (bitsOf X)}` of coded reals form a jump ideal in `T`
  `ACA0Decode.assignRealization_of_aca0` derives `AssignRealization` directly from `MrdpCorrect`
  and `eval_axACA0_complete`.
-/
structure AssignRealization {D : Type} (P : DegreePosetZero D) (T : PublishedComputabilityTheorems D)
    (mrdp : MrdpSpecs) (degOf : (Nat → Prop) → D) : Prop where
  hLe   : T.le = P.le
  ideal : ∀ a b : D, T.IsCountableIdeal (InIdeal P a b)
  red   : ∀ (A : AssignParams) (s : Nat) (ρ : Nat → D),
    (∀ v ∈ A.vars, v < s) →
    eval P.le (Assign A mrdp s) ρ →
    ∀ M : CodedArith P.toDegreePoset (CodedNat P A ρ),
      M.zero.d0 = ρ A.n0_0 →
      (∀ x, SemRel2Sig P (ρ A.tSucc.neg) x.d0 (M.succ x).d1) →
      (∀ k : CodedNat P A ρ, ∃ m : Nat, k = M.numeral m) →
      ∀ X Y : CodedReal P A ρ,
        SemRel2Sig P (ρ A.tRed.neg) X.d0 Y.d1 ↔
          P.le (degOf (bitsOf P A ρ M X)) (degOf (bitsOf P A ρ M Y))
  jump  : ∀ (A : AssignParams) (s : Nat) (ρ : Nat → D),
    (∀ v ∈ A.vars, v < s) →
    eval P.le (Assign A mrdp s) ρ →
    ∀ M : CodedArith P.toDegreePoset (CodedNat P A ρ),
      M.zero.d0 = ρ A.n0_0 →
      (∀ x, SemRel2Sig P (ρ A.tSucc.neg) x.d0 (M.succ x).d1) →
      (∀ k : CodedNat P A ρ, ∃ m : Nat, k = M.numeral m) →
      T.IsJumpIdeal (fun d => ∃ X : CodedReal P A ρ, degOf (bitsOf P A ρ M X) = d)

/--
  **DERIVATION OF `Assignment T` + 1-ROUND EXTENSION FROM `AssignRealization` + `ExtClause`:**
  Directly decodes `ExtClause` via `eval_assign_standard_nat`, `eval_assign_order_iso`,
  `eval_extends_preserves_reals`, and `extends_I_sub` to build `A1M : Assignment T` satisfying
  `∀ z, ∃ A2M, A2M.Extends A1M ∧ A2M.I z` and `A1M.f (degOf (bitsOf X)) = (f1 X).1` — completely
  eliminating the vacuous `decode` field from both `TarskiDelta6Bridge` and `TarskiJumpBridge`!
-/
theorem realize_extClause_assignment {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs) (degOf : (Nat → Prop) → D)
    (R : AssignRealization P T mrdp degOf)
    (A1 A2 : AssignParams) (bpIota : BridgeParams) (z2 s : Nat)
    (hA1 : ∀ v ∈ A1.vars, v < s) (hA2 : ∀ v ∈ A2.vars, v < s) (hbp : ∀ v ∈ bpIota.vars, v < s)
    (hz2NotA1 : z2 ∉ A1.vars)
    (hDisjA2 : ∀ v ∈ A1.vars, v ∉ A2.vars)
    (hDisjBp : ∀ v ∈ A1.vars, v ∉ bpIota.vars)
    (hz2NotA2 : z2 ∉ A2.vars) (hz2NotBp : z2 ∉ bpIota.vars)
    (σ : Nat → D)
    (hAs : eval P.le (Assign A1 mrdp s) σ)
    (hExtC : eval P.le (ExtClause A1 A2 bpIota mrdp z2 s) σ)
    (M1 : CodedArith P.toDegreePoset (CodedNat P A1 σ))
    (hZ1 : M1.zero.d0 = σ A1.n0_0)
    (hS1 : ∀ x : CodedNat P A1 σ, SemRel2Sig P (σ A1.tSucc.neg) x.d0 (M1.succ x).d1)
    (hS1Pi : ∀ x : CodedNat P A1 σ, SemRel2Pi P (σ A1.tSucc.pos) x.d0 (M1.succ x).d1)
    (hF1 : ∀ x y z : CodedNat P A1 σ,
      SemRel2Pi P (σ A1.tSucc.pos) x.d0 y.d1 →
      SemRel2Pi P (σ A1.tSucc.pos) x.d0 z.d1 → y = z)
    (hStd1 : ∀ k : CodedNat P A1 σ, ∃ m : Nat, k = M1.numeral m)
    (f1 : CodedReal P A1 σ → { d : D // InIdeal P (σ A1.aI) (σ A1.bI) d })
    (hf1R : ∀ x, SemBridge P σ A1.bpF x.d0 (f1 x).1)
    (hf1S : ∀ d, ∃ x, f1 x = d)
    (hf1O : ∀ x y, SemRel2Sig P (σ A1.tRed.neg) x.d0 y.d1 ↔ P.le (f1 x).1 (f1 y).1) :
    ∃ A1M : Assignment T,
      (∀ d, A1M.DM d ↔ ∃ X : CodedReal P A1 σ, degOf (bitsOf P A1 σ M1 X) = d) ∧
      (∀ d, A1M.I d ↔ InIdeal P (σ A1.aI) (σ A1.bI) d) ∧
      (∀ X : CodedReal P A1 σ, A1M.f (degOf (bitsOf P A1 σ M1 X)) = (f1 X).1) ∧
      (∀ z : D, ∃ A2M : Assignment T, A2M.Extends A1M ∧ A2M.I z) := by
  have hbpFmem : ∀ v ∈ A1.bpF.vars, v ∈ A1.vars := fun v hv => by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv
  have haI : A1.aI ∈ A1.vars := by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp)))
  have hbI : A1.bI ∈ A1.vars := by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp)))
  have htm : A1.tMem.neg ∈ A1.vars := by
    simp only [AssignParams.vars, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inr ⟨A1.tMem, by simp [AssignParams.allTags], by simp [TagPair.vars]⟩))
  have hR1 := R.red A1 s σ hA1 hAs M1 hZ1 hS1 hStd1
  rcases assignment_of_codes P T R.hLe (InIdeal P (σ A1.aI) (σ A1.bI))
      (fun X Y : CodedReal P A1 σ => SemRel2Sig P (σ A1.tRed.neg) X.d0 Y.d1) f1 hf1S hf1O
      (fun X => degOf (bitsOf P A1 σ M1 X)) hR1 (R.jump A1 s σ hA1 hAs M1 hZ1 hS1 hStd1)
      (R.ideal _ _) with
    ⟨A1M, hDM1, hIA1, hW1⟩
  refine ⟨A1M, hDM1, hIA1, hW1, ?_⟩
  intro z
  have hE := hExtC
  simp only [ExtClause, eval] at hE
  have hE' := hE z
  rw [eval_exList_iff] at hE'
  rcases hE' with ⟨ρ', hOut, hConj⟩
  rw [eval_andList_iff] at hConj
  have hAs2 : eval P.le (Assign A2 mrdp s) ρ' := hConj _ (by simp)
  have hExt : eval P.le (Extends A1 A2 bpIota s) ρ' := hConj _ (by simp)
  have hzI  : eval P.le (fInIdeal z2 A2.aI A2.bI) ρ' := hConj _ (by simp)
  have hAg : ∀ v ∈ A1.vars, σ v = ρ' v := by
    intro v hv
    have hnot : v ∉ A2.vars ++ bpIota.vars := by
      simp [List.mem_append, hDisjA2 v hv, hDisjBp v hv]
    have hne : v ≠ z2 := fun heq => hz2NotA1 (heq ▸ hv)
    exact ((hOut v hnot).trans (update_ne σ hne z)).symm
  have hAs1' : eval P.le (Assign A1 mrdp s) ρ' :=
    (eval_congr P.le (Assign A1 mrdp s) σ ρ' (fun v hv => hAg v (freeIn_assign A1 mrdp s v hv))).mp hAs
  rcases eval_assign_standard_nat P A1 mrdp s hA1 ρ' hAs1' with ⟨M1', _, hZ1', hS1', hS1Pi', _, _⟩
  rcases eval_assign_standard_nat P A2 mrdp s hA2 ρ' hAs2 with ⟨M2, _, hZ2, hS2, hS2Pi, hF2, hStd2⟩
  have hR2 := R.red A2 s ρ' hA2 hAs2 M2 hZ2 hS2 hStd2
  rcases eval_assign_order_iso P A2 mrdp s hA2 ρ' hAs2 with ⟨_, f2, hf2R, hf2S, hf2O⟩
  rcases assignment_of_codes P T R.hLe (InIdeal P (ρ' A2.aI) (ρ' A2.bI))
      (fun X Y : CodedReal P A2 ρ' => SemRel2Sig P (ρ' A2.tRed.neg) X.d0 Y.d1) f2 hf2S hf2O
      (fun X => degOf (bitsOf P A2 ρ' M2 X)) hR2 (R.jump A2 s ρ' hA2 hAs2 M2 hZ2 hS2 hStd2)
      (R.ideal _ _) with
    ⟨A2M, hDM2, hIA2, hW2⟩
  rcases eval_extends_preserves_reals P A1 A2 bpIota mrdp s hA1 hA2 hbp ρ'
      hAs1' hAs2 hExt M1'.numeral M2.numeral hZ1' hZ2
      (fun k => hS1' (M1'.numeral k)) (fun k => hS2Pi (M2.numeral k)) hF2 with
    ⟨_, hReal⟩
  have hNum : ∀ k, (M1.numeral k).d0 = (M1'.numeral k).d0 :=
    numeral_d0_congr P A1 σ ρ' hAg M1 M1' hZ1 hZ1' hS1Pi hS1Pi' hF1
  let tr : CodedReal P A1 σ → CodedReal P A1 ρ' := fun X =>
    ⟨X.d0, X.d1, X.d2, (semElemM_congr P hAg _ _ _).mp X.ok⟩
  have hBitsTr : ∀ X, bitsOf P A1 ρ' M1' (tr X) = bitsOf P A1 σ M1 X := by
    intro X; funext k
    show SemRel2Sig P (ρ' A1.tMem.neg) (M1'.numeral k).d0 X.d1 =
         SemRel2Sig P (σ A1.tMem.neg) (M1.numeral k).d0 X.d1
    rw [hAg _ htm, hNum k]
  have hIdeq : ∀ d, InIdeal P (σ A1.aI) (σ A1.bI) d ↔ InIdeal P (ρ' A1.aI) (ρ' A1.bI) d := by
    intro d; rw [hAg _ haI, hAg _ hbI]
  refine ⟨A2M, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- DM1 ⊆ DM2
    intro d hd
    rcases (hDM1 d).mp hd with ⟨X, rfl⟩
    rcases hReal (tr X) with ⟨Y, _, hBits, _⟩
    refine (hDM2 _).mpr ⟨Y, ?_⟩
    show degOf (bitsOf P A2 ρ' M2 Y) = degOf (bitsOf P A1 σ M1 X)
    rw [← hBitsTr X]
    congr 1; funext k; exact propext (hBits k).symm
  · -- I1 ⊆ I2
    intro d hd
    have hd' : InIdeal P (ρ' A1.aI) (ρ' A1.bI) d := (hIdeq d).mp ((hIA1 d).mp hd)
    refine (hIA2 d).mpr ?_
    exact extends_I_sub P A1 A2 bpIota s hA1 hA2 ρ' hExt d hd'
  · -- f2 = f1 on DM1
    intro d hd
    rcases (hDM1 d).mp hd with ⟨X, rfl⟩
    rcases hReal (tr X) with ⟨Y, _, hBits, hAgr⟩
    have hYdeg : degOf (bitsOf P A2 ρ' M2 Y) = degOf (bitsOf P A1 σ M1 X) := by
      rw [← hBitsTr X]; congr 1; funext k; exact propext (hBits k).symm
    have hW2Y := hW2 Y
    rw [hYdeg] at hW2Y
    rw [hW2Y, hW1 X]
    have hI1' : InIdeal P (ρ' A1.aI) (ρ' A1.bI) (f1 X).1 := (hIdeq _).mp (f1 X).2
    have hBr' : SemBridge P ρ' A1.bpF (tr X).d0 (f1 X).1 :=
      (semBridge_congr P (fun v hv => hAg v (hbpFmem v hv)) _ _).mp (hf1R X)
    exact (hAgr (f1 X).1 (f2 Y).1 hI1' (f2 Y).2 hBr' (hf2R Y)).symm
  · -- z ∈ I2
    refine (hIA2 z).mpr ?_
    rw [eval_fInIdeal P] at hzI
    have hz2Not : z2 ∉ A2.vars ++ bpIota.vars := by
      simp [List.mem_append, hz2NotA2, hz2NotBp]
    rw [hOut z2 hz2Not, update_self] at hzI
    exact hzI

/--
  **Non-Vacuous, Non-Circular Semantic Bridge for `PhiSigma6_d` / `PhiPi6_d`:**
  Replaces the vacuous `decode` field with:
    1. `real : AssignRealization P T mrdp degOf` (per-`Assign` model realization — zero mention of
       `PinArith`, `Extends`, `ExtClause`, `TargetMatch`, or `Assignment`);
    2. `pin` (explicitly guarded by `eval Assign ∧ eval PinArith`, pinning `degOf (bitsOf zd) = d_target`
       for good `(n, e)` with `d_target = [Φ_e^{J^n(∅)}]_T`);
    3. `honest` (existence of an honest witness assignment `σ₀`).
  `ACA0Decode.tarskiDelta6Bridge_of_aca0` discharges BOTH `real` AND `pin` directly from `MrdpCorrect`
  and `eval_axACA0_complete` + `eval_pinArith_chain`!
-/
structure TarskiDelta6Bridge {D : Type} (P : DegreePosetZero D) (T : PublishedComputabilityTheorems D)
    (mrdp : MrdpSpecs) (n e : Nat) (d_target : D) where
  degOf  : (Nat → Prop) → D
  real   : AssignRealization P T mrdp degOf
  pin    : ∀ σ : Nat → D,
    let A1    := AssignParams.mkAt 1
    let jumps := mkTriples 83 n
    let nums  := mkTriples (83 + 3 * n) e
    let sBase := 200 + 3 * n + 3 * e
    eval P.le (Assign A1 mrdp sBase) σ →
    eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ →
    ∀ M : CodedArith P.toDegreePoset (CodedNat P A1 σ),
      M.zero.d0 = σ A1.n0_0 →
      (∀ x, SemRel2Sig P (σ A1.tSucc.neg) x.d0 (M.succ x).d1) →
      (∀ k : CodedNat P A1 σ, ∃ m : Nat, k = M.numeral m) →
      ∀ zd : CodedReal P A1 σ, zd.d0 = σ 80 →
        degOf (bitsOf P A1 σ M zd) = d_target
  honest : ∃ σ₀ : Nat → D,
    let A1     := AssignParams.mkAt 1
    let jumps  := mkTriples 83 n
    let nums   := mkTriples (83 + 3 * n) e
    let z2     := 83 + 3 * n + 3 * e
    let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
    let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
    let sBase  := 200 + 3 * n + 3 * e
    eval P.le (Assign A1 mrdp sBase) σ₀ ∧
    eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ₀ ∧
    eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ₀

/--
  **END-TO-END TARSKI ADEQUACY THEOREM (`PhiSigma6_d` & `PhiPi6_d` — Parameterized on `TarskiDelta6Bridge`):**
  Evaluates the literal pure-`{≤}` ASTs `PhiSigma6_d mrdp n e` (`InSigma 6`) and
  `PhiPi6_d mrdp n e` (`InPi 6`) under Tarski semantics `Formula.eval P.le`.
  Directly invokes `eval_assign_standard_nat`, `eval_assign_order_iso`, `realize_extClause_assignment`
  (using `eval_extends_preserves_reals` & `extends_I_sub`), and `one_round_persistence_elimination`
  to prove that **both** formulas define the exact singleton `{d_target}` on variable `xVar = 0`.
-/
theorem eval_phiSigma6_d_and_phiPi6_d_iff {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs) (n e : Nat) (d_target : D)
    (B : TarskiDelta6Bridge P T mrdp n e d_target) (ρ : Nat → D) :
    (eval P.le (PhiSigma6_d mrdp n e) ρ ↔ ρ 0 = d_target) ∧
    (eval P.le (PhiPi6_d mrdp n e) ρ ↔ ρ 0 = d_target) := by
  let A1     := AssignParams.mkAt 1
  let jumps  := mkTriples 83 n
  let nums   := mkTriples (83 + 3 * n) e
  let z2     := 83 + 3 * n + 3 * e
  let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
  let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
  let sBase  := 200 + 3 * n + 3 * e
  let ov     := outerVars A1 jumps nums 80 81 82
  have h0NotMem : 0 ∉ ov := zero_not_mem_outerVars n e
  have hA1Lt : ∀ v ∈ A1.vars, v < sBase := fun v hv => by
    have := (assignParams_mkAt_bounds 1 v hv).2; omega
  have hA2Lt : ∀ v ∈ A2.vars, v < sBase := fun v hv => by
    have := (assignParams_mkAt_bounds (84 + 3 * n + 3 * e) v hv).2; omega
  have hbpLt : ∀ v ∈ bpIota.vars, v < sBase := fun v hv => by
    have := (bridgeParams_mkAt_bounds (163 + 3 * n + 3 * e) v hv).2; omega
  have hz2NotA1 : z2 ∉ A1.vars := fun h => by
    have := (assignParams_mkAt_bounds 1 z2 h).2; omega
  have hDisjA2 : ∀ v ∈ A1.vars, v ∉ A2.vars := fun v hv1 hv2 => by
    have h1 := (assignParams_mkAt_bounds 1 v hv1).2
    have h2 := (assignParams_mkAt_bounds (84 + 3 * n + 3 * e) v hv2).1; omega
  have hDisjBp : ∀ v ∈ A1.vars, v ∉ bpIota.vars := fun v hv1 hv2 => by
    have h1 := (assignParams_mkAt_bounds 1 v hv1).2
    have h2 := (bridgeParams_mkAt_bounds (163 + 3 * n + 3 * e) v hv2).1; omega
  have hz2NotA2 : z2 ∉ A2.vars := fun h => by
    have := (assignParams_mkAt_bounds (84 + 3 * n + 3 * e) z2 h).1; omega
  have hz2NotBp : z2 ∉ bpIota.vars := fun h => by
    have := (bridgeParams_mkAt_bounds (163 + 3 * n + 3 * e) z2 h).1; omega
  have hbpFLt : ∀ v ∈ A1.bpF.vars, v < sBase := fun v hv =>
    hA1Lt v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  have hValidForces : ∀ σ : Nat → D,
      eval P.le (Assign A1 mrdp sBase) σ →
      eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ →
      eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ →
      (eval P.le (TargetMatch A1 80 0 sBase) σ ↔ σ 0 = d_target) := by
    intro σ hAs hPin hExt
    -- 1. Standard `ℕ` (`eval_assign_standard_nat`)
    rcases eval_assign_standard_nat P A1 mrdp sBase hA1Lt σ hAs with
      ⟨M1, _, hZ1, hS1, hS1Pi, hF1, hStd1⟩
    -- 2. Order-isomorphism `f1 : CodedReal ≃ I₁` (`eval_assign_order_iso`)
    rcases eval_assign_order_iso P A1 mrdp sBase hA1Lt σ hAs with
      ⟨hFUnique, f1, hFGraph, hFSurj, hFOrder⟩
    -- 3. Build `A1M : Assignment T` and 1-round extension from `AssignRealization` + `ExtClause`!
    rcases realize_extClause_assignment P T mrdp B.degOf B.real A1 A2 bpIota z2 sBase
        hA1Lt hA2Lt hbpLt hz2NotA1 hDisjA2 hDisjBp hz2NotA2 hz2NotBp σ hAs hExt
        M1 hZ1 hS1 hS1Pi hF1 hStd1 f1 hFGraph hFSurj hFOrder with
      ⟨A1M, hDM1, _, hW1, hExtM⟩
    -- 4. Extract pinned real `zd` from `PinArith` and pin its degree via `B.pin`
    have hZdOk : SemElemM P A1 σ (σ 80) (σ 81) (σ 82) := by
      have hP := hPin
      rw [PinArith, eval_andList_iff] at hP
      have h1 := hP (fElemM A1 80 81 82 (sBase + 41)) (by simp)
      exact (eval_fElemM P A1 (by omega) (by omega) (by omega)
        (fun v hv => by have := hA1Lt v hv; omega) σ).mp h1
    let zd : CodedReal P A1 σ := ⟨σ 80, σ 81, σ 82, hZdOk⟩
    have hdt : B.degOf (bitsOf P A1 σ M1 zd) = d_target :=
      B.pin σ hAs hPin M1 hZ1 hS1 hStd1 zd rfl
    have hdMem : A1M.DM d_target := by
      rw [← hdt]; exact (hDM1 _).mpr ⟨zd, rfl⟩
    have hFMatch : A1M.f d_target = (f1 zd).1 := by
      rw [← hdt]; exact hW1 zd
    -- 5. Discharge `TargetMatch` via `eval_assign_order_iso` + `one_round_persistence_elimination`
    have hTM_iff : eval P.le (TargetMatch A1 80 0 sBase) σ ↔ σ 0 = (f1 zd).1 := by
      simp only [TargetMatch, eval_and, eval_fInIdeal P]
      rw [eval_fBridgeGraph P A1.bpF (by omega : 80 < sBase) (by omega : 0 < sBase) hbpFLt]
      constructor
      · rintro ⟨hIn0, hBr0⟩
        have hSub : (⟨σ 0, hIn0⟩ : { d : D // InIdeal P (σ A1.aI) (σ A1.bI) d }) = f1 zd :=
          hFUnique zd ⟨σ 0, hIn0⟩ (f1 zd) hBr0 (hFGraph zd)
        exact congrArg Subtype.val hSub
      · intro hEq
        rw [hEq]
        exact ⟨(f1 zd).2, hFGraph zd⟩
    have hFid : A1M.f d_target = d_target :=
      one_round_persistence_elimination T A1M hExtM d_target hdMem
    rw [hTM_iff, ← hFMatch, hFid]
  -- Helper: adjust σ₀ to agree with ρ outside `ov`
  have hHonestForRho : ∃ σ : Nat → D,
      (∀ v, v ∉ ov → σ v = ρ v) ∧
      eval P.le (Assign A1 mrdp sBase) σ ∧
      eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ ∧
      eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ := by
    rcases B.honest with ⟨σ₀, hAs0, hPin0, hExt0⟩
    let σ : Nat → D := fun v => if v ∈ ov then σ₀ v else ρ v
    have hAgreeOv : ∀ v, v ∈ ov → σ v = σ₀ v := fun v hv => by simp [σ, hv]
    have hAgreeOut : ∀ v, v ∉ ov → σ v = ρ v := fun v hv => by simp [σ, hv]
    have hAs : eval P.le (Assign A1 mrdp sBase) σ :=
      (eval_congr P.le (Assign A1 mrdp sBase) σ₀ σ (fun v hv =>
        (hAgreeOv v (by
          have hfi := freeIn_assign A1 mrdp sBase v hv
          simp only [ov, outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hfi)))).symm)).mp hAs0
    have hPin : eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ :=
      (eval_congr P.le (PinArith A1 jumps nums 80 81 82 sBase) σ₀ σ (fun v hv =>
        (hAgreeOv v (freeIn_pinArith A1 jumps nums 80 81 82 sBase v hv)).symm)).mp hPin0
    have hExt : eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ :=
      (eval_congr P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ₀ σ (fun v hv =>
        (hAgreeOv v (by
          have hfi := freeIn_extClause A1 A2 bpIota mrdp z2 sBase v hv
          simp only [ov, outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hfi)))).symm)).mp hExt0
    exact ⟨σ, hAgreeOut, hAs, hPin, hExt⟩
  constructor
  · -- PhiSigma6_d
    simp only [PhiSigma6_d, PhiSigma6]
    rw [eval_exList_iff]
    constructor
    · rintro ⟨σ, hOut, hConj⟩
      rw [eval_andList_iff] at hConj
      have hAs  : eval P.le (Assign A1 mrdp sBase) σ := hConj _ (by simp [A1, sBase])
      have hPin : eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ := hConj _ (by simp [A1, jumps, nums, sBase])
      have hExt : eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ := hConj _ (by simp [A1, z2, A2, bpIota, sBase])
      have hTM  : eval P.le (TargetMatch A1 80 0 sBase) σ := hConj _ (by simp [A1, sBase])
      have hEq : σ 0 = d_target := (hValidForces σ hAs hPin hExt).mp hTM
      rw [← hOut 0 h0NotMem]; exact hEq
    · intro hRho
      rcases hHonestForRho with ⟨σ, hOut, hAs, hPin, hExt⟩
      refine ⟨σ, hOut, ?_⟩
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · exact hAs
      · exact hPin
      · exact hExt
      · exact (hValidForces σ hAs hPin hExt).mpr (by rw [hOut 0 h0NotMem, hRho])
  · -- PhiPi6_d
    simp only [PhiPi6_d, PhiPi6]
    rw [eval_allList_iff]
    constructor
    · intro hAll
      rcases hHonestForRho with ⟨σ, hOut, hAs, hPin, hExt⟩
      have hImp := hAll σ hOut
      rw [eval, eval_andList_iff] at hImp
      have hTM : eval P.le (TargetMatch A1 80 0 sBase) σ := hImp (by
        intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl
        · exact hAs
        · exact hPin
        · exact hExt)
      rw [← hOut 0 h0NotMem]
      exact (hValidForces σ hAs hPin hExt).mp hTM
    · intro hRho σ hOut
      rw [eval, eval_andList_iff]
      intro hConj
      have hAs  : eval P.le (Assign A1 mrdp sBase) σ := hConj _ (by simp [A1, sBase])
      have hPin : eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ := hConj _ (by simp [A1, jumps, nums, sBase])
      have hExt : eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ := hConj _ (by simp [A1, z2, A2, bpIota, sBase])
      exact (hValidForces σ hAs hPin hExt).mpr (by rw [hOut 0 h0NotMem, hRho])

/-! ### Direct Tarski Decoding of `TargetJumpIter` (Zero Circularity) -/

/-- `n`-fold function iteration `f^[n] x` (`iterN f (k+1) x = f (iterN f k x)`). -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | k + 1, x => f (iterN f k x)

private theorem mkTriples_length (start n : Nat) : (mkTriples start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [mkTriples, ih]

private theorem mkTriples_getElem (start n k : Nat) (hk : k < n) :
    (mkTriples start n)[k]'(by rw [mkTriples_length]; exact hk) =
      (start + 3 * k, start + 3 * k + 1, start + 3 * k + 2) := by
  induction n generalizing start k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [mkTriples]
    | succ k' =>
      have hk' : k' < m := by omega
      simp only [mkTriples, List.getElem_cons_succ]
      rw [ih (start + 3) k' hk']
      have h1 : start + 3 + 3 * k' = start + 3 * (k' + 1) := by omega
      rw [h1]

private theorem chainLast_mkTriples (start n : Nat) :
    chainLast (start, start + 1, start + 2) (mkTriples (start + 3) n) =
      (start + 3 * n, start + 3 * n + 1, start + 3 * n + 2) := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [mkTriples, chainLast]
    rw [ih (start + 3)]
    have h1 : start + 3 + 3 * k = start + 3 * (k + 1) := by omega
    rw [h1]

private theorem mem_triplesVars_bounds (start n v : Nat)
    (hv : v ∈ triplesVars ((start, start + 1, start + 2) :: mkTriples (start + 3) n)) :
    start ≤ v ∧ v < start + 3 + 3 * n := by
  have hgen : ∀ ts : List (Nat × Nat × Nat), v ∈ triplesVars ts →
      ∃ t ∈ ts, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro ts h
    unfold triplesVars at h
    rcases List.mem_flatten.mp h with ⟨l, hl, hvl⟩
    rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvl
    exact ⟨t, ht, hvl⟩
  rcases hgen _ hv with ⟨t, ht, hv'⟩
  rcases List.mem_cons.mp ht with rfl | hrest
  · dsimp only at hv'
    rcases hv' with rfl | rfl | rfl <;> omega
  · have hb := mkTriples_bounds (start + 3) n t hrest
    rcases hv' with rfl | rfl | rfl <;> omega

private theorem chain_getElem (start n k : Nat) (hk : k < n + 1) :
    ((start, start + 1, start + 2) :: mkTriples (start + 3) n)[k]'(by simp [mkTriples_length]; exact hk) =
      (start + 3 * k, start + 3 * k + 1, start + 3 * k + 2) := by
  cases k with
  | zero => simp
  | succ k' =>
    simp only [List.getElem_cons_succ]
    rw [mkTriples_getElem (start + 3) n k' (by omega)]
    have h1 : start + 3 + 3 * k' = start + 3 * (k' + 1) := by omega
    rw [h1]

/--
  **DIRECT TARSKI DECODING OF `TargetJumpIter` (Unconditional given `Assign`):**
  Unfolds the literal closed pure-`{≤}` AST `TargetJumpIter A1 n xVar wVar s` directly under
  `Formula.eval P.le`, proving it holds if and only if `σ xVar, σ wVar ∈ I₁` and there exists an
  `n`-step coded jump chain `X : Fin (n + 1) → CodedReal P A1 σ` mapping `f_iso (X 0) = σ xVar`
  and `f_iso (X n) = σ wVar`!
-/
theorem eval_targetJumpIter_standard {D : Type} (P : DegreePosetZero D)
    (A1 : AssignParams) (n xVar wVar s : Nat)
    (hA1Lt : ∀ v ∈ A1.vars, v < s) (hxLt : xVar < s) (hwLt : wVar < s)
    (σ : Nat → D)
    (hFUnique : ∀ (x : CodedReal P A1 σ) (d1 d2 : { d : D // InIdeal P (σ A1.aI) (σ A1.bI) d }),
      SemBridge P σ A1.bpF x.d0 d1.1 → SemBridge P σ A1.bpF x.d0 d2.1 → d1 = d2)
    (f_iso : CodedReal P A1 σ → { d : D // InIdeal P (σ A1.aI) (σ A1.bI) d })
    (hFGraph : ∀ x : CodedReal P A1 σ, SemBridge P σ A1.bpF x.d0 (f_iso x).1) :
    eval P.le (TargetJumpIter A1 n xVar wVar s) σ ↔
      InIdeal P (σ A1.aI) (σ A1.bI) (σ xVar) ∧
      InIdeal P (σ A1.aI) (σ A1.bI) (σ wVar) ∧
      ∃ X : Fin (n + 1) → CodedReal P A1 σ,
        (f_iso (X ⟨0, Nat.zero_lt_succ n⟩)).1 = σ xVar ∧
        (f_iso (X ⟨n, Nat.lt_succ_self n⟩)).1 = σ wVar ∧
        ∀ i : Fin n, SemRel2Sig P (σ A1.tJump.neg) (X ⟨i.val, by omega⟩).d0 (X ⟨i.val + 1, by omega⟩).d1 := by
  let x0t : Nat × Nat × Nat := (s, s + 1, s + 2)
  let rest := mkTriples (s + 3) n
  let chain := x0t :: rest
  let last := chainLast x0t rest
  let sc := s + 3 + 3 * n
  have hLastEq : last = (s + 3 * n, s + 3 * n + 1, s + 3 * n + 2) := chainLast_mkTriples s n
  have hChainLen : chain.length = n + 1 := by simp [chain, rest, mkTriples_length]
  have hA1LtSc : ∀ v ∈ A1.vars, v < sc := fun v hv => by have := hA1Lt v hv; omega
  have hbpFLt : ∀ v ∈ A1.bpF.vars, v < sc + 12 := fun v hv => by
    have := hA1Lt v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv); omega
  have hbpFLt19 : ∀ v ∈ A1.bpF.vars, v < sc + 19 := fun v hv => by
    have := hbpFLt v hv; omega
  have htJumpLt : A1.tJump.neg < sc + 11 := by
    have := hA1Lt A1.tJump.neg (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars]); omega
  unfold TargetJumpIter
  rw [eval_exList_iff]
  constructor
  · rintro ⟨σ', hOut, hConj⟩
    rw [eval_andList_iff] at hConj
    have hAgreeLt : ∀ v, v < s → σ' v = σ v := fun v hv =>
      hOut v (fun hm => by have := mem_triplesVars_bounds s n v hm; omega)
    have hAgreeA1 : ∀ v ∈ A1.vars, σ' v = σ v := fun v hv => hAgreeLt v (hA1Lt v hv)
    have hAgreeBp : ∀ v ∈ A1.bpF.vars, σ' v = σ v := fun v hv =>
      hAgreeA1 v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
    have hSemElemEq : ∀ a0 a1 a2, SemElemM P A1 σ' a0 a1 a2 ↔ SemElemM P A1 σ a0 a1 a2 := by
      intro a0 a1 a2
      simp only [SemElemM,
        hAgreeA1 A1.aM0 (by simp [AssignParams.vars]), hAgreeA1 A1.bM0 (by simp [AssignParams.vars]),
        hAgreeA1 A1.aM1 (by simp [AssignParams.vars]), hAgreeA1 A1.bM1 (by simp [AssignParams.vars]),
        hAgreeA1 A1.aM2 (by simp [AssignParams.vars]), hAgreeA1 A1.bM2 (by simp [AssignParams.vars]),
        hAgreeA1 A1.p01.pos (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars]),
        hAgreeA1 A1.p02.pos (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])]
    have hSemBrEq : ∀ u d, SemBridge P σ' A1.bpF u d ↔ SemBridge P σ A1.bpF u d := by
      intro u d
      simp only [SemBridge,
        hAgreeBp A1.bpF.aC (by simp [BridgeParams.vars]), hAgreeBp A1.bpF.bC (by simp [BridgeParams.vars]),
        hAgreeBp A1.bpF.p1 (by simp [BridgeParams.vars]), hAgreeBp A1.bpF.h1 (by simp [BridgeParams.vars]),
        hAgreeBp A1.bpF.bF (by simp [BridgeParams.vars]), hAgreeBp A1.bpF.g0 (by simp [BridgeParams.vars]),
        hAgreeBp A1.bpF.g1 (by simp [BridgeParams.vars])]
    have hInX : InIdeal P (σ A1.aI) (σ A1.bI) (σ xVar) := by
      have h := (eval_fInIdeal P xVar A1.aI A1.bI σ').mp (hConj _ (by simp))
      rwa [hAgreeLt xVar hxLt, hAgreeA1 A1.aI (by simp [AssignParams.vars]),
           hAgreeA1 A1.bI (by simp [AssignParams.vars])] at h
    have hInW : InIdeal P (σ A1.aI) (σ A1.bI) (σ wVar) := by
      have h := (eval_fInIdeal P wVar A1.aI A1.bI σ').mp (hConj _ (by simp))
      rwa [hAgreeLt wVar hwLt, hAgreeA1 A1.aI (by simp [AssignParams.vars]),
           hAgreeA1 A1.bI (by simp [AssignParams.vars])] at h
    have hElemAt : ∀ k : Fin (n + 1),
        SemElemM P A1 σ (σ' (s + 3 * k.val)) (σ' (s + 3 * k.val + 1)) (σ' (s + 3 * k.val + 2)) := by
      intro k
      have hMemT : (s + 3 * k.val, s + 3 * k.val + 1, s + 3 * k.val + 2) ∈ chain := by
        rw [← chain_getElem s n k.val k.isLt]
        exact List.getElem_mem (hChainLen.symm ▸ k.isLt)
      have hEv := hConj (fElemM A1 (s + 3 * k.val) (s + 3 * k.val + 1) (s + 3 * k.val + 2) sc) (by
        simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨_, hMemT, rfl⟩))
      have h1 := (eval_fElemM P A1 (by omega) (by omega) (by omega) hA1LtSc σ').mp hEv
      exact (hSemElemEq _ _ _).mp h1
    let X : Fin (n + 1) → CodedReal P A1 σ := fun k =>
      ⟨σ' (s + 3 * k.val), σ' (s + 3 * k.val + 1), σ' (s + 3 * k.val + 2), hElemAt k⟩
    refine ⟨hInX, hInW, X, ?_, ?_, ?_⟩
    · -- `f_iso (X 0) = σ xVar`
      have hEv := hConj (fBridgeGraph A1.bpF s xVar
          (sc + 12) (sc + 13) (sc + 14) (sc + 15) (sc + 16) (sc + 17) (sc + 18)) (by
        simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
      have hBr' : SemBridge P σ' A1.bpF (σ' s) (σ' xVar) :=
        (eval_fBridgeGraph P A1.bpF (by omega) (by omega) hbpFLt σ').mp hEv
      have hBr : SemBridge P σ A1.bpF (X ⟨0, Nat.zero_lt_succ n⟩).d0 (σ xVar) := by
        rw [← hAgreeLt xVar hxLt]
        exact (hSemBrEq _ _).mp hBr'
      have hSub := hFUnique (X ⟨0, Nat.zero_lt_succ n⟩) (f_iso (X ⟨0, Nat.zero_lt_succ n⟩))
        ⟨σ xVar, hInX⟩ (hFGraph _) hBr
      exact congrArg Subtype.val hSub
    · -- `f_iso (X n) = σ wVar`
      have hEv := hConj (fBridgeGraph A1.bpF last.1 wVar
          (sc + 19) (sc + 20) (sc + 21) (sc + 22) (sc + 23) (sc + 24) (sc + 25)) (by
        simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hLast1 : last.1 = s + 3 * n := by rw [hLastEq]
      have hBr' : SemBridge P σ' A1.bpF (σ' last.1) (σ' wVar) :=
        (eval_fBridgeGraph P A1.bpF (by omega) (by omega) hbpFLt19 σ').mp hEv
      have hBr : SemBridge P σ A1.bpF (X ⟨n, Nat.lt_succ_self n⟩).d0 (σ wVar) := by
        rw [← hAgreeLt wVar hwLt]
        have := (hSemBrEq _ _).mp hBr'
        rwa [hLast1] at this
      have hSub := hFUnique (X ⟨n, Nat.lt_succ_self n⟩) (f_iso (X ⟨n, Nat.lt_succ_self n⟩))
        ⟨σ wVar, hInW⟩ (hFGraph _) hBr
      exact congrArg Subtype.val hSub
    · -- `n`-step `tJump` links
      intro i
      have hZipLen : (chain.zip (chain.drop 1)).length = n := by
        simp [List.length_zip, hChainLen]
      have hiZip : i.val < (chain.zip (chain.drop 1)).length := by omega
      have hPairMem : (chain[i.val]'(by omega), chain[i.val + 1]'(by omega)) ∈ chain.zip (chain.drop 1) := by
        have hget : (chain.zip (chain.drop 1))[i.val]'hiZip =
            (chain[i.val]'(by omega), chain[i.val + 1]'(by omega)) := by
          simp [List.getElem_zip]
        rw [← hget]
        exact List.getElem_mem hiZip
      rw [chain_getElem s n i.val (by omega), chain_getElem s n (i.val + 1) (by omega)] at hPairMem
      have hEv := hConj (fRel2Sig A1.tJump.neg (s + 3 * i.val) (s + 3 * (i.val + 1) + 1) (sc + 11)) (by
        simp only [List.mem_append, List.mem_map]
        exact Or.inr ⟨_, hPairMem, rfl⟩)
      have hRel' := (eval_fRel2Sig P (by omega) (by omega) (by omega) σ').mp hEv
      rw [hAgreeA1 A1.tJump.neg (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])] at hRel'
      exact hRel'
  · -- `(⇐)`: build explicit `σ'` placing `X k` at `(s + 3*k, s + 3*k + 1, s + 3*k + 2)`!
    rintro ⟨hInX, hInW, X, hX0, hXn, hLinks⟩
    let σ' : Nat → D := fun v =>
      if h : s ≤ v ∧ v < sc then
        let idx := (v - s) / 3
        let rem := (v - s) % 3
        if hidx : idx < n + 1 then
          if rem = 0 then (X ⟨idx, hidx⟩).d0
          else if rem = 1 then (X ⟨idx, hidx⟩).d1
          else (X ⟨idx, hidx⟩).d2
        else σ v
      else σ v
    have hOut : ∀ v, v ∉ triplesVars chain → σ' v = σ v := by
      intro v hv
      by_cases hRng : s ≤ v ∧ v < sc
      · exfalso
        apply hv
        -- Every `v ∈ [s, sc)` belongs to `triplesVars chain`!
        let k := (v - s) / 3
        have hk : k < n + 1 := by omega
        have hMemT : (s + 3 * k, s + 3 * k + 1, s + 3 * k + 2) ∈ chain := by
          rw [← chain_getElem s n k hk]
          exact List.getElem_mem (hChainLen.symm ▸ hk)
        have hTri := mem_triplesVars_of_mem hMemT
        have hrem : v = s + 3 * k ∨ v = s + 3 * k + 1 ∨ v = s + 3 * k + 2 := by omega
        rcases hrem with h0 | h1 | h2
        · rw [h0]; exact hTri.1
        · rw [h1]; exact hTri.2.1
        · rw [h2]; exact hTri.2.2
      · simp [σ', hRng]
    have hAgreeLt : ∀ v, v < s → σ' v = σ v := fun v hv => by
      have hNot : ¬ (s ≤ v ∧ v < sc) := by omega
      simp [σ', hNot]
    have hAgreeA1 : ∀ v ∈ A1.vars, σ' v = σ v := fun v hv => hAgreeLt v (hA1Lt v hv)
    have hAgreeBp : ∀ v ∈ A1.bpF.vars, σ' v = σ v := fun v hv =>
      hAgreeA1 v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
    have hAt0 : ∀ k : Fin (n + 1), σ' (s + 3 * k.val) = (X k).d0 := by
      intro k
      have hRng : s ≤ s + 3 * k.val ∧ s + 3 * k.val < sc := by omega
      simp [σ', hRng, k.isLt]
    have hAt1 : ∀ k : Fin (n + 1), σ' (s + 3 * k.val + 1) = (X k).d1 := by
      intro k
      have hRng : s ≤ s + 3 * k.val + 1 ∧ s + 3 * k.val + 1 < sc := by omega
      have hDiv : (s + 3 * k.val + 1 - s) / 3 = k.val := by omega
      have hMod : (s + 3 * k.val + 1 - s) % 3 = 1 := by omega
      simp [σ', hRng, hDiv, hMod, k.isLt]
    have hAt2 : ∀ k : Fin (n + 1), σ' (s + 3 * k.val + 2) = (X k).d2 := by
      intro k
      have hRng : s ≤ s + 3 * k.val + 2 ∧ s + 3 * k.val + 2 < sc := by omega
      have hDiv : (s + 3 * k.val + 2 - s) / 3 = k.val := by omega
      have hMod : (s + 3 * k.val + 2 - s) % 3 = 2 := by omega
      simp [σ', hRng, hDiv, hMod, k.isLt]
    have hSemElemEq : ∀ a0 a1 a2, SemElemM P A1 σ' a0 a1 a2 ↔ SemElemM P A1 σ a0 a1 a2 := by
      intro a0 a1 a2
      simp only [SemElemM,
        hAgreeA1 A1.aM0 (by simp [AssignParams.vars]), hAgreeA1 A1.bM0 (by simp [AssignParams.vars]),
        hAgreeA1 A1.aM1 (by simp [AssignParams.vars]), hAgreeA1 A1.bM1 (by simp [AssignParams.vars]),
        hAgreeA1 A1.aM2 (by simp [AssignParams.vars]), hAgreeA1 A1.bM2 (by simp [AssignParams.vars]),
        hAgreeA1 A1.p01.pos (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars]),
        hAgreeA1 A1.p02.pos (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])]
    have hSemBrEq : ∀ u d, SemBridge P σ' A1.bpF u d ↔ SemBridge P σ A1.bpF u d := by
      intro u d
      simp only [SemBridge,
        hAgreeBp A1.bpF.aC (by simp [BridgeParams.vars]), hAgreeBp A1.bpF.bC (by simp [BridgeParams.vars]),
        hAgreeBp A1.bpF.p1 (by simp [BridgeParams.vars]), hAgreeBp A1.bpF.h1 (by simp [BridgeParams.vars]),
        hAgreeBp A1.bpF.bF (by simp [BridgeParams.vars]), hAgreeBp A1.bpF.g0 (by simp [BridgeParams.vars]),
        hAgreeBp A1.bpF.g1 (by simp [BridgeParams.vars])]
    refine ⟨σ', hOut, ?_⟩
    rw [eval_andList_iff]
    intro φ hφ
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
    rcases hφ with ((rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨p, hp, rfl⟩
    · rw [eval_fInIdeal P, hAgreeLt xVar hxLt,
          hAgreeA1 A1.aI (by simp [AssignParams.vars]), hAgreeA1 A1.bI (by simp [AssignParams.vars])]
      exact hInX
    · rw [eval_fInIdeal P, hAgreeLt wVar hwLt,
          hAgreeA1 A1.aI (by simp [AssignParams.vars]), hAgreeA1 A1.bI (by simp [AssignParams.vars])]
      exact hInW
    · rw [eval_fBridgeGraph P A1.bpF (by omega) (by omega) hbpFLt σ', hSemBrEq,
          hAgreeLt xVar hxLt]
      have h0 : σ' x0t.1 = (X ⟨0, Nat.zero_lt_succ n⟩).d0 := by
        simpa [x0t] using hAt0 ⟨0, Nat.zero_lt_succ n⟩
      rw [h0, ← hX0]
      exact hFGraph _
    · have hLast1 : (chainLast (s, s + 1, s + 2) (mkTriples (s + 3) n)).1 = s + 3 * n := by
        rw [chainLast_mkTriples]
      rw [hLast1, eval_fBridgeGraph P A1.bpF (by omega) (by omega) hbpFLt19 σ', hSemBrEq,
          hAgreeLt wVar hwLt, hAt0 ⟨n, Nat.lt_succ_self n⟩, ← hXn]
      exact hFGraph _
    · have htMem : t ∈ chain := List.mem_cons.mpr ht
      rcases List.getElem_of_mem htMem with ⟨k, hk, rfl⟩
      have hk' : k < n + 1 := by omega
      rw [chain_getElem s n k hk']
      dsimp only
      rw [eval_fElemM P A1 (by omega) (by omega) (by omega) hA1LtSc σ', hSemElemEq,
          hAt0 ⟨k, hk'⟩, hAt1 ⟨k, hk'⟩, hAt2 ⟨k, hk'⟩]
      exact (X ⟨k, hk'⟩).ok
    · have hpMem : p ∈ chain.zip (chain.drop 1) := hp
      rcases List.getElem_of_mem hpMem with ⟨i, hi, rfl⟩
      have hZipLen : (chain.zip (chain.drop 1)).length = n := by
        simp [List.length_zip, hChainLen]
      have hi' : i < n := by omega
      have hget : (chain.zip (chain.drop 1))[i]'hi =
          (chain[i]'(by omega), chain[i + 1]'(by omega)) := by
        simp [List.getElem_zip]
      rw [hget, chain_getElem s n i (by omega), chain_getElem s n (i + 1) (by omega)]
      dsimp only
      rw [eval_fRel2Sig P (by omega) (by omega) (by omega) σ',
          hAgreeA1 A1.tJump.neg (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars]),
          hAt0 ⟨i, by omega⟩, hAt1 ⟨i + 1, by omega⟩]
      exact hLinks ⟨i, hi'⟩

/--
  **Non-Vacuous, Non-Circular Semantic Bridge for `JumpSigma6_c` / `JumpPi6_c` (`w = x^(n)`):**
  Replaces the vacuous `decode` field with:
    1. `real : AssignRealization P T mrdp degOf` (per-`Assign` model realization — zero mention of
       `TargetJumpIter`, `Extends`, `ExtClause`, or `Assignment`);
    2. `jump_sound` (explicitly guarded by `eval Assign`, stating that coded `tJump` maps `degOf (bitsOf X)`
       to `jumpStep (degOf (bitsOf X))`);
    3. `honest` (existence of an honest witness assignment `σ₀` containing `x ∈ I₁`).
  Coded jump totality (`∀ X, ∃ Y, tJump X Y`) is discharged unconditionally in Lean via `eval_assign_jump_tot`!
  `ACA0Decode.tarskiJumpBridge_of_aca0` discharges BOTH `real` AND `jump_sound` directly from `MrdpCorrect`
  and `eval_axACA0_complete`!
-/
structure TarskiJumpBridge {D : Type} (P : DegreePosetZero D) (T : PublishedComputabilityTheorems D)
    (mrdp : MrdpSpecs) (jumpStep : D → D) where
  degOf      : (Nat → Prop) → D
  real       : AssignRealization P T mrdp degOf
  jump_sound : ∀ σ : Nat → D,
    let A1 := AssignParams.mkAt 2
    eval P.le (Assign A1 mrdp 200) σ →
    ∀ M : CodedArith P.toDegreePoset (CodedNat P A1 σ),
      M.zero.d0 = σ A1.n0_0 →
      (∀ x, SemRel2Sig P (σ A1.tSucc.neg) x.d0 (M.succ x).d1) →
      (∀ k : CodedNat P A1 σ, ∃ m : Nat, k = M.numeral m) →
      ∀ X Y : CodedReal P A1 σ,
        SemRel2Sig P (σ A1.tJump.neg) X.d0 Y.d1 →
          degOf (bitsOf P A1 σ M Y) = jumpStep (degOf (bitsOf P A1 σ M X))
  honest : ∀ x : D, ∃ σ₀ : Nat → D,
    let A1     := AssignParams.mkAt 2
    let A2     := AssignParams.mkAt 82
    let bpIota := BridgeParams.mkAt 161
    σ₀ 0 = x ∧
    eval P.le (Assign A1 mrdp 200) σ₀ ∧
    eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ₀ ∧
    InIdeal P (σ₀ A1.aI) (σ₀ A1.bI) x

private theorem xy_not_mem_jumpA1Vars :
    0 ∉ (AssignParams.mkAt 2).vars ∧ 1 ∉ (AssignParams.mkAt 2).vars := by
  exact ⟨fun h => by have := (assignParams_mkAt_bounds 2 0 h).1; omega,
         fun h => by have := (assignParams_mkAt_bounds 2 1 h).1; omega⟩

/--
  **END-TO-END NON-CIRCULAR TARSKI ADEQUACY FOR THE `Δ₆` ITERATED JUMP RELATION (`JumpSigma6_c` & `JumpPi6_c`):**
  Evaluates the literal pure-`{≤}` ASTs `JumpSigma6_c mrdp n` (`InSigma 6`) and
  `JumpPi6_c mrdp n` (`InPi 6`) under Tarski semantics `Formula.eval P.le`. Directly invokes
  `eval_assign_standard_nat`, `eval_assign_order_iso`, `realize_extClause_assignment`,
  `one_round_persistence_elimination`, `eval_assign_jump_tot`, AND `eval_targetJumpIter_standard`
  to prove that **both** formulas define the exact `n`-th iterated jump relation `ρ 1 = iterN jumpStep n (ρ 0)` (`w = x^(n)`).
-/
theorem eval_jumpSigma6_c_and_jumpPi6_c_iff {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs) (n : Nat) (jumpStep : D → D)
    (B : TarskiJumpBridge P T mrdp jumpStep) (ρ : Nat → D) :
    (eval P.le (JumpSigma6_c mrdp n) ρ ↔ ρ 1 = iterN jumpStep n (ρ 0)) ∧
    (eval P.le (JumpPi6_c mrdp n) ρ ↔ ρ 1 = iterN jumpStep n (ρ 0)) := by
  let A1     := AssignParams.mkAt 2
  let A2     := AssignParams.mkAt 82
  let bpIota := BridgeParams.mkAt 161
  have h0Not : 0 ∉ A1.vars := xy_not_mem_jumpA1Vars.1
  have h1Not : 1 ∉ A1.vars := xy_not_mem_jumpA1Vars.2
  have hA1Lt : ∀ v ∈ A1.vars, v < 200 := fun v hv => by
    have := (assignParams_mkAt_bounds 2 v hv).2; omega
  have hA2Lt : ∀ v ∈ A2.vars, v < 200 := fun v hv => by
    have := (assignParams_mkAt_bounds 82 v hv).2; omega
  have hbpLt : ∀ v ∈ bpIota.vars, v < 200 := fun v hv => by
    have := (bridgeParams_mkAt_bounds 161 v hv).2; omega
  have hz2NotA1 : 81 ∉ A1.vars := fun h => by
    have := (assignParams_mkAt_bounds 2 81 h).2; omega
  have hDisjA2 : ∀ v ∈ A1.vars, v ∉ A2.vars := fun v hv1 hv2 => by
    have h1 := (assignParams_mkAt_bounds 2 v hv1).2
    have h2 := (assignParams_mkAt_bounds 82 v hv2).1; omega
  have hDisjBp : ∀ v ∈ A1.vars, v ∉ bpIota.vars := fun v hv1 hv2 => by
    have h1 := (assignParams_mkAt_bounds 2 v hv1).2
    have h2 := (bridgeParams_mkAt_bounds 161 v hv2).1; omega
  have hz2NotA2 : 81 ∉ A2.vars := fun h => by
    have := (assignParams_mkAt_bounds 82 81 h).1; omega
  have hz2NotBp : 81 ∉ bpIota.vars := fun h => by
    have := (bridgeParams_mkAt_bounds 161 81 h).1; omega
  have hValidForces : ∀ σ : Nat → D,
      eval P.le (Assign A1 mrdp 200) σ →
      eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ →
      (eval P.le (TargetJumpIter A1 n 0 1 200) σ ↔
        InIdeal P (σ A1.aI) (σ A1.bI) (σ 0) ∧ σ 1 = iterN jumpStep n (σ 0)) := by
    intro σ hAs hExt
    rcases eval_assign_standard_nat P A1 mrdp 200 hA1Lt σ hAs with
      ⟨M1, _, hZ1, hS1, hS1Pi, hF1, hStd1⟩
    rcases eval_assign_order_iso P A1 mrdp 200 hA1Lt σ hAs with
      ⟨hFUnique, f1, hFGraph, hFSurj, hFOrder⟩
    rcases realize_extClause_assignment P T mrdp B.degOf B.real A1 A2 bpIota 81 200
        hA1Lt hA2Lt hbpLt hz2NotA1 hDisjA2 hDisjBp hz2NotA2 hz2NotBp σ hAs hExt
        M1 hZ1 hS1 hS1Pi hF1 hStd1 f1 hFGraph hFSurj hFOrder with
      ⟨A1M, hDM1, _, hW1, hExtM⟩
    let dOf : CodedReal P A1 σ → D := fun X => B.degOf (bitsOf P A1 σ M1 X)
    have hJumpSound : ∀ X Y : CodedReal P A1 σ,
        SemRel2Sig P (σ A1.tJump.neg) X.d0 Y.d1 → dOf Y = jumpStep (dOf X) :=
      B.jump_sound σ hAs M1 hZ1 hS1 hStd1
    have hJumpTot : ∀ X : CodedReal P A1 σ, ∃ Y : CodedReal P A1 σ,
        SemRel2Sig P (σ A1.tJump.neg) X.d0 Y.d1 :=
      eval_assign_jump_tot P A1 mrdp 200 hA1Lt σ hAs
    -- FIRST: invoke 1-round persistence elimination to prove `(f1 X).1 = dOf X` for ALL `X`!
    have hIsoEqDOf : ∀ X : CodedReal P A1 σ, (f1 X).1 = dOf X := by
      intro X
      rw [← hW1 X]
      exact one_round_persistence_elimination T A1M hExtM (dOf X) ((hDM1 _).mpr ⟨X, rfl⟩)
    -- SECOND: unfold `TargetJumpIter` directly in Lean via `eval_targetJumpIter_standard`!
    rw [eval_targetJumpIter_standard P A1 n 0 1 200 hA1Lt (by omega) (by omega) σ hFUnique f1 hFGraph]
    constructor
    · rintro ⟨hInX, _, X, hX0, hXn, hLinks⟩
      refine ⟨hInX, ?_⟩
      have hStep : ∀ k (hk : k < n + 1), dOf (X ⟨k, hk⟩) = iterN jumpStep k (σ 0) := by
        intro k
        induction k with
        | zero =>
          intro hk
          rw [← hIsoEqDOf, hX0]; rfl
        | succ k ih =>
          intro hk
          have hPrev := ih (by omega)
          have hJ := hJumpSound (X ⟨k, by omega⟩) (X ⟨k + 1, hk⟩) (hLinks ⟨k, by omega⟩)
          rw [hJ, hPrev]; rfl
      rw [← hXn, hIsoEqDOf]
      exact hStep n (Nat.lt_succ_self n)
    · rintro ⟨hInX, hEq1⟩
      rcases hFSurj ⟨σ 0, hInX⟩ with ⟨X0, hX0⟩
      let nextJump : CodedReal P A1 σ → CodedReal P A1 σ := fun X => Classical.choose (hJumpTot X)
      have hNextLink : ∀ X, SemRel2Sig P (σ A1.tJump.neg) X.d0 (nextJump X).d1 :=
        fun X => Classical.choose_spec (hJumpTot X)
      let X : Fin (n + 1) → CodedReal P A1 σ := fun k => iterN nextJump k.val X0
      have hXDOf : ∀ k : Nat, dOf (iterN nextJump k X0) = iterN jumpStep k (σ 0) := by
        intro k
        induction k with
        | zero =>
          change dOf X0 = σ 0
          rw [← hIsoEqDOf X0, hX0]
        | succ k ih =>
          change dOf (nextJump (iterN nextJump k X0)) = jumpStep (iterN jumpStep k (σ 0))
          rw [hJumpSound _ _ (hNextLink (iterN nextJump k X0)), ih]
      have hXnEq : (f1 (X ⟨n, Nat.lt_succ_self n⟩)).1 = σ 1 := by
        rw [hIsoEqDOf, hXDOf n, ← hEq1]
      have hInW : InIdeal P (σ A1.aI) (σ A1.bI) (σ 1) := by
        rw [← hXnEq]
        exact (f1 (X ⟨n, Nat.lt_succ_self n⟩)).2
      refine ⟨hInX, hInW, X, ?_, hXnEq, fun i => ?_⟩
      · exact congrArg Subtype.val hX0
      · exact hNextLink (iterN nextJump i.val X0)
  have hHonestForRho : ∃ σ : Nat → D,
      (∀ v, v ∉ A1.vars → σ v = ρ v) ∧
      eval P.le (Assign A1 mrdp 200) σ ∧
      eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ ∧
      InIdeal P (σ A1.aI) (σ A1.bI) (σ 0) := by
    rcases B.honest (ρ 0) with ⟨σ₀, hσ0, hAs0, hExt0, hIn0⟩
    let σ : Nat → D := fun v => if v ∈ A1.vars then σ₀ v else ρ v
    have hAgreeA1 : ∀ v, v ∈ A1.vars → σ v = σ₀ v := fun v hv => by simp [σ, hv]
    have hAgreeOut : ∀ v, v ∉ A1.vars → σ v = ρ v := fun v hv => by simp [σ, hv]
    have hAs : eval P.le (Assign A1 mrdp 200) σ :=
      (eval_congr P.le (Assign A1 mrdp 200) σ₀ σ (fun v hv =>
        (hAgreeA1 v (freeIn_assign A1 mrdp 200 v hv)).symm)).mp hAs0
    have hExt : eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ :=
      (eval_congr P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ₀ σ (fun v hv =>
        (hAgreeA1 v (freeIn_extClause A1 A2 bpIota mrdp 81 200 v hv)).symm)).mp hExt0
    have hIn : InIdeal P (σ A1.aI) (σ A1.bI) (σ 0) := by
      rw [hAgreeA1 A1.aI (by simp [AssignParams.vars]),
          hAgreeA1 A1.bI (by simp [AssignParams.vars]),
          hAgreeOut 0 h0Not]
      exact hIn0
    exact ⟨σ, hAgreeOut, hAs, hExt, hIn⟩
  constructor
  · simp only [JumpSigma6_c, JumpSigma6]
    rw [eval_exList_iff]
    constructor
    · rintro ⟨σ, hOut, hConj⟩
      rw [eval_andList_iff] at hConj
      have hAs  : eval P.le (Assign A1 mrdp 200) σ := hConj _ (by simp [A1])
      have hExt : eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ := hConj _ (by simp [A1, A2, bpIota])
      have hTJ  : eval P.le (TargetJumpIter A1 n 0 1 200) σ := hConj _ (by simp [A1])
      have hEq := ((hValidForces σ hAs hExt).mp hTJ).2
      rw [hOut 0 h0Not, hOut 1 h1Not] at hEq; exact hEq
    · intro hRho
      rcases hHonestForRho with ⟨σ, hOut, hAs, hExt, hIn⟩
      refine ⟨σ, hOut, ?_⟩
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact hAs
      · exact hExt
      · exact (hValidForces σ hAs hExt).mpr ⟨hIn, by rw [hOut 0 h0Not, hOut 1 h1Not, hRho]⟩
  · simp only [JumpPi6_c, JumpPi6]
    rw [eval_allList_iff]
    constructor
    · intro hAll
      rcases hHonestForRho with ⟨σ, hOut, hAs, hExt, hIn⟩
      have hImp := hAll σ hOut
      rw [eval, eval_andList_iff] at hImp
      have hTJ : eval P.le (TargetJumpIter A1 n 0 1 200) σ := hImp (by
        intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl
        · exact hAs
        · exact hExt
        · rw [eval_fInIdeal P]; exact hIn)
      have hEq := ((hValidForces σ hAs hExt).mp hTJ).2
      rw [hOut 0 h0Not, hOut 1 h1Not] at hEq; exact hEq
    · intro hRho σ hOut
      rw [eval, eval_andList_iff]
      intro hConj
      have hAs  : eval P.le (Assign A1 mrdp 200) σ := hConj _ (by simp [A1])
      have hExt : eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ := hConj _ (by simp [A1, A2, bpIota])
      have hIn  : InIdeal P (σ A1.aI) (σ A1.bI) (σ 0) := by
        have h := hConj (fInIdeal 0 A1.aI A1.bI) (by simp [A1]); rw [eval_fInIdeal P] at h; exact h
      exact (hValidForces σ hAs hExt).mpr ⟨hIn, by rw [hOut 0 h0Not, hOut 1 h1Not, hRho]⟩

end Semantics
end TuringDelta6
