/-
  TuringDelta6/NonVacuity.lean

  Explicit `Nonempty` consistency & non-collapse proofs (0 `sorry`, standard Lean axioms only)
  for the core Δ₆ parameterized interfaces:
    1. `ExactPairChain`: `Algebra.DegreePoset` + `Algebra.CodedArith` (`nonempty_degreePoset_and_codedArith`)
    2. `RigidChain`: `Persistence.PublishedComputabilityTheorems` + 1-round extendable `Assignment`
       (`nonempty_publishedComputabilityTheorems`)
    3. `LermanClosedUSL`: Lerman 3-copy closure `Algebra.cl` forms a genuine `USL0`
    4. Unconditional non-collapse theorems for `ForcingBridge.Lemma22Context`
    5. `Lemma22Model`: explicit countable `Op`-degree model (`nonempty_lemma22Context`)

  Note: Consistency models for the Level 2–5 obstruction interfaces (`CofiniteColumns`,
  `PowModFin`, `SqModel`) live in the standalone companion repo `turing-degrees-obstructions`.
-/
import TuringDelta6.Algebra
import TuringDelta6.Persistence
import TuringDelta6.ForcingBridge

namespace TuringDelta6
namespace NonVacuity

open Algebra
open Persistence
open ForcingBridge

/-- Upper semilattice with least element `zero` (local minimal definition for `LermanClosedUSL`). -/
structure USL0 (α : Type) where
  le            : α → α → Prop
  le_refl       : ∀ x, le x x
  le_trans      : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm   : ∀ {x y}, le x y → le y x → x = y
  join          : α → α → α
  le_join_left  : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_lub      : ∀ {x y z}, le x z → le y z → le (join x y) z
  zero          : α
  zero_le       : ∀ x, le zero x


/-! ### 1. Explicit Infinite Model of `Algebra.DegreePoset` + `Algebra.CodedArith` -/

/-- Infinite poset `bot < num 0 < num 1 < ... < {top1, top2} < superTop`
    satisfying Spector's Exact Pair Theorem for EVERY countable ideal! -/
inductive ExactPairChain : Type where
  | bot      : ExactPairChain
  | num      : Nat → ExactPairChain
  | top1     : ExactPairChain
  | top2     : ExactPairChain
  | superTop : ExactPairChain
  deriving DecidableEq

namespace ExactPairChain

def le : ExactPairChain → ExactPairChain → Prop
  | .bot,      _         => True
  | .num _,    .bot      => False
  | .num m,    .num n    => m ≤ n
  | .num _,    .top1     => True
  | .num _,    .top2     => True
  | .num _,    .superTop => True
  | .top1,     .top1     => True
  | .top1,     .superTop => True
  | .top1,     _         => False
  | .top2,     .top2     => True
  | .top2,     .superTop => True
  | .top2,     _         => False
  | .superTop, .superTop => True
  | .superTop, _         => False

def join : ExactPairChain → ExactPairChain → ExactPairChain
  | .bot,      y         => y
  | x,         .bot      => x
  | .num m,    .num n    => .num (max m n)
  | .num _,    .top1     => .top1
  | .num _,    .top2     => .top2
  | .num _,    .superTop => .superTop
  | .top1,     .num _    => .top1
  | .top1,     .top1     => .top1
  | .top1,     .top2     => .superTop
  | .top1,     .superTop => .superTop
  | .top2,     .num _    => .top2
  | .top2,     .top1     => .superTop
  | .top2,     .top2     => .top2
  | .top2,     .superTop => .superTop
  | .superTop, _         => .superTop

theorem le_refl (x : ExactPairChain) : le x x := by
  cases x <;> simp [le]

theorem le_trans {x y z : ExactPairChain} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  exact Nat.le_trans hxy hyz

theorem le_antisymm {x y : ExactPairChain} (hxy : le x y) (hyx : le y x) : x = y := by
  cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  exact Nat.le_antisymm hxy hyx

theorem le_join_left (x y : ExactPairChain) : le x (join x y) := by
  cases x <;> cases y <;> simp [le, join]
  exact Nat.le_max_left _ _

theorem le_join_right (x y : ExactPairChain) : le y (join x y) := by
  cases x <;> cases y <;> simp [le, join]
  exact Nat.le_max_right _ _

theorem join_lub {x y z : ExactPairChain} (hxz : le x z) (hyz : le y z) : le (join x y) z := by
  cases x <;> cases y <;> cases z <;> simp [le, join] at hxz hyz ⊢
  all_goals first | exact hxz | exact hyz | exact Nat.max_le.mpr ⟨hxz, hyz⟩

/-- Every countable ideal in `ExactPairChain` has an exact pair `(u, v)`! -/
theorem spector_exact_pair (I : ExactPairChain → Prop)
    (hDown : ∀ {x y}, le x y → I y → I x)
    (hJoin : ∀ {x y}, I x → I y → I (join x y))
    (hCount : ∃ seq : Nat → ExactPairChain, ∀ x, I x ↔ ∃ k, le x (seq k)) :
    ∃ u v : ExactPairChain, ∀ x, I x ↔ (le x u ∧ le x v) := by
  classical
  by_cases hST : I .superTop
  · refine ⟨.superTop, .superTop, fun x => ⟨fun _ => ?_, fun _ => hDown ?_ hST⟩⟩
    · cases x <;> simp [le]
    · cases x <;> simp [le]
  · by_cases hT1 : I .top1
    · by_cases hT2 : I .top2
      · exfalso
        exact hST (hJoin hT1 hT2)
      · refine ⟨.top1, .top1, fun x => ⟨fun hx => ?_, fun hle => hDown hle.1 hT1⟩⟩
        cases x with
        | bot => exact ⟨trivial, trivial⟩
        | num _ => exact ⟨trivial, trivial⟩
        | top1 => exact ⟨trivial, trivial⟩
        | top2 => exact False.elim (hT2 hx)
        | superTop => exact False.elim (hST hx)
    · by_cases hT2 : I .top2
      · refine ⟨.top2, .top2, fun x => ⟨fun hx => ?_, fun hle => hDown hle.1 hT2⟩⟩
        cases x with
        | bot => exact ⟨trivial, trivial⟩
        | num _ => exact ⟨trivial, trivial⟩
        | top1 => exact False.elim (hT1 hx)
        | top2 => exact ⟨trivial, trivial⟩
        | superTop => exact False.elim (hST hx)
      · -- Neither `top1`, `top2`, nor `superTop` is in `I`.
        by_cases hAllNum : ∀ n : Nat, I (.num n)
        · -- Non-principal ideal `{bot} ∪ {num n}`: exact pair is `(top1, top2)`!
          refine ⟨.top1, .top2, fun x => ?_⟩
          cases x with
          | bot =>
            exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => hDown (show le .bot (.num 0) from trivial) (hAllNum 0)⟩
          | num n =>
            exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => hAllNum n⟩
          | top1 =>
            exact ⟨fun h => False.elim (hT1 h), fun h => False.elim h.2⟩
          | top2 =>
            exact ⟨fun h => False.elim (hT2 h), fun h => False.elim h.1⟩
          | superTop =>
            exact ⟨fun h => False.elim (hST h), fun h => False.elim h.1⟩
        · -- Bounded inside `{bot} ∪ {num k | k < N}`!
          have hNotIn : ∃ n : Nat, ¬ I (.num n) :=
            Classical.byContradiction fun h => hAllNum (fun n => Classical.byContradiction fun hn => h ⟨n, hn⟩)
          rcases hNotIn with ⟨M, hM⟩
          -- Check if any `num n` is in `I`.
          by_cases hAnyNum : ∃ n : Nat, I (.num n)
          · -- Since `I` is downward closed and `¬ I (.num M)`, `I` has a greatest `num k` (`k < M`)!
            have hMaxClean : ∀ B : Nat, (∀ j, B ≤ j → ¬ I (.num j)) → (∃ n, I (.num n)) →
                ∃ k : Nat, I (.num k) ∧ ∀ j, I (.num j) → j ≤ k := by
              intro B
              induction B with
              | zero =>
                intro hUp ⟨n, hIn⟩
                exact False.elim (hUp n (Nat.zero_le n) hIn)
              | succ B ih =>
                intro hUp hEx
                by_cases hB : I (.num B)
                · refine ⟨B, hB, fun j hj => ?_⟩
                  apply Classical.byContradiction
                  intro hgt
                  exact hUp j (by omega) hj
                · apply ih _ hEx
                  intro j hj
                  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
                  · exact hB
                  · exact hUp j (by omega)
            have hUpM : ∀ j, M ≤ j → ¬ I (.num j) := fun j hj hIj =>
              hM (hDown (show le (.num M) (.num j) from hj) hIj)
            rcases hMaxClean M hUpM hAnyNum with ⟨k, hkIn, hkMax⟩
            refine ⟨.num k, .num k, fun x => ?_⟩
            cases x with
            | bot =>
              exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => hDown (show le .bot (.num k) from trivial) hkIn⟩
            | num j =>
              exact ⟨fun hj => ⟨hkMax j hj, hkMax j hj⟩, fun h => hDown h.1 hkIn⟩
            | top1 => exact ⟨fun h => False.elim (hT1 h), fun h => False.elim h.1⟩
            | top2 => exact ⟨fun h => False.elim (hT2 h), fun h => False.elim h.1⟩
            | superTop => exact ⟨fun h => False.elim (hST h), fun h => False.elim h.1⟩
          · -- No `num n`, `top1`, `top2`, `superTop` is in `I`; since `seq 0` exists, `I .bot` holds!
            rcases hCount with ⟨seq, hSeq⟩
            have hBotIn : I .bot := (hSeq .bot).mpr ⟨0, by cases seq 0 <;> trivial⟩
            refine ⟨.bot, .bot, fun x => ?_⟩
            cases x with
            | bot => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => hBotIn⟩
            | num n => exact ⟨fun h => False.elim (hAnyNum ⟨n, h⟩), fun h => False.elim h.1⟩
            | top1 => exact ⟨fun h => False.elim (hT1 h), fun h => False.elim h.1⟩
            | top2 => exact ⟨fun h => False.elim (hT2 h), fun h => False.elim h.1⟩
            | superTop => exact ⟨fun h => False.elim (hST h), fun h => False.elim h.1⟩

/-- Concrete `Algebra.DegreePoset ExactPairChain`. -/
def toDegreePoset : DegreePoset ExactPairChain where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  join := join
  le_join_left := le_join_left
  le_join_right := le_join_right
  join_lub := join_lub
  spector_exact_pair := spector_exact_pair

/-- Concrete `Algebra.CodedArith ExactPairChain.toDegreePoset Nat`. -/
def toCodedArith : CodedArith toDegreePoset Nat where
  code := .num
  zero := 0
  succ := Nat.succ
  add := Nat.add
  ltN := (· < ·)
  succ_ne_zero := Nat.succ_ne_zero
  pred_exists x hx := by
    cases x with
    | zero => exact False.elim (hx rfl)
    | succ y => exact ⟨y, rfl⟩
  zero_add := Nat.zero_add
  succ_add := Nat.succ_add
  add_succ := Nat.add_succ
  lt_of_add x d y hd hadd := by
    change x + d = y at hadd
    omega
  U n w := match n with
    | 0     => w = .bot
    | k + 1 => w = .num k
  U_tot n := by
    cases n with
    | zero => exact ⟨.bot, rfl⟩
    | succ k => exact ⟨.num k, rfl⟩
  U_mono k n w1 w2 hlt _ hw2 := by
    cases n with
    | zero => omega
    | succ n' =>
      subst hw2
      change k ≤ n'
      omega
  U_nonmem n w hw := by
    cases n with
    | zero =>
      subst hw
      exact id
    | succ k =>
      subst hw
      change ¬ (k + 1 ≤ k)
      omega
  ind_exact_pair u v h0 hStep n := by
    induction n with
    | zero => exact h0
    | succ k ih => exact hStep k ih

end ExactPairChain

/-- **NON-VACUITY THEOREM 1:** `Algebra.DegreePoset` and `Algebra.CodedArith` are inhabited! -/
theorem nonempty_degreePoset_and_codedArith :
    Nonempty (Σ (D : Type) (P : DegreePoset D), CodedArith P Nat) :=
  ⟨⟨ExactPairChain, ExactPairChain.toDegreePoset, ExactPairChain.toCodedArith⟩⟩

/-! ### 2. Explicit Infinite Rigid Model of `PublishedComputabilityTheorems` + `Assignment` -/

namespace RigidChain

/-- Order on `Option Nat`: `some 0 < some 1 < some 2 < ... < none` (infinite rigid chain!). -/
def le : Option Nat → Option Nat → Prop
  | _,       none   => True
  | none,    some _ => False
  | some m,  some n => m ≤ n

theorem le_refl (x : Option Nat) : le x x := by
  cases x <;> simp [le]

theorem le_trans {x y z : Option Nat} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp [le] at hxy hyz ⊢
  exact Nat.le_trans hxy hyz

theorem le_antisymm {x y : Option Nat} (hxy : le x y) (hyx : le y x) : x = y := by
  cases x <;> cases y <;> simp [le] at hxy hyx ⊢
  exact Nat.le_antisymm hxy hyx

/-- **Rigidity of `Option Nat`:** Every order-automorphism of `(Option Nat, le)` is the identity! -/
theorem aut_eq_id (τ : Option Nat → Option Nat)
    (hSurj : ∀ y, ∃ x, τ x = y)
    (hIso : ∀ x y, le x y ↔ le (τ x) (τ y)) :
    ∀ x, τ x = x := by
  -- First, `τ none = none` (unique top element).
  have hTop : τ none = none := by
    rcases hSurj none with ⟨x, hx⟩
    have hle : le x none := by cases x <;> trivial
    have hle' : le (τ x) (τ none) := (hIso x none).mp hle
    rw [hx] at hle'
    exact (le_antisymm hle' (by cases τ none <;> trivial)).symm
  -- Second, by strong induction on `N`, every `n < N` has `τ (some n) = some n`.
  have hNumBound : ∀ N n, n < N → τ (some n) = some n := by
    intro N
    induction N with
    | zero => intro n hn; omega
    | succ N ih =>
      intro n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
      · exact ih n hlt
      · -- `ih m hmn` holds for all `m < n`!
        cases htn : τ (some n) with
        | none =>
          have hle : le none (some n) := (hIso none (some n)).mpr (by rw [hTop, htn]; trivial)
          exact False.elim hle
        | some k =>
          have hGe : n ≤ k := by
            apply Classical.byContradiction
            intro hltK
            have hkn : k < n := Nat.lt_of_not_le hltK
            have hEq := ih k hkn
            have hle1 : le (τ (some n)) (τ (some k)) := by rw [htn, hEq]; exact Nat.le_refl k
            have hle2 : le (some n) (some k) := (hIso (some n) (some k)).mpr hle1
            change n ≤ k at hle2
            omega
          have hLe : k ≤ n := by
            rcases hSurj (some n) with ⟨x, hx⟩
            cases x with
            | none =>
              rw [hTop] at hx; cases hx
            | some m =>
              have hmn : m ≤ n := by
                have : le (τ (some m)) (τ (some n)) := by rw [hx, htn]; exact hGe
                exact (hIso (some m) (some n)).mpr this
              rcases Nat.eq_or_lt_of_le hmn with rfl | hltM
              · rw [hx] at htn; cases htn; exact Nat.le_refl _
              · have hEq := ih m hltM
                rw [hEq] at hx
                cases hx
                omega
          exact congrArg some (Nat.le_antisymm hLe hGe)
  have hNum : ∀ n, τ (some n) = some n := fun n => hNumBound (n + 1) n (Nat.lt_succ_self n)
  intro x
  cases x with
  | none => exact hTop
  | some n => exact hNum n

/-- Concrete infinite rigid instance of `PublishedComputabilityTheorems (Option Nat)`. -/
def toPublished : PublishedComputabilityTheorems (Option Nat) where
  le := le
  zeroJump := none
  IsCountableIdeal I := ∀ x y, le x y → I y → I x
  IsJumpIdeal J := ∀ x, J x
  jumpIdeal_isIdeal J hJ := ⟨fun _ _ _ _ => hJ _, hJ none⟩
  genJumpIdeal _ _ _ _ := True
  genJumpIdeal_isJump _ _ _ _ _ _ := trivial
  genJumpIdeal_sub_left _ _ _ _ _ := trivial
  genJumpIdeal_sub_right _ _ _ _ _ := trivial
  genJumpIdeal_mem _ _ _ := trivial
  ideal_upper_bound _ _ := ⟨none, fun x _ => by cases x <;> trivial⟩
  seq_upper_bound s := ⟨none, fun n => by cases s n <;> trivial⟩
  ideal_downward _ hI {_ _} hle hy := hI _ _ hle hy
  sw_locality DM I f hDM hI hI0 hMaps hSurj hIso K hK _ _ := by
    have hIall : ∀ x, I x := fun x => hI x none (by cases x <;> trivial) hI0
    refine ⟨fun x _ => hDM x, fun x _ => hK (f x), fun y _ => ?_⟩
    rcases hSurj y (hIall y) with ⟨x, _, hfx⟩
    exact ⟨x, hK x, hfx⟩
  sw_countable_restrictions J0 hJ0 :=
    ⟨none, fun _ x => x, fun J ρ hJ _ _ _ hJsurj hJiso _ _ =>
      ⟨0, fun x _ => aut_eq_id ρ
        (fun y => let ⟨a, _, ha⟩ := hJsurj y (hJ y); ⟨a, ha⟩)
        (fun a b => hJiso a b (hJ a) (hJ b)) x⟩⟩
  sw_persistent_plus_openai_rigidity J0 τ hJ0 hJ0top _ hSurj hIso _ x _ := by
    have hAll : ∀ y, J0 y := fun y => hJ0 y none (by cases y <;> trivial) hJ0top
    exact aut_eq_id τ
      (fun y => let ⟨a, _, ha⟩ := hSurj y (hAll y); ⟨a, ha⟩)
      (fun a b => hIso a b (hAll a) (hAll b)) x

/-- Concrete honest 1-round extendable `Assignment RigidChain.toPublished` (`f = id`). -/
def honestAssignment : Assignment toPublished where
  DM _ := True
  I _ := True
  f x := x
  hDM _ := trivial
  hI _ _ _ _ := trivial
  hf_maps _ _ := trivial
  hf_surj y _ := ⟨y, trivial, rfl⟩
  hf_iso _ _ _ _ := Iff.rfl

theorem honestAssignment_extendable : honestAssignment.IsOneRoundExtendable :=
  fun _ => ⟨honestAssignment, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => rfl⟩, trivial⟩

end RigidChain

/-- **NON-VACUITY THEOREM 2:** `PublishedComputabilityTheorems` and 1-round extendable
    `Assignment` are inhabited on the infinite rigid poset `Option Nat`! -/
theorem nonempty_publishedComputabilityTheorems :
    Nonempty (Σ (D : Type) (T : PublishedComputabilityTheorems D) (A : Assignment T),
      PLift A.IsOneRoundExtendable) :=
  ⟨⟨Option Nat, RigidChain.toPublished, RigidChain.honestAssignment,
    PLift.up RigidChain.honestAssignment_extendable⟩⟩

/-! ### 3. Lerman Closure Operator `Algebra.cl` Forms a Genuine `USL0` -/

/-- Closed subsets under `Algebra.cl R2 R02 R3`. -/
structure LermanClosedUSL {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop) where
  mem : LAtom U Rel2 Rel02 Rel3 → Prop
  closed : ∀ x, cl R2 R02 R3 mem x → mem x

/-- **NON-VACUITY / ALGEBRAIC COMPLETENESS THEOREM 3:**
    For arbitrary relations `(R2, R02, R3)` on any universe `U`, the Lerman closed subsets
    `LermanClosedUSL R2 R02 R3` form a genuine `Level2And3.USL0` with exact bottom `cl ∅`
    and exact join `cl (F ∪ G)`! -/
def lermanClosedUSL_toUSL0 {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop) :
    USL0 (LermanClosedUSL R2 R02 R3) where
  le F G := ∀ x, F.mem x → G.mem x
  le_refl _ _ hx := hx
  le_trans h1 h2 x hx := h2 x (h1 x hx)
  le_antisymm {F G} h1 h2 := by
    cases F with | mk Fm Fc =>
    cases G with | mk Gm Gc =>
    have hEq : Fm = Gm := funext fun x => propext ⟨h1 x, h2 x⟩
    subst hEq
    rfl
  join F G :=
    ⟨cl R2 R02 R3 (fun x => F.mem x ∨ G.mem x),
     fun x hx => (cl_idempotent R2 R02 R3 _ x).mp hx⟩
  le_join_left F G x hx := cl_extensive R2 R02 R3 (fun y => F.mem y ∨ G.mem y) x (Or.inl hx)
  le_join_right F G x hx := cl_extensive R2 R02 R3 (fun y => F.mem y ∨ G.mem y) x (Or.inr hx)
  join_lub {F G H} hFH hGH x hx :=
    H.closed x (cl_monotone R2 R02 R3 (fun y (hy : F.mem y ∨ G.mem y) => Or.elim hy (hFH y) (hGH y)) x hx)
  zero :=
    ⟨cl R2 R02 R3 (fun _ => False),
     fun x hx => (cl_idempotent R2 R02 R3 _ x).mp hx⟩
  zero_le F x hx :=
    F.closed x (cl_monotone R2 R02 R3 (fun _ h => False.elim h) x hx)

/-! ### 4. Structural Non-Collapse Theorems for `Lemma22Context` -/

/--
  **`Lemma22Context` Infinite-Antichain Theorem (Unconditional):**
  In ANY `ctx : Lemma22Context D`, the coded pairs `a_k := c_k ∨ f_k` form an **infinite
  pairwise-incomparable antichain** (`∀ j k, j ≠ k → ¬ ctx.le a_j a_k`).
  In particular, NO finite poset can satisfy `Lemma22Context`!
-/
theorem lemma22Context_infinite_antichain {D : Type} (ctx : Lemma22Context D)
    {j k : Nat} (hjk : j ≠ k) :
    ¬ ctx.le (ctx.join (ctx.deg (ctx.C j)) (ctx.deg (ctx.F j)))
             (ctx.join (ctx.deg (ctx.C k)) (ctx.deg (ctx.F k))) := by
  intro hle
  have hEq := (ctx.step3_antichain_index k j (ctx.deg (ctx.F k)) (ctx.hF_in_I k) hle).1
  exact hjk hEq

/--
  **`Lemma22Context` Non-Distributive Bridge Separation Theorem (Unconditional):**
  In ANY `ctx : Lemma22Context D`, for all `j ≠ k`, the bridge real `p_1 = bridgeReal U C W`
  CANNOT lie above `C j` (`¬ ctx.le (deg (C j)) (deg p_1)`): otherwise `c_j ≤ u_k ∨ p_1`
  would force `c_j ≤ c_k` by `step1_collapse_derived`, and then `c_j ∨ f_j ≤ c_k ∨ f_j`
  contradicts `step3_antichain_index`!
  This proves `c_k ≤ u_k ∨ p_1` MUST arise from genuine non-distributive interaction of
  `u_k` and `p_1` (impossible in any distributive lattice where `c_k` is join-irreducible).
-/
theorem lemma22Context_bridge_not_above_C {D : Type} (ctx : Lemma22Context D) (j : Nat) :
    ¬ ctx.le (ctx.deg (ctx.C j)) (ctx.deg (bridgeReal ctx.U ctx.C ctx.W)) := by
  intro hle
  let k := j + 1
  have hLeJoin : ctx.le (ctx.deg (ctx.C j))
      (ctx.join (ctx.deg (ctx.U k)) (ctx.deg (bridgeReal ctx.U ctx.C ctx.W))) :=
    ctx.le_trans hle (ctx.le_join_right _ _)
  have hCjLeCk : ctx.le (ctx.deg (ctx.C j)) (ctx.deg (ctx.C k)) :=
    step1_collapse_derived ctx k (ctx.deg (ctx.C j)) (ctx.hC_in_IC j) hLeJoin
  have hPairLe : ctx.le (ctx.join (ctx.deg (ctx.C j)) (ctx.deg (ctx.F j)))
      (ctx.join (ctx.deg (ctx.C k)) (ctx.deg (ctx.F j))) :=
    ctx.join_lub
      (ctx.le_trans hCjLeCk (ctx.le_join_left _ _))
      (ctx.le_join_right _ _)
  have hEq := (ctx.step3_antichain_index k j (ctx.deg (ctx.F j)) (ctx.hF_in_I j) hPairLe).1
  omega


/-! ### 7. Explicit `Nonempty (Σ D, Lemma22Context D)` Witness (Countable `Op`-Degree Model) -/

namespace Lemma22Model

/-- Countable term algebra generated by `id`, projections `left`/`right`, `joinReal`,
    `bridgeDecoderFunc k`, and `otpDecoderFunc k`. -/
inductive Op where
  | id     : Op
  | left   : Op → Op
  | right  : Op → Op
  | join   : Op → Op → Op
  | bridge : Nat → Op → Op
  | otp    : Nat → Op → Op

def evalOp : Op → Real → Real
  | .id,         X => X
  | .left t,     X => fun n => evalOp t X (2 * n)
  | .right t,    X => fun n => evalOp t X (2 * n + 1)
  | .join t1 t2, X => joinReal (evalOp t1 X) (evalOp t2 X)
  | .bridge m t, X => fun n =>
      evalOp t X (2 * pair m (encodeStr (prefixOf (fun i => evalOp t X (2 * i)) n)) + 1)
  | .otp m t,    X => fun n => xor (evalOp t X (2 * pair m n)) (evalOp t X (2 * n + 1))

def compOp : Op → Op → Op
  | .id,         t2 => t2
  | .left t1,    t2 => .left (compOp t1 t2)
  | .right t1,   t2 => .right (compOp t1 t2)
  | .join a b,   t2 => .join (compOp a t2) (compOp b t2)
  | .bridge m t, t2 => .bridge m (compOp t t2)
  | .otp m t,    t2 => .otp m (compOp t t2)

theorem evalOp_compOp (t1 t2 : Op) (X : Real) :
    evalOp (compOp t1 t2) X = evalOp t1 (evalOp t2 X) := by
  induction t1 with
  | id => rfl
  | left t ih => funext n; simp [compOp, evalOp, ih]
  | right t ih => funext n; simp [compOp, evalOp, ih]
  | join a b iha ihb => simp [compOp, evalOp, iha, ihb]
  | bridge m t ih => funext n; simp [compOp, evalOp, ih]
  | otp m t ih => funext n; simp [compOp, evalOp, ih]

private theorem encodeStr_ge_length (σ : List Bool) : σ.length ≤ encodeStr σ := by
  induction σ with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    cases b <;> simp [encodeStr] <;> omega

private theorem encodeStr_lt_pow (σ : List Bool) : encodeStr σ + 2 ≤ 2 ^ (σ.length + 1) := by
  induction σ with
  | nil => simp [encodeStr]
  | cons b bs ih =>
    have hpow : 2 ^ (bs.length + 1 + 1) = 2 * 2 ^ (bs.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases b <;> simp only [encodeStr, List.length_cons, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem pair_ge_left (a b : Nat) : a ≤ pair a b := by
  dsimp only [pair]
  have h : a ≤ (a + b) * (a + b + 1) / 2 := by
    have h1 : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
      cases hsum : a + b with
      | zero => omega
      | succ s =>
        have : 2 * (s + 1) ≤ (s + 1) * (s + 2) := by
          have : 2 ≤ s + 2 := by omega
          have := Nat.mul_le_mul_left (s + 1) this
          rw [Nat.mul_comm 2 (s + 1)]
          exact this
        exact this
    omega
  omega

private theorem pair_ge_right (a b : Nat) : b ≤ pair a b := by
  dsimp only [pair]; omega

private theorem pair_mono_right (a : Nat) {b1 b2 : Nat} (h : b1 ≤ b2) :
    pair a b1 ≤ pair a b2 := by
  dsimp only [pair]
  have h1 : a + b1 ≤ a + b2 := by omega
  have h2 : (a + b1) * (a + b1 + 1) ≤ (a + b2) * (a + b2 + 1) :=
    Nat.mul_le_mul h1 (by omega)
  omega

private theorem findDiag_props (n : Nat) : ∀ k : Nat,
    findDiag n k * (findDiag n k + 1) / 2 ≤ n ∧
    (n < (k + 1) * (k + 2) / 2 → n < (findDiag n k + 1) * (findDiag n k + 2) / 2) := by
  intro k
  induction k with
  | zero =>
    simp only [findDiag]
    exact ⟨Nat.zero_le n, fun h => h⟩
  | succ k ih =>
    simp only [findDiag]
    by_cases hle : (k + 1) * (k + 2) / 2 ≤ n
    · simp only [hle, ↓reduceIte]
      exact ⟨trivial, fun h => h⟩
    · simp only [hle, ↓reduceIte]
      have hlt : n < (k + 1) * (k + 2) / 2 := Nat.lt_of_not_le hle
      exact ⟨ih.1, fun _ => ih.2 hlt⟩

private theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  have hltN : n < (n + 1) * (n + 2) / 2 := by
    have : 2 * n + 2 ≤ (n + 1) * (n + 2) := by
      have h1 : (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
      omega
    omega
  have hp := findDiag_props n n
  let d := findDiag n n
  have hlo : d * (d + 1) / 2 ≤ n := hp.1
  have hhi : n < (d + 1) * (d + 2) / 2 := hp.2 hltN
  have hstep : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
    have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by
      have : (d + 1) * (d + 2) = (d + 1) * d + (d + 1) * 2 := Nat.mul_add (d + 1) d 2
      rw [this, Nat.mul_comm (d + 1) d, Nat.mul_comm (d + 1) 2]
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]
  have hb : n - d * (d + 1) / 2 ≤ d := by omega
  have hsum : d - (n - d * (d + 1) / 2) + (n - d * (d + 1) / 2) = d := by omega
  simp only [unpair, pair]
  grind

private theorem unpair_le_left (n : Nat) : (unpair n).1 ≤ n := by
  have h := pair_unpair n
  have hge := pair_ge_left (unpair n).1 (unpair n).2
  omega

private theorem unpair_le_right (n : Nat) : (unpair n).2 ≤ n := by
  have h := pair_unpair n
  have hge := pair_ge_right (unpair n).1 (unpair n).2
  omega

private theorem encodeStr_decodeStr (e : Nat) : encodeStr (decodeStr e) = e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp [decodeStr, encodeStr]
    | succ n =>
      rw [decodeStr]
      have hlt : n / 2 < n + 1 := by omega
      by_cases hev : n % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, encodeStr, Bool.false_eq_true, ih (n / 2) hlt]
        omega
      · have hodd : (n % 2 == 0) = false := by
          cases h : (n % 2 == 0) with
          | false => rfl
          | true => exact False.elim (hev (eq_of_beq h))
        simp only [hodd, Bool.false_eq_true, ↓reduceIte, encodeStr, ih (n / 2) hlt]
        omega

private theorem decodeStr_length_le (e : Nat) : (decodeStr e).length ≤ e := by
  have h1 := encodeStr_ge_length (decodeStr e)
  rw [encodeStr_decodeStr] at h1
  exact h1

/-- Explicit finite-use upper bound `useOpUp t N` for `evalOp t X n` (`n ≤ N`). -/
def useOpUp : Op → Nat → Nat
  | .id,         N => N + 1
  | .left t,     N => useOpUp t (2 * N)
  | .right t,    N => useOpUp t (2 * N + 1)
  | .join t1 t2, N => max (useOpUp t1 N) (useOpUp t2 N)
  | .bridge m t, N => max (useOpUp t (2 * N)) (useOpUp t (2 * pair m (2 ^ (N + 1)) + 1))
  | .otp m t,    N => max (useOpUp t (2 * pair m N)) (useOpUp t (2 * N + 1))

private theorem prefixOf_congr {X1 X2 : Real} {n : Nat}
    (h : ∀ i, i < n → X1 i = X2 i) : prefixOf X1 n = prefixOf X2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prefixOf]
    rw [ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

private theorem evalOp_congr (t : Op) : ∀ (N : Nat) (X1 X2 : Real),
    (∀ z, z < useOpUp t N → X1 z = X2 z) →
    ∀ n, n ≤ N → evalOp t X1 n = evalOp t X2 n := by
  induction t with
  | id =>
    intro N X1 X2 hAgree n hn
    exact hAgree n (by simp [useOpUp]; omega)
  | left t ih =>
    intro N X1 X2 hAgree n hn
    exact ih (2 * N) X1 X2 hAgree (2 * n) (by omega)
  | right t ih =>
    intro N X1 X2 hAgree n hn
    exact ih (2 * N + 1) X1 X2 hAgree (2 * n + 1) (by omega)
  | join t1 t2 ih1 ih2 =>
    intro N X1 X2 hAgree n hn
    simp only [evalOp, joinReal]
    by_cases hev : n % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte]
      exact ih1 N X1 X2 (fun z hz => hAgree z (Nat.lt_of_lt_of_le hz (Nat.le_max_left _ _))) (n / 2) (by omega)
    · have hne : (n % 2 == 0) = false := by
        cases h : (n % 2 == 0) with
        | false => rfl
        | true => exact False.elim (hev (eq_of_beq h))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih2 N X1 X2 (fun z hz => hAgree z (Nat.lt_of_lt_of_le hz (Nat.le_max_right _ _))) (n / 2) (by omega)
  | bridge m t ih =>
    intro N X1 X2 hAgree n hn
    simp only [evalOp]
    have hPref : prefixOf (fun i => evalOp t X1 (2 * i)) n =
                 prefixOf (fun i => evalOp t X2 (2 * i)) n := by
      apply prefixOf_congr
      intro i hi
      exact ih (2 * N) X1 X2 (fun z hz => hAgree z (Nat.lt_of_lt_of_le hz (Nat.le_max_left _ _))) (2 * i) (by omega)
    rw [hPref]
    have hPowMono : 2 ^ (n + 1) ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hEncLe : encodeStr (prefixOf (fun i => evalOp t X2 (2 * i)) n) ≤ 2 ^ (N + 1) := by
      have h1 := encodeStr_lt_pow (prefixOf (fun i => evalOp t X2 (2 * i)) n)
      rw [prefixOf_length] at h1
      omega
    have hPairLe : pair m (encodeStr (prefixOf (fun i => evalOp t X2 (2 * i)) n)) ≤ pair m (2 ^ (N + 1)) :=
      pair_mono_right m hEncLe
    exact ih (2 * pair m (2 ^ (N + 1)) + 1) X1 X2
      (fun z hz => hAgree z (Nat.lt_of_lt_of_le hz (Nat.le_max_right _ _)))
      (2 * pair m (encodeStr (prefixOf (fun i => evalOp t X2 (2 * i)) n)) + 1) (by omega)
  | otp m t ih =>
    intro N X1 X2 hAgree n hn
    simp only [evalOp]
    have h1 := ih (2 * pair m N) X1 X2
      (fun z hz => hAgree z (Nat.lt_of_lt_of_le hz (Nat.le_max_left _ _)))
      (2 * pair m n) (by have := pair_mono_right m hn; omega)
    have h2 := ih (2 * N + 1) X1 X2
      (fun z hz => hAgree z (Nat.lt_of_lt_of_le hz (Nat.le_max_right _ _)))
      (2 * n + 1) (by omega)
    rw [h1, h2]

/-- Surjective enumeration `decodeOp : Nat → Op` with inverse `encodeOp : Op → Nat`! -/
def decodeOp : Nat → Op
  | 0     => .id
  | n + 1 =>
    let q := n / 5
    have hq : q < n + 1 := by omega
    have h1 : (unpair q).1 < n + 1 := Nat.lt_of_le_of_lt (unpair_le_left q) hq
    have h2 : (unpair q).2 < n + 1 := Nat.lt_of_le_of_lt (unpair_le_right q) hq
    match n % 5 with
    | 0 => .left (decodeOp q)
    | 1 => .right (decodeOp q)
    | 2 => .join (decodeOp (unpair q).1) (decodeOp (unpair q).2)
    | 3 => .bridge (unpair q).1 (decodeOp (unpair q).2)
    | _ => .otp (unpair q).1 (decodeOp (unpair q).2)
termination_by n => n

def encodeOp : Op → Nat
  | .id         => 0
  | .left t     => 5 * encodeOp t + 1
  | .right t    => 5 * encodeOp t + 2
  | .join a b   => 5 * pair (encodeOp a) (encodeOp b) + 3
  | .bridge m t => 5 * pair m (encodeOp t) + 4
  | .otp m t    => 5 * pair m (encodeOp t) + 5

theorem decodeOp_encodeOp (t : Op) : decodeOp (encodeOp t) = t := by
  induction t with
  | id => simp [encodeOp, decodeOp]
  | left t ih =>
    have hq : (5 * encodeOp t) / 5 = encodeOp t := by omega
    have hm : (5 * encodeOp t) % 5 = 0 := by omega
    change decodeOp (5 * encodeOp t + 1) = .left t
    rw [decodeOp]; simp [hq, hm, ih]
  | right t ih =>
    have hq : (5 * encodeOp t + 1) / 5 = encodeOp t := by omega
    have hm : (5 * encodeOp t + 1) % 5 = 1 := by omega
    change decodeOp ((5 * encodeOp t + 1) + 1) = .right t
    rw [decodeOp]; simp [hq, hm, ih]
  | join a b iha ihb =>
    have hq : (5 * pair (encodeOp a) (encodeOp b) + 2) / 5 = pair (encodeOp a) (encodeOp b) := by omega
    have hm : (5 * pair (encodeOp a) (encodeOp b) + 2) % 5 = 2 := by omega
    change decodeOp ((5 * pair (encodeOp a) (encodeOp b) + 2) + 1) = .join a b
    rw [decodeOp]; simp [hq, hm, unpair_pair, iha, ihb]
  | bridge m t ih =>
    have hq : (5 * pair m (encodeOp t) + 3) / 5 = pair m (encodeOp t) := by omega
    have hm : (5 * pair m (encodeOp t) + 3) % 5 = 3 := by omega
    change decodeOp ((5 * pair m (encodeOp t) + 3) + 1) = .bridge m t
    rw [decodeOp]; simp [hq, hm, unpair_pair, ih]
  | otp m t ih =>
    have hq : (5 * pair m (encodeOp t) + 4) / 5 = pair m (encodeOp t) := by omega
    have hm : (5 * pair m (encodeOp t) + 4) % 5 = 4 := by omega
    change decodeOp ((5 * pair m (encodeOp t) + 4) + 1) = .otp m t
    rw [decodeOp]; simp [hq, hm, unpair_pair, ih]

/-- Finite-stage state for the diagonal construction of `(U, C, F, W)`! -/
structure StageState where
  B : Nat
  U : Nat → Real
  C : Nat → Real
  F : Nat → Real
  W : Real
  hU : ∀ i n, ¬ (i < B ∧ n < B) → U i n = false
  hC : ∀ i n, ¬ (i < B ∧ n < B) → C i n = false
  hF : ∀ i n, ¬ (i < B ∧ n < B) → F i n = false
  hW : ∀ x, ¬ (x < B) → W x = false

def initState : StageState where
  B := 0
  U _ _ := false
  C _ _ := false
  F _ _ := false
  W _ := false
  hU _ _ _ := rfl
  hC _ _ _ := rfl
  hF _ _ _ := rfl
  hW _ _ := rfl

def ExtendsState (s0 s1 : StageState) : Prop :=
  s0.B ≤ s1.B ∧
  (∀ i n, i < s0.B → n < s0.B → s1.U i n = s0.U i n ∧ s1.C i n = s0.C i n ∧ s1.F i n = s0.F i n) ∧
  (∀ x, x < s0.B → s1.W x = s0.W x)

private theorem extendsState_refl (s : StageState) : ExtendsState s s :=
  ⟨Nat.le_refl _, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

private theorem extendsState_trans {s0 s1 s2 : StageState}
    (h1 : ExtendsState s0 s1) (h2 : ExtendsState s1 s2) : ExtendsState s0 s2 :=
  ⟨Nat.le_trans h1.1 h2.1,
   fun i n hi hn => by
     have a := h1.2.1 i n hi hn
     have b := h2.2.1 i n (Nat.lt_of_lt_of_le hi h1.1) (Nat.lt_of_lt_of_le hn h1.1)
     exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩,
   fun x hx => (h2.2.2 x (Nat.lt_of_lt_of_le hx h1.1)).trans (h1.2.2 x hx)⟩

/-- Helper: bump `B` upward without changing any bit. -/
def bumpState (st : StageState) (B0 : Nat) : StageState where
  B := max st.B B0
  U := st.U
  C := st.C
  F := st.F
  W := st.W
  hU i n h := st.hU i n (fun ⟨h1, h2⟩ => h ⟨Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _),
                                            Nat.lt_of_lt_of_le h2 (Nat.le_max_left _ _)⟩)
  hC i n h := st.hC i n (fun ⟨h1, h2⟩ => h ⟨Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _),
                                            Nat.lt_of_lt_of_le h2 (Nat.le_max_left _ _)⟩)
  hF i n h := st.hF i n (fun ⟨h1, h2⟩ => h ⟨Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _),
                                            Nat.lt_of_lt_of_le h2 (Nat.le_max_left _ _)⟩)
  hW x h := st.hW x (fun h1 => h (Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _)))

/-- Step 1 diagonalization (`C j ≠ evalOp t (joinReal (U k) (bridgeReal U C W))` for `j ≠ k`)
    via the 3-case 1-bit extension trick! -/
def diagStep1 (st0 : StageState) (t : Op) (j k : Nat) : StageState :=
  if _hjk : j = k then bumpState st0 (st0.B + 1)
  else
    let st := bumpState st0 (max j k + 1)
    let B0 := st.B
    let m := B0 + 1
    let σ0 := prefixOf (st.U j) m
    let x0 := pair j (encodeStr σ0)
    let P0 := bridgeReal st.U st.C st.W
    let Pflip : Real := fun z => if z == x0 then true else P0 z
    let b0 := evalOp t (joinReal (st.U k) P0) m
    let b1 := evalOp t (joinReal (st.U k) Pflip) m
    let Bnext := max (max (m + 1) (x0 + 1)) (useOpUp t m)
    if b0 then
      { B := Bnext, U := st.U, C := st.C, F := st.F, W := st.W,
        hU := fun i n h => st.hU i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hC := fun i n h => st.hC i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hF := fun i n h => st.hF i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hW := fun x h => st.hW x (fun h1 => h (by omega)) }
    else if !b1 then
      { B := Bnext,
        U := st.U,
        C := fun i n => if i == j && n == m then true else st.C i n,
        F := st.F,
        W := st.W,
        hU := fun i n h => st.hU i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hC := fun i n h => by
          by_cases heq : i = j ∧ n = m
          · exfalso; apply h; refine ⟨?_, ?_⟩
            · have : j < B0 := by dsimp only [B0, st, bumpState]; omega
              omega
            · omega
          · have hcond : (i == j && n == m) = false := by
              cases h1 : (i == j) <;> cases h2 : (n == m) <;> simp_all
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact st.hC i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hF := fun i n h => st.hF i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hW := fun x h => st.hW x (fun h1 => h (by omega)) }
    else
      { B := Bnext,
        U := fun i n => if i == j && n == B0 then true else st.U i n,
        C := st.C,
        F := st.F,
        W := fun z => if z == x0 then true else st.W z,
        hU := fun i n h => by
          by_cases heq : i = j ∧ n = B0
          · exfalso; apply h; refine ⟨?_, ?_⟩
            · have : j < B0 := by dsimp only [B0, st, bumpState]; omega
              omega
            · omega
          · have hcond : (i == j && n == B0) = false := by
              cases h1 : (i == j) <;> cases h2 : (n == B0) <;> simp_all
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact st.hU i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hC := fun i n h => st.hC i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hF := fun i n h => st.hF i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
        hW := fun z h => by
          by_cases heq : z = x0
          · exfalso; apply h; omega
          · have hcond : (z == x0) = false := by
              cases h1 : (z == x0) <;> simp_all
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact st.hW z (fun h1 => h (by omega)) }

/-- Step 2 diagonalization (`F j ≠ evalOp t (joinReal (otpReal C F) (C k))` for `j ≠ k`),
    preserving `otpReal C F` bit-for-bit! -/
def diagStep2 (st0 : StageState) (t : Op) (j k : Nat) : StageState :=
  if _hjk : j = k then bumpState st0 (st0.B + 1)
  else
    let st := bumpState st0 (max j k + 1)
    let m := st.B
    let b := evalOp t (joinReal (otpReal st.C st.F) (st.C k)) m
    let Bnext := max (m + 1) (useOpUp t m)
    { B := Bnext,
      U := st.U,
      C := fun i n => if i == j && n == m then !b else st.C i n,
      F := fun i n => if i == j && n == m then !b else st.F i n,
      W := st.W,
      hU := fun i n h => st.hU i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hC := fun i n h => by
        by_cases heq : i = j ∧ n = m
        · exfalso; apply h; refine ⟨?_, ?_⟩
          · have : j < m := by dsimp only [m, st, bumpState]; omega
            omega
          · omega
        · have hcond : (i == j && n == m) = false := by
            cases h1 : (i == j) <;> cases h2 : (n == m) <;> simp_all
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact st.hC i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hF := fun i n h => by
        by_cases heq : i = j ∧ n = m
        · exfalso; apply h; refine ⟨?_, ?_⟩
          · have : j < m := by dsimp only [m, st, bumpState]; omega
            omega
          · omega
        · have hcond : (i == j && n == m) = false := by
            cases h1 : (i == j) <;> cases h2 : (n == m) <;> simp_all
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact st.hF i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hW := fun x h => st.hW x (fun h1 => h (by omega)) }

/-- Step 3a diagonalization (`C j ≠ evalOp t (joinReal (C k) (F r))` for `j ≠ k`). -/
def diagStep3a (st0 : StageState) (t : Op) (j k r : Nat) : StageState :=
  if _hjk : j = k then bumpState st0 (st0.B + 1)
  else
    let st := bumpState st0 (max j (max k r) + 1)
    let m := st.B
    let b := evalOp t (joinReal (st.C k) (st.F r)) m
    let Bnext := max (m + 1) (useOpUp t m)
    { B := Bnext,
      U := st.U,
      C := fun i n => if i == j && n == m then !b else st.C i n,
      F := st.F,
      W := st.W,
      hU := fun i n h => st.hU i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hC := fun i n h => by
        by_cases heq : i = j ∧ n = m
        · exfalso; apply h; refine ⟨?_, ?_⟩
          · have : j < m := by dsimp only [m, st, bumpState]; omega
            omega
          · omega
        · have hcond : (i == j && n == m) = false := by
            cases h1 : (i == j) <;> cases h2 : (n == m) <;> simp_all
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact st.hC i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hF := fun i n h => st.hF i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hW := fun x h => st.hW x (fun h1 => h (by omega)) }

/-- Step 3b diagonalization (`F k ≠ evalOp t (joinReal (C k) (F r))` for `k ≠ r`). -/
def diagStep3b (st0 : StageState) (t : Op) (k r : Nat) : StageState :=
  if _hkr : k = r then bumpState st0 (st0.B + 1)
  else
    let st := bumpState st0 (max k r + 1)
    let m := st.B
    let b := evalOp t (joinReal (st.C k) (st.F r)) m
    let Bnext := max (m + 1) (useOpUp t m)
    { B := Bnext,
      U := st.U,
      C := st.C,
      F := fun i n => if i == k && n == m then !b else st.F i n,
      W := st.W,
      hU := fun i n h => st.hU i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hC := fun i n h => st.hC i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hF := fun i n h => by
        by_cases heq : i = k ∧ n = m
        · exfalso; apply h; refine ⟨?_, ?_⟩
          · have : k < m := by dsimp only [m, st, bumpState]; omega
            omega
          · omega
        · have hcond : (i == k && n == m) = false := by
            cases h1 : (i == k) <;> cases h2 : (n == m) <;> simp_all
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact st.hF i n (fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩),
      hW := fun x h => st.hW x (fun h1 => h (by omega)) }

/-- Master stage transition unpacking `s` into `(tag, t, j, k, r)`. -/
def stageStep (s : Nat) (st : StageState) : StageState :=
  let tag := s % 4
  let q   := s / 4
  let t   := decodeOp (unpair q).1
  let p1  := unpair (unpair q).2
  let j   := p1.1
  let p2  := unpair p1.2
  let k   := p2.1
  let r   := p2.2
  match tag with
  | 0 => diagStep1 st t j k
  | 1 => diagStep2 st t j k
  | 2 => diagStep3a st t j k r
  | _ => diagStep3b st t k r

def stageOf : Nat → StageState
  | 0     => initState
  | s + 1 => stageStep s (stageOf s)

private theorem diagStep1_extends (st0 : StageState) (t : Op) (j k : Nat) :
    ExtendsState st0 (diagStep1 st0 t j k) ∧ st0.B + 1 ≤ (diagStep1 st0 t j k).B := by
  dsimp only [diagStep1]
  split
  · refine ⟨⟨Nat.le_max_left _ _, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
  · rename_i hne
    have hxGe : max st0.B (max j k + 1) + 1 ≤ pair j (encodeStr (prefixOf (st0.U j) (max st0.B (max j k + 1) + 1))) := by
      have h1 := encodeStr_ge_length (prefixOf (st0.U j) (max st0.B (max j k + 1) + 1))
      rw [prefixOf_length] at h1
      have h2 := pair_ge_right j (encodeStr (prefixOf (st0.U j) (max st0.B (max j k + 1) + 1)))
      omega
    split
    · refine ⟨⟨by dsimp only [bumpState]; omega, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩,
              by dsimp only [bumpState]; omega⟩
    · split
      · refine ⟨⟨by dsimp only [bumpState]; omega, fun i n hi hn => ?_, fun _ _ => rfl⟩,
                by dsimp only [bumpState]; omega⟩
        have hnm : n ≠ max st0.B (max j k + 1) + 1 := by omega
        have hcond : (i == j && n == max st0.B (max j k + 1) + 1) = false := by
          cases h1 : (i == j) <;> cases h2 : (n == max st0.B (max j k + 1) + 1) <;> simp_all
        simp [bumpState, hcond]
      · refine ⟨⟨by dsimp only [bumpState]; omega, fun i n hi hn => ?_, fun x hx => ?_⟩,
                by dsimp only [bumpState]; omega⟩
        · have hnm : n ≠ max st0.B (max j k + 1) := by omega
          have hcond : (i == j && n == max st0.B (max j k + 1)) = false := by
            cases h1 : (i == j) <;> cases h2 : (n == max st0.B (max j k + 1)) <;> simp_all
          simp [bumpState, hcond]
        · have hneX : x ≠ pair j (encodeStr (prefixOf (st0.U j) (max st0.B (max j k + 1) + 1))) := by omega
          have hcond : (x == pair j (encodeStr (prefixOf (st0.U j) (max st0.B (max j k + 1) + 1)))) = false := by
            cases h1 : (x == pair j (encodeStr (prefixOf (st0.U j) (max st0.B (max j k + 1) + 1)))) <;> simp_all
          simp [bumpState, hcond]

private theorem diagStep2_extends (st0 : StageState) (t : Op) (j k : Nat) :
    ExtendsState st0 (diagStep2 st0 t j k) ∧ st0.B + 1 ≤ (diagStep2 st0 t j k).B := by
  dsimp only [diagStep2]
  split
  · refine ⟨⟨Nat.le_max_left _ _, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
  · refine ⟨⟨by dsimp only [bumpState]; omega, fun i n hi hn => ?_, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
    have hnm : n ≠ max st0.B (max j k + 1) := by omega
    have hcond : (i == j && n == max st0.B (max j k + 1)) = false := by
      cases h1 : (i == j) <;> cases h2 : (n == max st0.B (max j k + 1)) <;> simp_all
    simp [bumpState, hcond]

private theorem diagStep3a_extends (st0 : StageState) (t : Op) (j k r : Nat) :
    ExtendsState st0 (diagStep3a st0 t j k r) ∧ st0.B + 1 ≤ (diagStep3a st0 t j k r).B := by
  dsimp only [diagStep3a]
  split
  · refine ⟨⟨Nat.le_max_left _ _, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
  · refine ⟨⟨by dsimp only [bumpState]; omega, fun i n hi hn => ?_, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
    have hnm : n ≠ max st0.B (max j (max k r) + 1) := by omega
    have hcond : (i == j && n == max st0.B (max j (max k r) + 1)) = false := by
      cases h1 : (i == j) <;> cases h2 : (n == max st0.B (max j (max k r) + 1)) <;> simp_all
    simp [bumpState, hcond]

private theorem diagStep3b_extends (st0 : StageState) (t : Op) (k r : Nat) :
    ExtendsState st0 (diagStep3b st0 t k r) ∧ st0.B + 1 ≤ (diagStep3b st0 t k r).B := by
  dsimp only [diagStep3b]
  split
  · refine ⟨⟨Nat.le_max_left _ _, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
  · refine ⟨⟨by dsimp only [bumpState]; omega, fun i n hi hn => ?_, fun _ _ => rfl⟩,
            by dsimp only [bumpState]; omega⟩
    have hnm : n ≠ max st0.B (max k r + 1) := by omega
    have hcond : (i == k && n == max st0.B (max k r + 1)) = false := by
      cases h1 : (i == k) <;> cases h2 : (n == max st0.B (max k r + 1)) <;> simp_all
    simp [bumpState, hcond]

private theorem stageStep_extends (s : Nat) (st : StageState) :
    ExtendsState st (stageStep s st) ∧ st.B + 1 ≤ (stageStep s st).B := by
  dsimp only [stageStep]
  split
  · exact diagStep1_extends st _ _ _
  · exact diagStep2_extends st _ _ _
  · exact diagStep3a_extends st _ _ _ _
  · exact diagStep3b_extends st _ _ _

private theorem stageOf_extends {s1 s2 : Nat} (h : s1 ≤ s2) :
    ExtendsState (stageOf s1) (stageOf s2) := by
  induction s2 with
  | zero =>
    have : s1 = 0 := Nat.eq_zero_of_le_zero h
    subst this; exact extendsState_refl _
  | succ s2 ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact extendsState_refl _
    · exact extendsState_trans (ih (Nat.le_of_lt_succ hlt)) (stageStep_extends s2 (stageOf s2)).1

private theorem stageOf_B_ge (s : Nat) : s ≤ (stageOf s).B := by
  induction s with
  | zero => exact Nat.le_refl 0
  | succ s ih =>
    have h := (stageStep_extends s (stageOf s)).2
    change (stageOf s).B + 1 ≤ (stageOf (s + 1)).B at h
    omega

/-- Limit reals `(U_lim, C_lim, F_lim, W_lim)`! -/
def U_lim (i n : Nat) : Bool := (stageOf (max i n + 1)).U i n
def C_lim (i n : Nat) : Bool := (stageOf (max i n + 1)).C i n
def F_lim (i n : Nat) : Bool := (stageOf (max i n + 1)).F i n
def W_lim (x : Nat)   : Bool := (stageOf (x + 1)).W x

private theorem lim_agrees_stage (s : Nat) :
    (∀ i n, i < (stageOf s).B → n < (stageOf s).B →
      U_lim i n = (stageOf s).U i n ∧
      C_lim i n = (stageOf s).C i n ∧
      F_lim i n = (stageOf s).F i n) ∧
    (∀ x, x < (stageOf s).B → W_lim x = (stageOf s).W x) := by
  constructor
  · intro i n hi hn
    let t := max i n + 1
    have htB : i < (stageOf t).B ∧ n < (stageOf t).B := by
      have hge := stageOf_B_ge t; omega
    rcases Nat.le_total s t with hst | hts
    · exact (stageOf_extends hst).2.1 i n hi hn
    · have h := (stageOf_extends hts).2.1 i n htB.1 htB.2
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · intro x hx
    let t := x + 1
    have htB : x < (stageOf t).B := by have := stageOf_B_ge t; omega
    rcases Nat.le_total s t with hst | hts
    · exact (stageOf_extends hst).2.2 x hx
    · exact ((stageOf_extends hts).2.2 x htB).symm

private theorem bridgeReal_congr_lt {U1 U2 C1 C2 : Nat → Real} {W1 W2 : Real} {N : Nat}
    (hU : ∀ i n, i < N → n < N → U1 i n = U2 i n)
    (hC : ∀ i n, i < N → n < N → C1 i n = C2 i n)
    (hW : ∀ x, x < N → W1 x = W2 x) :
    ∀ x, x < N → bridgeReal U1 C1 W1 x = bridgeReal U2 C2 W2 x := by
  intro x hx
  simp only [bridgeReal]
  have hi : (unpair x).1 < N := Nat.lt_of_le_of_lt (unpair_le_left x) hx
  have he : (unpair x).2 < N := Nat.lt_of_le_of_lt (unpair_le_right x) hx
  have hlen : (decodeStr (unpair x).2).length < N := Nat.lt_of_le_of_lt (decodeStr_length_le _) he
  have hPref : prefixOf (U1 (unpair x).1) (decodeStr (unpair x).2).length =
               prefixOf (U2 (unpair x).1) (decodeStr (unpair x).2).length :=
    prefixOf_congr fun k hk => hU (unpair x).1 k hi (Nat.lt_trans hk hlen)
  simp only [isPrefixOf, hPref, hC (unpair x).1 (decodeStr (unpair x).2).length hi hlen, hW x hx]
  rfl

private theorem otpReal_congr_lt {C1 C2 F1 F2 : Nat → Real} {N : Nat}
    (hC : ∀ i n, i < N → n < N → C1 i n = C2 i n)
    (hF : ∀ i n, i < N → n < N → F1 i n = F2 i n) :
    ∀ x, x < N → otpReal C1 F1 x = otpReal C2 F2 x := by
  intro x hx
  simp only [otpReal]
  have hi : (unpair x).1 < N := Nat.lt_of_le_of_lt (unpair_le_left x) hx
  have hn : (unpair x).2 < N := Nat.lt_of_le_of_lt (unpair_le_right x) hx
  rw [hC _ _ hi hn, hF _ _ hi hn]

private theorem joinReal_congr_lt {A1 A2 B1 B2 : Real} {N : Nat}
    (hA : ∀ n, n < N → A1 n = A2 n) (hB : ∀ n, n < N → B1 n = B2 n) :
    ∀ z, z < N → joinReal A1 B1 z = joinReal A2 B2 z := by
  intro z hz
  simp only [joinReal]
  grind

/-- Core diagonalization correctness for `diagStep1`! -/
private theorem diagStep1_diag (st0 : StageState) (t : Op) (j k : Nat) (hjk : j ≠ k) :
    let st1 := diagStep1 st0 t j k
    let m := max st0.B (max j k + 1) + 1
    j < st1.B ∧ k < st1.B ∧ m < st1.B ∧ useOpUp t m ≤ st1.B ∧
    st1.C j m ≠ evalOp t (joinReal (st1.U k) (bridgeReal st1.U st1.C st1.W)) m := by
  dsimp only [diagStep1]
  rw [dite_eq_right hjk]
  let st := bumpState st0 (max j k + 1)
  let B0 := st.B
  let m := B0 + 1
  let σ0 := prefixOf (st.U j) m
  let x0 := pair j (encodeStr σ0)
  let P0 := bridgeReal st.U st.C st.W
  let Pflip : Real := fun z => if z == x0 then true else P0 z
  let b0 := evalOp t (joinReal (st.U k) P0) m
  let b1 := evalOp t (joinReal (st.U k) Pflip) m
  have hB0 : B0 = max st0.B (max j k + 1) := rfl
  have hjm : j < B0 := by omega
  have hkm : k < B0 := by omega
  have hx0Ge : m ≤ x0 := by
    have h1 := encodeStr_ge_length σ0
    rw [prefixOf_length] at h1
    exact Nat.le_trans h1 (pair_ge_right j (encodeStr σ0))
  have hStCjm : st.C j m = false := st.hC j m (by omega)
  have hP0x0 : P0 x0 = false := by
    dsimp only [P0, x0]
    rw [bridgeReal, unpair_pair, decodeStr_encodeStr]
    have hlen : σ0.length = m := prefixOf_length _ _
    split
    · rw [hlen]; exact hStCjm
    · exact st.hW (pair j (encodeStr σ0)) (by omega)
  cases hb0 : evalOp t (joinReal (st.U k) P0) m with
  | true =>
    simp only [↓reduceIte]
    refine ⟨by dsimp only [bumpState]; omega, by dsimp only [bumpState]; omega,
            by dsimp only [bumpState]; omega, by dsimp only [bumpState]; omega, ?_⟩
    change st.C j m ≠ evalOp t (joinReal (st.U k) P0) m
    rw [hStCjm, hb0]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb1 : evalOp t (joinReal (st.U k) Pflip) m with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨by dsimp only [bumpState]; omega, by dsimp only [bumpState]; omega,
              by dsimp only [bumpState]; omega, by dsimp only [bumpState]; omega, ?_⟩
      let C' : Nat → Real := fun i n => if i == j && n == m then true else st.C i n
      have hBrEq : bridgeReal st.U C' st.W = Pflip := by
        funext z
        dsimp only [Pflip]
        by_cases hz : z = x0
        · subst hz
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [x0]
          rw [bridgeReal_on_branch]
          simp [C']
        · have hbeq : (z == x0) = false := by cases h : (z == x0) <;> simp_all
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, P0, bridgeReal]
          split
          · rename_i hpre
            have hσEq : decodeStr (unpair z).2 = prefixOf (st.U (unpair z).1) (decodeStr (unpair z).2).length :=
              (isPrefixOf_true_iff _ _).mp hpre
            have hNotJM : ¬ ((unpair z).1 = j ∧ (decodeStr (unpair z).2).length = m) := by
              rintro ⟨hi, hlen⟩
              apply hz
              have hEqσ : decodeStr (unpair z).2 = σ0 := by
                rw [hσEq, hi, hlen]
              have hEnc : (unpair z).2 = encodeStr σ0 := by
                rw [← encodeStr_decodeStr (unpair z).2, hEqσ]
              rw [← pair_unpair z, hi, hEnc]
            have hcond : ((unpair z).1 == j && (decodeStr (unpair z).2).length == m) = false := by
              cases h1 : ((unpair z).1 == j) with
              | false => rfl
              | true =>
                cases h2 : ((decodeStr (unpair z).2).length == m) with
                | false => rfl
                | true => exact False.elim (hNotJM ⟨eq_of_beq h1, eq_of_beq h2⟩)
            simp only [C', hcond, Bool.false_eq_true, ↓reduceIte]
          · rfl
      change C' j m ≠ evalOp t (joinReal (st.U k) (bridgeReal st.U C' st.W)) m
      rw [hBrEq]
      have hC'jm : C' j m = true := by simp [C']
      rw [hC'jm]
      change true ≠ evalOp t (joinReal (st.U k) Pflip) m
      rw [hb1]; decide
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only [bumpState]; omega, by dsimp only [bumpState]; omega,
              by dsimp only [bumpState]; omega, by dsimp only [bumpState]; omega, ?_⟩
      let U' : Nat → Real := fun i n => if i == j && n == B0 then true else st.U i n
      let W' : Real := fun z => if z == x0 then true else st.W z
      have hUk : U' k = st.U k := by
        funext n
        have hne : (k == j) = false := by cases h : (k == j) <;> simp_all [Ne.symm hjk]
        simp only [U', hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hBrEq : bridgeReal U' st.C W' = Pflip := by
        funext z
        dsimp only [Pflip]
        by_cases hz : z = x0
        · subst hz
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [x0]
          have hOff : σ0 ≠ prefixOf (U' j) σ0.length := by
            intro hEq
            have h2 : st.U j B0 = false := st.hU j B0 (by omega)
            have h3 : U' j B0 = true := by simp [U']
            have h4 : σ0[B0]'(by rw [prefixOf_length]; omega) = st.U j B0 :=
              prefixOf_getElem (st.U j) (by omega)
            have h5 : (prefixOf (U' j) σ0.length)[B0]'(by rw [prefixOf_length, prefixOf_length]; omega) = U' j B0 :=
              prefixOf_getElem (U' j) (by rw [prefixOf_length]; omega)
            have h6 : st.U j B0 = U' j B0 := by
              have hc : σ0[B0]'(by rw [prefixOf_length]; omega) =
                        (prefixOf (U' j) σ0.length)[B0]'(by rw [prefixOf_length, prefixOf_length]; omega) := by
                congr 1
              rw [h4, h5] at hc; exact hc
            rw [h2, h3] at h6; cases h6
          rw [bridgeReal_off_branch U' st.C W' j σ0 hOff]
          simp [W', x0]
        · have hbeq : (z == x0) = false := by cases h : (z == x0) <;> simp_all
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, P0, bridgeReal]
          have hWz : W' z = st.W z := by simp only [W', hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hWz]
          by_cases hi : (unpair z).1 = j
          · by_cases hlen : (decodeStr (unpair z).2).length ≤ B0
            · have hPref : prefixOf (U' (unpair z).1) (decodeStr (unpair z).2).length =
                           prefixOf (st.U (unpair z).1) (decodeStr (unpair z).2).length := by
                apply prefixOf_congr
                intro n hn
                have hne : (n == B0) = false := by
                  cases h : (n == B0) with
                  | false => rfl
                  | true => have := eq_of_beq h; omega
                simp only [U', hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              simp only [isPrefixOf, hPref]; rfl
            · -- `(decodeStr (unpair z).2).length > B0`: both `st.C` and `st.W z` are `false`!
              have hCfalse : st.C (unpair z).1 (decodeStr (unpair z).2).length = false :=
                st.hC _ _ (by omega)
              have hzGe : B0 < z := by
                have h1 := decodeStr_length_le (unpair z).2
                have h2 := unpair_le_right z
                omega
              have hWfalse : st.W z = false := st.hW z (by omega)
              rw [hCfalse, hWfalse]
              split <;> split <;> rfl
          · have hUi : U' (unpair z).1 = st.U (unpair z).1 := by
              funext n
              have hne : ((unpair z).1 == j) = false := by cases h : ((unpair z).1 == j) <;> simp_all
              simp only [U', hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hUi]
      change st.C j m ≠ evalOp t (joinReal (U' k) (bridgeReal U' st.C W')) m
      rw [hUk, hBrEq, hStCjm]
      change false ≠ evalOp t (joinReal (st.U k) Pflip) m
      rw [hb1]; decide

/-- Step 1 non-reducibility in `(U_lim, C_lim, F_lim, W_lim)`! -/
private theorem step1_nonred (t : Op) (j k : Nat) (hjk : j ≠ k) :
    evalOp t (joinReal (U_lim k) (bridgeReal U_lim C_lim W_lim)) ≠ C_lim j := by
  intro hEq
  let q := pair (encodeOp t) (pair j (pair k 0))
  let s := 4 * q
  have hMod : s % 4 = 0 := by omega
  have hDiv : s / 4 = q := by omega
  have hStep : stageOf (s + 1) = diagStep1 (stageOf s) t j k := by
    change stageStep s (stageOf s) = diagStep1 (stageOf s) t j k
    simp only [stageStep, hMod, hDiv, q, unpair_pair, decodeOp_encodeOp]
  have hd := diagStep1_diag (stageOf s) t j k hjk
  let m := max (stageOf s).B (max j k + 1) + 1
  rw [← hStep] at hd
  rcases hd with ⟨hjB, hkB, hmB, hUseB, hNe⟩
  have hAg := lim_agrees_stage (s + 1)
  have hCeq : C_lim j m = (stageOf (s + 1)).C j m := (hAg.1 j m hjB hmB).2.1
  have hEvEq : evalOp t (joinReal (U_lim k) (bridgeReal U_lim C_lim W_lim)) m =
               evalOp t (joinReal ((stageOf (s + 1)).U k)
                 (bridgeReal (stageOf (s + 1)).U (stageOf (s + 1)).C (stageOf (s + 1)).W)) m := by
    apply evalOp_congr t m _ _ _ m (Nat.le_refl m)
    intro z hz
    have hzB : z < (stageOf (s + 1)).B := Nat.lt_of_lt_of_le hz hUseB
    exact joinReal_congr_lt
      (fun n hn => (hAg.1 k n hkB hn).1)
      (bridgeReal_congr_lt
        (fun i n hi hn => (hAg.1 i n hi hn).1)
        (fun i n hi hn => (hAg.1 i n hi hn).2.1)
        hAg.2)
      z hzB
  have hBit := congrFun hEq m
  grind

/-- Step 2 non-reducibility in `(U_lim, C_lim, F_lim, W_lim)`! -/
private theorem step2_nonred (t : Op) (j k : Nat) (hjk : j ≠ k) :
    evalOp t (joinReal (otpReal C_lim F_lim) (C_lim k)) ≠ F_lim j := by
  intro hEq
  let q := pair (encodeOp t) (pair j (pair k 0))
  let s := 4 * q + 1
  have hMod : s % 4 = 1 := by omega
  have hDiv : s / 4 = q := by omega
  have hStep : stageOf (s + 1) = diagStep2 (stageOf s) t j k := by
    change stageStep s (stageOf s) = diagStep2 (stageOf s) t j k
    simp only [stageStep, hMod, hDiv, q, unpair_pair, decodeOp_encodeOp]
  let st := bumpState (stageOf s) (max j k + 1)
  let m := st.B
  have hDiag : j < (stageOf (s + 1)).B ∧ k < (stageOf (s + 1)).B ∧ m < (stageOf (s + 1)).B ∧
      useOpUp t m ≤ (stageOf (s + 1)).B ∧
      (stageOf (s + 1)).F j m ≠
        evalOp t (joinReal (otpReal (stageOf (s + 1)).C (stageOf (s + 1)).F) ((stageOf (s + 1)).C k)) m := by
    rw [hStep]
    dsimp only [diagStep2]
    rw [dite_eq_right hjk]
    refine ⟨by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega, ?_⟩
    let b := evalOp t (joinReal (otpReal st.C st.F) (st.C k)) m
    let C' : Nat → Real := fun i n => if i == j && n == m then !b else st.C i n
    let F' : Nat → Real := fun i n => if i == j && n == m then !b else st.F i n
    have hCk : C' k = st.C k := by
      funext n
      have hne : (k == j) = false := by cases h : (k == j) <;> simp_all [Ne.symm hjk]
      simp only [C', hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hOtp : otpReal C' F' = otpReal st.C st.F := by
      funext x
      simp only [otpReal]
      by_cases hjm : (unpair x).1 = j ∧ (unpair x).2 = m
      · rcases hjm with ⟨hi, hn⟩
        have hCst : st.C j m = false := st.hC j m (by omega)
        have hFst : st.F j m = false := st.hF j m (by omega)
        simp only [C', F', hi, hn, beq_self_eq_true, Bool.and_self, ↓reduceIte, hCst, hFst]
        cases !b <;> rfl
      · have hcond : ((unpair x).1 == j && (unpair x).2 == m) = false := by
          cases h1 : ((unpair x).1 == j) <;> cases h2 : ((unpair x).2 == m) <;> simp_all
        simp only [C', F', hcond, Bool.false_eq_true, ↓reduceIte]
    change F' j m ≠ evalOp t (joinReal (otpReal C' F') (C' k)) m
    rw [hCk, hOtp]
    have hFjm : F' j m = !b := by simp [F']
    rw [hFjm]
    exact (show ∀ x : Bool, (!x) ≠ x from fun x => by cases x <;> decide) b
  rcases hDiag with ⟨hjB, hkB, hmB, hUseB, hNe⟩
  have hAg := lim_agrees_stage (s + 1)
  have hFeq : F_lim j m = (stageOf (s + 1)).F j m := (hAg.1 j m hjB hmB).2.2
  have hEvEq : evalOp t (joinReal (otpReal C_lim F_lim) (C_lim k)) m =
               evalOp t (joinReal (otpReal (stageOf (s + 1)).C (stageOf (s + 1)).F) ((stageOf (s + 1)).C k)) m := by
    apply evalOp_congr t m _ _ _ m (Nat.le_refl m)
    intro z hz
    have hzB : z < (stageOf (s + 1)).B := Nat.lt_of_lt_of_le hz hUseB
    exact joinReal_congr_lt
      (otpReal_congr_lt (fun i n hi hn => (hAg.1 i n hi hn).2.1)
                        (fun i n hi hn => (hAg.1 i n hi hn).2.2))
      (fun n hn => (hAg.1 k n hkB hn).2.1)
      z hzB
  simp_all

/-- Step 3a non-reducibility (`C j ⋠_Op C k ⊕ F r` for `j ≠ k`)! -/
private theorem step3a_nonred (t : Op) (j k r : Nat) (hjk : j ≠ k) :
    evalOp t (joinReal (C_lim k) (F_lim r)) ≠ C_lim j := by
  intro hEq
  let q := pair (encodeOp t) (pair j (pair k r))
  let s := 4 * q + 2
  have hMod : s % 4 = 2 := by omega
  have hDiv : s / 4 = q := by omega
  have hStep : stageOf (s + 1) = diagStep3a (stageOf s) t j k r := by
    change stageStep s (stageOf s) = diagStep3a (stageOf s) t j k r
    simp only [stageStep, hMod, hDiv, q, unpair_pair, decodeOp_encodeOp]
  let st := bumpState (stageOf s) (max j (max k r) + 1)
  let m := st.B
  have hDiag : j < (stageOf (s + 1)).B ∧ k < (stageOf (s + 1)).B ∧ r < (stageOf (s + 1)).B ∧
      m < (stageOf (s + 1)).B ∧ useOpUp t m ≤ (stageOf (s + 1)).B ∧
      (stageOf (s + 1)).C j m ≠ evalOp t (joinReal ((stageOf (s + 1)).C k) ((stageOf (s + 1)).F r)) m := by
    rw [hStep]
    dsimp only [diagStep3a]
    rw [dite_eq_right hjk]
    refine ⟨by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega, ?_⟩
    let b := evalOp t (joinReal (st.C k) (st.F r)) m
    let C' : Nat → Real := fun i n => if i == j && n == m then !b else st.C i n
    have hCk : C' k = st.C k := by
      funext n
      have hne : (k == j) = false := by cases h : (k == j) <;> simp_all [Ne.symm hjk]
      simp only [C', hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    change C' j m ≠ evalOp t (joinReal (C' k) (st.F r)) m
    rw [hCk]
    have hCjm : C' j m = !b := by simp [C']
    rw [hCjm]
    exact (show ∀ x : Bool, (!x) ≠ x from fun x => by cases x <;> decide) b
  rcases hDiag with ⟨hjB, hkB, hrB, hmB, hUseB, hNe⟩
  have hAg := lim_agrees_stage (s + 1)
  have hCeq : C_lim j m = (stageOf (s + 1)).C j m := (hAg.1 j m hjB hmB).2.1
  have hEvEq : evalOp t (joinReal (C_lim k) (F_lim r)) m =
               evalOp t (joinReal ((stageOf (s + 1)).C k) ((stageOf (s + 1)).F r)) m := by
    apply evalOp_congr t m _ _ _ m (Nat.le_refl m)
    intro z hz
    have hzB : z < (stageOf (s + 1)).B := Nat.lt_of_lt_of_le hz hUseB
    exact joinReal_congr_lt
      (fun n hn => (hAg.1 k n hkB hn).2.1)
      (fun n hn => (hAg.1 r n hrB hn).2.2)
      z hzB
  simp_all

/-- Step 3b non-reducibility (`F k ⋠_Op C k ⊕ F r` for `k ≠ r`)! -/
private theorem step3b_nonred (t : Op) (k r : Nat) (hkr : k ≠ r) :
    evalOp t (joinReal (C_lim k) (F_lim r)) ≠ F_lim k := by
  intro hEq
  let q := pair (encodeOp t) (pair 0 (pair k r))
  let s := 4 * q + 3
  have hMod : s % 4 = 3 := by omega
  have hDiv : s / 4 = q := by omega
  have hStep : stageOf (s + 1) = diagStep3b (stageOf s) t k r := by
    change stageStep s (stageOf s) = diagStep3b (stageOf s) t k r
    simp only [stageStep, hMod, hDiv, q, unpair_pair, decodeOp_encodeOp]
  let st := bumpState (stageOf s) (max k r + 1)
  let m := st.B
  have hDiag : k < (stageOf (s + 1)).B ∧ r < (stageOf (s + 1)).B ∧
      m < (stageOf (s + 1)).B ∧ useOpUp t m ≤ (stageOf (s + 1)).B ∧
      (stageOf (s + 1)).F k m ≠ evalOp t (joinReal ((stageOf (s + 1)).C k) ((stageOf (s + 1)).F r)) m := by
    rw [hStep]
    dsimp only [diagStep3b]
    rw [dite_eq_right hkr]
    refine ⟨by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega,
            by dsimp only [m, st, bumpState]; omega, ?_⟩
    let b := evalOp t (joinReal (st.C k) (st.F r)) m
    let F' : Nat → Real := fun i n => if i == k && n == m then !b else st.F i n
    have hFr : F' r = st.F r := by
      funext n
      have hne : (r == k) = false := by cases h : (r == k) <;> simp_all [Ne.symm hkr]
      simp only [F', hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    change F' k m ≠ evalOp t (joinReal (st.C k) (F' r)) m
    rw [hFr]
    have hFkm : F' k m = !b := by simp [F']
    rw [hFkm]
    exact (show ∀ x : Bool, (!x) ≠ x from fun x => by cases x <;> decide) b
  rcases hDiag with ⟨hkB, hrB, hmB, hUseB, hNe⟩
  have hAg := lim_agrees_stage (s + 1)
  have hFeq : F_lim k m = (stageOf (s + 1)).F k m := (hAg.1 k m hkB hmB).2.2
  have hEvEq : evalOp t (joinReal (C_lim k) (F_lim r)) m =
               evalOp t (joinReal ((stageOf (s + 1)).C k) ((stageOf (s + 1)).F r)) m := by
    apply evalOp_congr t m _ _ _ m (Nat.le_refl m)
    intro z hz
    have hzB : z < (stageOf (s + 1)).B := Nat.lt_of_lt_of_le hz hUseB
    exact joinReal_congr_lt
      (fun n hn => (hAg.1 k n hkB hn).2.1)
      (fun n hn => (hAg.1 r n hrB hn).2.2)
      z hzB
  simp_all

/-- `Op`-reducibility preorder on `Real` and quotient USL `DegOp`! -/
def Red (Y X : Real) : Prop := ∃ t : Op, evalOp t X = Y

theorem red_refl (X : Real) : Red X X := ⟨.id, rfl⟩

theorem red_trans {X Y Z : Real} (h1 : Red X Y) (h2 : Red Y Z) : Red X Z := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨compOp t1 t2, evalOp_compOp t1 t2 Z⟩

theorem red_join_left (X Y : Real) : Red X (joinReal X Y) :=
  ⟨.left .id, funext fun n => joinReal_left X Y n⟩

theorem red_join_right (X Y : Real) : Red Y (joinReal X Y) :=
  ⟨.right .id, funext fun n => joinReal_right X Y n⟩

theorem red_join_lub {X Y Z : Real} (h1 : Red X Z) (h2 : Red Y Z) : Red (joinReal X Y) Z := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨.join t1 t2, rfl⟩

private theorem extractLeftAux_prefixOf_eq (X : Real) (m : Nat) :
    ∀ n res, extractLeftAux (prefixOf X m) n = some res →
      res = prefixOf (fun i => X (2 * i)) n := by
  intro n
  induction n with
  | zero =>
    intro res h
    simp only [extractLeftAux, Option.some.injEq] at h
    exact h.symm
  | succ k ih =>
    intro res h
    simp only [extractLeftAux] at h
    cases h1 : extractLeftAux (prefixOf X m) k with
    | none => simp [h1] at h
    | some acc =>
      cases h2 : (prefixOf X m)[2 * k]? with
      | none => simp [h1, h2] at h
      | some b =>
        simp only [h1, h2, Option.some.injEq] at h
        have hlt : 2 * k < m := by
          cases hcmp : Nat.decLt (2 * k) m with
          | isTrue ht => exact ht
          | isFalse hf =>
            rw [List.getElem?_eq_none (by rw [prefixOf_length]; omega)] at h2
            cases h2
        rw [List.getElem?_eq_getElem (by rw [prefixOf_length]; exact hlt),
            prefixOf_getElem X hlt, Option.some.injEq] at h2
        rw [← h, ih acc h1, ← h2]
        rfl

private theorem red_of_bridgeDecoder (k : Nat) {X Y : Real}
    (h : (bridgeDecoderFunc k).computes X Y) : Red Y X := by
  refine ⟨.bridge k .id, funext fun n => ?_⟩
  rcases h n with ⟨m, hm⟩
  simp only [bridgeDecoderFunc] at hm
  cases h1 : extractLeftAux (prefixOf X m) n with
  | none => simp [h1] at hm
  | some uPref =>
    simp only [h1] at hm
    have hPref := extractLeftAux_prefixOf_eq X m n uPref h1
    have hlt : 2 * pair k (encodeStr uPref) + 1 < m := by
      cases hcmp : Nat.decLt (2 * pair k (encodeStr uPref) + 1) m with
      | isTrue ht => exact ht
      | isFalse hf =>
        rw [List.getElem?_eq_none (by rw [prefixOf_length]; omega)] at hm
        cases hm
    rw [List.getElem?_eq_getElem (by rw [prefixOf_length]; exact hlt),
        prefixOf_getElem X hlt, Option.some.injEq] at hm
    simp only [evalOp, ← hPref, hm]

private theorem red_of_otpDecoder (k : Nat) {X Y : Real}
    (h : (otpDecoderFunc k).computes X Y) : Red Y X := by
  refine ⟨.otp k .id, funext fun n => ?_⟩
  rcases h n with ⟨m, hm⟩
  simp only [otpDecoderFunc] at hm
  cases h1 : (prefixOf X m)[2 * pair k n]? with
  | none => simp [h1] at hm
  | some hBit =>
    cases h2 : (prefixOf X m)[2 * n + 1]? with
    | none => simp [h1, h2] at hm
    | some cBit =>
      simp only [h1, h2, Option.some.injEq] at hm
      have hlt1 : 2 * pair k n < m := by
        cases hcmp : Nat.decLt (2 * pair k n) m with
        | isTrue ht => exact ht
        | isFalse hf =>
          rw [List.getElem?_eq_none (by rw [prefixOf_length]; omega)] at h1; cases h1
      have hlt2 : 2 * n + 1 < m := by
        cases hcmp : Nat.decLt (2 * n + 1) m with
        | isTrue ht => exact ht
        | isFalse hf =>
          rw [List.getElem?_eq_none (by rw [prefixOf_length]; omega)] at h2; cases h2
      rw [List.getElem?_eq_getElem (by rw [prefixOf_length]; exact hlt1),
          prefixOf_getElem X hlt1, Option.some.injEq] at h1
      rw [List.getElem?_eq_getElem (by rw [prefixOf_length]; exact hlt2),
          prefixOf_getElem X hlt2, Option.some.injEq] at h2
      simp only [evalOp, h1, h2, hm]

instance opSetoid : Setoid Real where
  r X Y := Red X Y ∧ Red Y X
  iseqv :=
    { refl := fun X => ⟨red_refl X, red_refl X⟩
      symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨red_trans h1 h3, red_trans h4 h2⟩ }

abbrev DegOp := Quotient opSetoid

def leOp : DegOp → DegOp → Prop :=
  Quotient.lift₂ Red (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    propext ⟨fun h => red_trans h2 (red_trans h h3),
             fun h => red_trans h1 (red_trans h h4)⟩)

def joinOp : DegOp → DegOp → DegOp :=
  Quotient.lift₂ (fun X Y => Quotient.mk opSetoid (joinReal X Y))
    (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ => Quotient.sound
      ⟨red_join_lub (red_trans h1 (red_join_left _ _)) (red_trans h3 (red_join_right _ _)),
       red_join_lub (red_trans h2 (red_join_left _ _)) (red_trans h4 (red_join_right _ _))⟩)

/-- **EXPLICIT `Lemma22Context DegOp` WITNESS (Zero Custom Axioms, Zero `sorry`!):**
    Proves that `ForcingBridge.Lemma22Context` is genuinely inhabited! -/
def toLemma22Context : Lemma22Context DegOp where
  le := leOp
  le_refl x := Quotient.inductionOn x red_refl
  le_trans {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ => red_trans
  le_antisymm {x y} := Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
  join := joinOp
  le_join_left x y := Quotient.inductionOn₂ x y red_join_left
  le_join_right x y := Quotient.inductionOn₂ x y red_join_right
  join_lub {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ => red_join_lub
  IsComputable Φ := (∃ k, Φ = bridgeDecoderFunc k) ∨ (∃ k, Φ = otpDecoderFunc k)
  hBridgeComp k := Or.inl ⟨k, rfl⟩
  hOtpComp k := Or.inr ⟨k, rfl⟩
  deg X := Quotient.mk opSetoid X
  deg_join _ _ := rfl
  le_of_computes {Φ X Y} hComp hRuns := by
    rcases hComp with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact red_of_bridgeDecoder k hRuns
    · exact red_of_otpDecoder k hRuns
  I d := ∃ k, d = Quotient.mk opSetoid (F_lim k)
  U := U_lim
  F := F_lim
  C := C_lim
  W := W_lim
  hF_in_I k := ⟨k, rfl⟩
  IC c := ∃ k, c = Quotient.mk opSetoid (C_lim k)
  hC_in_IC k := ⟨k, rfl⟩
  PF x := ∃ j, leOp (joinOp (Quotient.mk opSetoid (C_lim j)) (Quotient.mk opSetoid (F_lim j))) x
  PF_mem k := ⟨k, red_refl _⟩
  PF_above_antichain _ h := h
  IsBranchHit _ _ _ _ := False
  step1_splitting k c hcIC hcLe hNotLe := by
    rcases hcIC with ⟨j, rfl⟩
    by_cases hjk : j = k
    · subst hjk; exact False.elim (hNotLe (red_refl _))
    · rcases hcLe with ⟨t, ht⟩
      exact False.elim (step1_nonred t j k hjk ht)
  step1_no_inf_hits _ _ _ _ h := let ⟨_, _, hf⟩ := h 0; hf
  GenClass _ := False
  hC_gen _ h := False.elim h
  hGenClass_closed _ _ h := False.elim h
  step2_of_otp_gen k d hdI _ hdLe := by
    rcases hdI with ⟨j, rfl⟩
    by_cases hjk : j = k
    · subst hjk; exact red_refl _
    · rcases hdLe with ⟨t, ht⟩
      exact False.elim (step2_nonred t j k hjk ht)
  step3_antichain_index k j d hdI hLe := by
    rcases hdI with ⟨r, rfl⟩
    have hCj : Red (C_lim j) (joinReal (C_lim k) (F_lim r)) :=
      red_trans (red_join_left (C_lim j) (F_lim j)) hLe
    have hjk : j = k := by
      apply Classical.byContradiction
      intro hne
      rcases hCj with ⟨t, ht⟩
      exact step3a_nonred t j k r hne ht
    subst hjk
    have hFk : Red (F_lim j) (joinReal (C_lim j) (F_lim r)) :=
      red_trans (red_join_right (C_lim j) (F_lim j)) hLe
    have hjr : j = r := by
      apply Classical.byContradiction
      intro hne
      rcases hFk with ⟨t, ht⟩
      exact step3b_nonred t j r hne ht
    subst hjr
    exact ⟨rfl, red_refl _⟩

end Lemma22Model

/-- **NON-VACUITY THEOREM 6 (Abstract `Op`-Degree Consistency Witness):**
    `ForcingBridge.Lemma22Context` is inhabited by the countable `Op`-degree model `DegOp`
    (ruling out internal inconsistency of the abstract record). -/
theorem nonempty_lemma22Context : Nonempty (Σ D : Type, Lemma22Context D) :=
  ⟨⟨Lemma22Model.DegOp, Lemma22Model.toLemma22Context⟩⟩


end NonVacuity
end TuringDelta6
