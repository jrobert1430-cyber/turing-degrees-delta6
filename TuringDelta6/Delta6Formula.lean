/-
  TuringDelta6/Delta6Formula.lean

  Complete, zero-placeholder literal first-order formulas in the pure
  partial-order language `L = {≤}` for:
    - Spector exact pairs `fInIdeal` (`Delta_0`)
    - Lerman initial-segment atoms `fInAtom` (`Sigma_1 ∧ Pi_1`) and complementary
      `Delta_1` binary/ternary relations (`fRel2Pi`/`fRel2Sig`, `fRelPi`/`fRelSig`)
    - Full named `Assign(A, mrdp)` axiom suite (`InPi 3`, ZERO open formula slots!):
        * Distinguished constants (`0_N, 1_N, z_0 = ∅`)
        * Complementarity for all 20 binary/ternary `TagPair`s
        * Copy bijections `p01`, `p02` on both `N` and `M`
        * Full Robinson arithmetic `Q^+` (`Succ`, `Add`, `Mul`) + `<_N`
        * Anti-cheat Skolemized independence `U(n0, w)` + 2nd-order exact-pair induction
        * Exact Cantor pairing polynomial `2z = (x+y)(x+y+1) + 2y`
        * General MRDP Diophantine polynomial AST compiler (`DiophExpr` / `fDiophEq`)
          for soundness & completeness of `Bit`, `Len`, `Kleene0`, `Kleene1`
        * Full Skolemized `ACA_0` (`Init`, `Val0`, `Val1`, `Jump`, `Join`, `Tot`, `Comp`, `Red`)
        * Tree-Indexed `Pi_1` Bridge + One-Time Pad + Slaman–Woodin `P_F` (`R_map` in `Sigma_2`)
          with totality (`Pi_3`), surjectivity (`Pi_3`), and order-biconditional (`Pi_2`)
    - `Extends(A1, A2, bpIota)` (`InPi 3`), including single-valuedness on BOTH `N1` and `M1`,
      zero preservation, successor preservation on `N1`, membership preservation, and `f2 ∘ ι = f1`
    - `PinArith(A1, jumps, nums, zd)` (`InPi 2`), anchored directly to `A1.z0` and `A1.n0`
    - Closed concrete defining formulas `PhiSigma6_d mrdp n e` (`InSigma 6`) and
      `PhiPi6_d mrdp n e` (`InPi 6`) with fixed collision-free variable layout and
      kernel-proved uniqueness of the sole free variable `xVar = 0`!

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringDelta6.Syntax

namespace TuringDelta6
namespace Delta6Formula

open Formula

/-! ### 0. Compositional Free-Variable Tracking (`FreeIn`) -/

/-- Every free variable of `φ` satisfies predicate `P`. -/
def FreeIn (φ : Formula) (P : Nat → Prop) : Prop :=
  ∀ v, isFree v φ = true → P v

theorem freeIn_mono {φ : Formula} {P Q : Nat → Prop}
    (hPQ : ∀ v, P v → Q v) (h : FreeIn φ P) : FreeIn φ Q :=
  fun v hv => hPQ v (h v hv)

theorem freeIn_le {x y : Nat} {P : Nat → Prop} (hx : P x) (hy : P y) :
    FreeIn (le x y) P := by
  intro v hv
  rcases (isFree_le_iff v x y).mp hv with rfl | rfl <;> assumption

theorem freeIn_top {P : Nat → Prop} : FreeIn top P := by
  intro v hv
  trivial

theorem freeIn_neg {φ : Formula} {P : Nat → Prop} (h : FreeIn φ P) :
    FreeIn (neg φ) P :=
  fun v hv => h v ((isFree_neg_iff v φ).mp hv)

theorem freeIn_imp {φ ψ : Formula} {P : Nat → Prop}
    (h1 : FreeIn φ P) (h2 : FreeIn ψ P) : FreeIn (imp φ ψ) P := by
  intro v hv
  rcases (isFree_imp_iff v φ ψ).mp hv with h | h
  · exact h1 v h
  · exact h2 v h

theorem freeIn_and {φ ψ : Formula} {P : Nat → Prop}
    (h1 : FreeIn φ P) (h2 : FreeIn ψ P) : FreeIn (and φ ψ) P := by
  intro v hv
  rcases (isFree_and_iff v φ ψ).mp hv with h | h
  · exact h1 v h
  · exact h2 v h

theorem freeIn_or {φ ψ : Formula} {P : Nat → Prop}
    (h1 : FreeIn φ P) (h2 : FreeIn ψ P) : FreeIn (or φ ψ) P := by
  intro v hv
  rcases (isFree_or_iff v φ ψ).mp hv with h | h
  · exact h1 v h
  · exact h2 v h

theorem freeIn_andList {φs : List Formula} {P : Nat → Prop}
    (h : ∀ φ ∈ φs, FreeIn φ P) : FreeIn (andList φs) P := by
  intro v hv
  rcases (isFree_andList_iff v φs).mp hv with ⟨φ, hmem, hfv⟩
  exact h φ hmem v hfv

theorem freeIn_all {x : Nat} {φ : Formula} {P : Nat → Prop}
    (h : FreeIn φ (fun v => v = x ∨ P v)) : FreeIn (all x φ) P := by
  intro v hv
  rcases (isFree_all_iff v x φ).mp hv with ⟨hne, hfv⟩
  rcases h v hfv with rfl | hp
  · exact False.elim (hne rfl)
  · exact hp

theorem freeIn_ex {x : Nat} {φ : Formula} {P : Nat → Prop}
    (h : FreeIn φ (fun v => v = x ∨ P v)) : FreeIn (ex x φ) P := by
  intro v hv
  rcases (isFree_ex_iff v x φ).mp hv with ⟨hne, hfv⟩
  rcases h v hfv with rfl | hp
  · exact False.elim (hne rfl)
  · exact hp

theorem freeIn_allList {vs : List Nat} {φ : Formula} {P : Nat → Prop}
    (h : FreeIn φ (fun v => v ∈ vs ∨ P v)) : FreeIn (allList vs φ) P := by
  intro v hv
  rcases (isFree_allList_iff v vs φ).mp hv with ⟨hnot, hfv⟩
  rcases h v hfv with hmem | hp
  · exact False.elim (hnot hmem)
  · exact hp

theorem freeIn_exList {vs : List Nat} {φ : Formula} {P : Nat → Prop}
    (h : FreeIn φ (fun v => v ∈ vs ∨ P v)) : FreeIn (exList vs φ) P := by
  intro v hv
  rcases (isFree_exList_iff v vs φ).mp hv with ⟨hnot, hfv⟩
  rcases h v hfv with hmem | hp
  · exact False.elim (hnot hmem)
  · exact hp

/-! ### 1. Pure `L = {≤}` primitives -/

def fEq (x y : Nat) : Formula := and (le x y) (le y x)
def fLt (x y : Nat) : Formula := and (le x y) (neg (le y x))
def fIsZero (x w : Nat) : Formula := all w (le x w)
def fNotZero (x w : Nat) : Formula := neg (fIsZero x w)

/-- `x` is a minimal degree: `x ≠ 0 ∧ ∀y (y < x → y = 0)`. -/
def fIsMin (x y w1 w2 : Nat) : Formula :=
  and (fNotZero x w1) (all y (imp (fLt y x) (fIsZero y w2)))

/-- `z ≤ a ∨ b` in pure `{≤}`: `∀w ((a ≤ w ∧ b ≤ w) → z ≤ w)`. -/
def fLeJoin2 (z a b w : Nat) : Formula :=
  all w (imp (and (le a w) (le b w)) (le z w))

/-- `z ≤ a ∨ b ∨ c` in pure `{≤}`: `∀w ((a ≤ w ∧ b ≤ w ∧ c ≤ w) → z ≤ w)`. -/
def fLeJoin3 (z a b c w : Nat) : Formula :=
  all w (imp (andList [le a w, le b w, le c w]) (le z w))

/-- Membership in a Spector exact-pair ideal `I(a, b)`: `d ≤ a ∧ d ≤ b`. -/
def fInIdeal (d a b : Nat) : Formula := and (le d a) (le d b)

/-! ### Quantifier-rank & `FreeIn` lemmas for primitives -/

theorem inSigma0_le (x y : Nat) : InSigma 0 (le x y) := inSigma_qf trivial
theorem inPi0_le (x y : Nat) : InPi 0 (le x y) := inPi_qf trivial

theorem inSigma0_eq (x y : Nat) : InSigma 0 (fEq x y) :=
  inSigma_and (inSigma0_le x y) (inSigma0_le y x)
theorem inPi0_eq (x y : Nat) : InPi 0 (fEq x y) :=
  inPi_and (inPi0_le x y) (inPi0_le y x)

theorem inSigma0_lt (x y : Nat) : InSigma 0 (fLt x y) :=
  inSigma_and (inSigma0_le x y) (inSigma_neg (inPi0_le y x))
theorem inPi0_lt (x y : Nat) : InPi 0 (fLt x y) :=
  inPi_and (inPi0_le x y) (inPi_neg (inSigma0_le y x))

theorem inSigma0_inIdeal (d a b : Nat) : InSigma 0 (fInIdeal d a b) :=
  inSigma_and (inSigma0_le d a) (inSigma0_le d b)
theorem inPi0_inIdeal (d a b : Nat) : InPi 0 (fInIdeal d a b) :=
  inPi_and (inPi0_le d a) (inPi0_le d b)

theorem inPi1_isZero (x w : Nat) : InPi 1 (fIsZero x w) :=
  inPi_all (inPi_lift (inSigma0_le x w))

theorem inSigma1_notZero (x w : Nat) : InSigma 1 (fNotZero x w) :=
  inSigma_neg (inPi1_isZero x w)

theorem inPi1_leJoin2 (z a b w : Nat) : InPi 1 (fLeJoin2 z a b w) :=
  inPi_all (inPi_imp (inSigma_mono (inSigma_and (inSigma0_le a w) (inSigma0_le b w)))
                     (inPi_mono (inPi0_le z w)))

theorem inPi1_leJoin3 (z a b c w : Nat) : InPi 1 (fLeJoin3 z a b c w) :=
  inPi_all (inPi_imp (inSigma_mono (inSigma_andList (by
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> exact inSigma0_le _ _)))
    (inPi_mono (inPi0_le z w)))

theorem inSigma1_notLeJoin2 (z a b w : Nat) : InSigma 1 (neg (fLeJoin2 z a b w)) :=
  inSigma_neg (inPi1_leJoin2 z a b w)

theorem inSigma1_notLeJoin3 (z a b c w : Nat) : InSigma 1 (neg (fLeJoin3 z a b c w)) :=
  inSigma_neg (inPi1_leJoin3 z a b c w)

theorem inSigma2_isMin (x y w1 w2 : Nat) : InSigma 2 (fIsMin x y w1 w2) := by
  apply inSigma_and
  · exact inSigma_mono (inSigma1_notZero x w1)
  · apply inSigma_lift
    exact inPi_all (inPi_imp (inSigma_mono (inSigma0_lt y x)) (inPi1_isZero y w2))

theorem inPi2_isMin (x y w1 w2 : Nat) : InPi 2 (fIsMin x y w1 w2) := by
  apply inPi_and
  · exact inPi_lift (inSigma1_notZero x w1)
  · exact inPi_mono (inPi_all (inPi_imp (inSigma_mono (inSigma0_lt y x)) (inPi1_isZero y w2)))

/-- `x` is a minimal atom of `I(a, b)`. -/
def fInAtom (x a b y w1 w2 : Nat) : Formula :=
  and (fInIdeal x a b) (fIsMin x y w1 w2)

theorem inSigma2_inAtom (x a b y w1 w2 : Nat) : InSigma 2 (fInAtom x a b y w1 w2) :=
  inSigma_and (inSigma_mono (inSigma_mono (inSigma0_inIdeal x a b))) (inSigma2_isMin x y w1 w2)

theorem inPi2_inAtom (x a b y w1 w2 : Nat) : InPi 2 (fInAtom x a b y w1 w2) :=
  inPi_and (inPi_mono (inPi_mono (inPi0_inIdeal x a b))) (inPi2_isMin x y w1 w2)

/-- Positive (`Pi_1`) and negative (`Sigma_1`) forms of a Lerman `Delta_1` ternary relation. -/
def fRelPi (cR a0 b1 c2 w : Nat) : Formula := fLeJoin3 cR a0 b1 c2 w
def fRelSig (cbarR a0 b1 c2 w : Nat) : Formula := neg (fLeJoin3 cbarR a0 b1 c2 w)

/-- Positive (`Pi_1`) and negative (`Sigma_1`) forms of a Lerman `Delta_1` binary relation. -/
def fRel2Pi (cR a0 b1 w : Nat) : Formula := fLeJoin2 cR a0 b1 w
def fRel2Sig (cbarR a0 b1 w : Nat) : Formula := neg (fLeJoin2 cbarR a0 b1 w)

/-- `Pi_1` biconditional between two binary `Delta_1` relations (`Sig → Pi` both ways). -/
def fIff2Delta1Pi1 (cA cbarA a0 a1 cB cbarB b0 b1 w1 w2 w3 w4 : Nat) : Formula :=
  and (imp (fRel2Sig cbarA a0 a1 w1) (fRel2Pi cB b0 b1 w2))
      (imp (fRel2Sig cbarB b0 b1 w3) (fRel2Pi cA a0 a1 w4))

theorem inPi1_iff2Delta1 (cA cbarA a0 a1 cB cbarB b0 b1 w1 w2 w3 w4 : Nat) :
    InPi 1 (fIff2Delta1Pi1 cA cbarA a0 a1 cB cbarB b0 b1 w1 w2 w3 w4) :=
  inPi_and (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _))
           (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _))

/-! `FreeIn` lemmas for primitives -/

theorem freeIn_fEq {x y : Nat} {P : Nat → Prop} (hx : P x) (hy : P y) : FreeIn (fEq x y) P :=
  freeIn_and (freeIn_le hx hy) (freeIn_le hy hx)

theorem freeIn_fLt {x y : Nat} {P : Nat → Prop} (hx : P x) (hy : P y) : FreeIn (fLt x y) P :=
  freeIn_and (freeIn_le hx hy) (freeIn_neg (freeIn_le hy hx))

theorem freeIn_fIsZero {x w : Nat} {P : Nat → Prop} (hx : P x) : FreeIn (fIsZero x w) P :=
  freeIn_all (freeIn_le (Or.inr hx) (Or.inl rfl))

theorem freeIn_fNotZero {x w : Nat} {P : Nat → Prop} (hx : P x) : FreeIn (fNotZero x w) P :=
  freeIn_neg (freeIn_fIsZero hx)

theorem freeIn_fIsMin {x y w1 w2 : Nat} {P : Nat → Prop} (hx : P x) :
    FreeIn (fIsMin x y w1 w2) P :=
  freeIn_and (freeIn_fNotZero hx)
    (freeIn_all (freeIn_imp (freeIn_fLt (Or.inl rfl) (Or.inr hx)) (freeIn_fIsZero (Or.inl rfl))))

theorem freeIn_fInIdeal {d a b : Nat} {P : Nat → Prop} (hd : P d) (ha : P a) (hb : P b) :
    FreeIn (fInIdeal d a b) P :=
  freeIn_and (freeIn_le hd ha) (freeIn_le hd hb)

theorem freeIn_fInAtom {x a b y w1 w2 : Nat} {P : Nat → Prop}
    (hx : P x) (ha : P a) (hb : P b) : FreeIn (fInAtom x a b y w1 w2) P :=
  freeIn_and (freeIn_fInIdeal hx ha hb) (freeIn_fIsMin hx)

theorem freeIn_fLeJoin2 {z a b w : Nat} {P : Nat → Prop}
    (hz : P z) (ha : P a) (hb : P b) : FreeIn (fLeJoin2 z a b w) P :=
  freeIn_all (freeIn_imp
    (freeIn_and (freeIn_le (Or.inr ha) (Or.inl rfl)) (freeIn_le (Or.inr hb) (Or.inl rfl)))
    (freeIn_le (Or.inr hz) (Or.inl rfl)))

theorem freeIn_fLeJoin3 {z a b c w : Nat} {P : Nat → Prop}
    (hz : P z) (ha : P a) (hb : P b) (hc : P c) : FreeIn (fLeJoin3 z a b c w) P :=
  freeIn_all (freeIn_imp
    (freeIn_andList (by
      intro φ hφ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · exact freeIn_le (Or.inr ha) (Or.inl rfl)
      · exact freeIn_le (Or.inr hb) (Or.inl rfl)
      · exact freeIn_le (Or.inr hc) (Or.inl rfl)))
    (freeIn_le (Or.inr hz) (Or.inl rfl)))

theorem freeIn_fRelPi {cR a0 b1 c2 w : Nat} {P : Nat → Prop}
    (hcR : P cR) (ha : P a0) (hb : P b1) (hc : P c2) : FreeIn (fRelPi cR a0 b1 c2 w) P :=
  freeIn_fLeJoin3 hcR ha hb hc

theorem freeIn_fRelSig {cbarR a0 b1 c2 w : Nat} {P : Nat → Prop}
    (hcR : P cbarR) (ha : P a0) (hb : P b1) (hc : P c2) : FreeIn (fRelSig cbarR a0 b1 c2 w) P :=
  freeIn_neg (freeIn_fLeJoin3 hcR ha hb hc)

theorem freeIn_fRel2Pi {cR a0 b1 w : Nat} {P : Nat → Prop}
    (hcR : P cR) (ha : P a0) (hb : P b1) : FreeIn (fRel2Pi cR a0 b1 w) P :=
  freeIn_fLeJoin2 hcR ha hb

theorem freeIn_fRel2Sig {cbarR a0 b1 w : Nat} {P : Nat → Prop}
    (hcR : P cbarR) (ha : P a0) (hb : P b1) : FreeIn (fRel2Sig cbarR a0 b1 w) P :=
  freeIn_neg (freeIn_fLeJoin2 hcR ha hb)

theorem freeIn_fIff2Delta1Pi1 {cA cbarA a0 a1 cB cbarB b0 b1 w1 w2 w3 w4 : Nat} {P : Nat → Prop}
    (h1 : P cA) (h2 : P cbarA) (h3 : P a0) (h4 : P a1)
    (h5 : P cB) (h6 : P cbarB) (h7 : P b0) (h8 : P b1) :
    FreeIn (fIff2Delta1Pi1 cA cbarA a0 a1 cB cbarB b0 b1 w1 w2 w3 w4) P :=
  freeIn_and
    (freeIn_imp (freeIn_fRel2Sig h2 h3 h4) (freeIn_fRel2Pi h5 h7 h8))
    (freeIn_imp (freeIn_fRel2Sig h6 h7 h8) (freeIn_fRel2Pi h1 h3 h4))

/-! ### 2. Tree-Indexed `Pi_1` Bridge + One-Time Pad + Slaman–Woodin `P_F` (`Sigma_2`) -/

/-- Parameter block for a `Sigma_2` bridge/one-time-pad graph `R(u, d)`. -/
structure BridgeParams where
  aC  : Nat
  bC  : Nat
  p1  : Nat
  h1  : Nat
  bF  : Nat
  g0  : Nat
  g1  : Nat

def BridgeParams.vars (bp : BridgeParams) : List Nat :=
  [bp.aC, bp.bC, bp.p1, bp.h1, bp.bF, bp.g0, bp.g1]

/-- Fixed allocation of a `BridgeParams` block occupying `[base, base + 7)`. -/
def BridgeParams.mkAt (base : Nat) : BridgeParams :=
  { aC := base, bC := base + 1, p1 := base + 2, h1 := base + 3,
    bF := base + 4, g0 := base + 5, g1 := base + 6 }

/-- Slaman–Woodin `P_F(c ∨ d)` in pure `{≤}` (`Sigma_2`). -/
def fPF (bp : BridgeParams) (c d z w0 w1 w2 : Nat) : Formula :=
  andList [
    le c bp.bF,
    le d bp.bF,
    ex z (andList [
      fLeJoin3 z bp.g0 c d w0,
      fLeJoin3 z bp.g1 c d w1,
      neg (fLeJoin2 z c d w2)
    ])
  ]

theorem inSigma2_PF (bp : BridgeParams) (c d z w0 w1 w2 : Nat) :
    InSigma 2 (fPF bp c d z w0 w1 w2) := by
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inSigma_mono (inSigma_mono (inSigma0_le _ _))
  · exact inSigma_mono (inSigma_mono (inSigma0_le _ _))
  · apply inSigma_ex
    apply inSigma_andList
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact inSigma_lift (inPi1_leJoin3 _ _ _ _ _)
    · exact inSigma_lift (inPi1_leJoin3 _ _ _ _ _)
    · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)

theorem freeIn_fPF {bp : BridgeParams} {c d z w0 w1 w2 : Nat} {P : Nat → Prop}
    (hbp : ∀ v ∈ bp.vars, P v) (hc : P c) (hd : P d) :
    FreeIn (fPF bp c d z w0 w1 w2) P := by
  have hbF : P bp.bF := hbp bp.bF (by simp [BridgeParams.vars])
  have hg0 : P bp.g0 := hbp bp.g0 (by simp [BridgeParams.vars])
  have hg1 : P bp.g1 := hbp bp.g1 (by simp [BridgeParams.vars])
  apply freeIn_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact freeIn_le hc hbF
  · exact freeIn_le hd hbF
  · apply freeIn_ex
    apply freeIn_andList
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact freeIn_fLeJoin3 (Or.inl rfl) (Or.inr hg0) (Or.inr hc) (Or.inr hd)
    · exact freeIn_fLeJoin3 (Or.inl rfl) (Or.inr hg1) (Or.inr hc) (Or.inr hd)
    · exact freeIn_neg (freeIn_fLeJoin2 (Or.inl rfl) (Or.inr hc) (Or.inr hd))

/--
  The Tree-Indexed `Pi_1` Bridge + One-Time Pad graph formula `R(u, d)`:
  `∃c (c ≤ aC ∧ c ≤ bC ∧ c ≤ u ∨ p1 ∧ d ≤ h1 ∨ c ∧ P_F(c ∨ d))`.
  Pure `Sigma_2` in `L = {≤}`!
-/
def fBridgeGraph (bp : BridgeParams) (u d c z w0 w1 w2 w3 w4 : Nat) : Formula :=
  ex c (andList [
    fInIdeal c bp.aC bp.bC,
    fLeJoin2 c u bp.p1 w3,
    fLeJoin2 d bp.h1 c w4,
    fPF bp c d z w0 w1 w2
  ])

theorem inSigma2_bridgeGraph (bp : BridgeParams) (u d c z w0 w1 w2 w3 w4 : Nat) :
    InSigma 2 (fBridgeGraph bp u d c z w0 w1 w2 w3 w4) := by
  apply inSigma_ex
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
  · exact inSigma_lift (inPi1_leJoin2 _ _ _ _)
  · exact inSigma_lift (inPi1_leJoin2 _ _ _ _)
  · exact inSigma2_PF bp c d z w0 w1 w2

theorem freeIn_fBridgeGraph {bp : BridgeParams} {u d c z w0 w1 w2 w3 w4 : Nat} {P : Nat → Prop}
    (hbp : ∀ v ∈ bp.vars, P v) (hu : P u) (hd : P d) :
    FreeIn (fBridgeGraph bp u d c z w0 w1 w2 w3 w4) P := by
  have haC : P bp.aC := hbp bp.aC (by simp [BridgeParams.vars])
  have hbC : P bp.bC := hbp bp.bC (by simp [BridgeParams.vars])
  have hp1 : P bp.p1 := hbp bp.p1 (by simp [BridgeParams.vars])
  have hh1 : P bp.h1 := hbp bp.h1 (by simp [BridgeParams.vars])
  apply freeIn_ex
  apply freeIn_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact freeIn_fInIdeal (Or.inl rfl) (Or.inr haC) (Or.inr hbC)
  · exact freeIn_fLeJoin2 (Or.inl rfl) (Or.inr hu) (Or.inr hp1)
  · exact freeIn_fLeJoin2 (Or.inr hd) (Or.inr hh1) (Or.inl rfl)
  · exact freeIn_fPF (fun v hv => Or.inr (hbp v hv)) (Or.inl rfl) (Or.inr hd)

/-! ### 3. Parameter tuple for an assignment `A = (L_M, N, M, f, I)` -/

/-- Complementary tag pair `(pos, neg)` for a Lerman `Delta_1` relation. -/
structure TagPair where
  pos : Nat
  neg : Nat

def TagPair.vars (t : TagPair) : List Nat := [t.pos, t.neg]

/-- Full finite tuple of 79 degree variables coding an assignment `A = (M, f, I)`. -/
structure AssignParams where
  -- Ideal I(aI, bI)
  aI : Nat
  bI : Nat
  -- Lerman initial segment I(aL, bL) and 3 atom copies for N and M
  aL : Nat
  bL : Nat
  aN0 : Nat
  bN0 : Nat
  aN1 : Nat
  bN1 : Nat
  aN2 : Nat
  bN2 : Nat
  aM0 : Nat
  bM0 : Nat
  aM1 : Nat
  bM1 : Nat
  aM2 : Nat
  bM2 : Nat
  -- Copy bijections p01, p02 (2 TagPairs)
  p01 : TagPair
  p02 : TagPair
  -- Arithmetic & ACA_0 relations (18 TagPairs, all arity ≤ 3)
  tSucc    : TagPair  -- binary  (N0 × N1)
  tAdd     : TagPair  -- ternary (N0 × N1 × N2)
  tMul     : TagPair  -- ternary (N0 × N1 × N2)
  tPair    : TagPair  -- ternary (N0 × N1 × N2)
  tLtN     : TagPair  -- binary  (N0 × N1)
  tMem     : TagPair  -- binary  (N0 × M1)
  tBit     : TagPair  -- binary  (N0 × N1): bit i of string code σ is 1
  tLen     : TagPair  -- binary  (N0 × N1): length |σ| = l
  tKleene0 : TagPair  -- binary  (N0 × N1): oracle machine halt-with-0 predicate T0(<e,n>, <σ,s>)
  tKleene1 : TagPair  -- binary  (N0 × N1): oracle machine halt-with-1 predicate T1(<e,n>, <σ,s>)
  tInit    : TagPair  -- binary  (M0 × N1): σ ⊂ X
  tVal0    : TagPair  -- binary  (M0 × N1): Φ_e^X(n) ↓ = 0 (p = <e,n>)
  tVal1    : TagPair  -- binary  (M0 × N1): Φ_e^X(n) ↓ = 1 (p = <e,n>)
  tJump    : TagPair  -- binary  (M0 × M1): Y = X'
  tJoin    : TagPair  -- ternary (M0 × M1 × M2): Z = X ⊕ Y
  tTot     : TagPair  -- binary  (M0 × N1): Φ_e^X is total 0/1-valued
  tComp    : TagPair  -- ternary (M0 × N1 × M2): Y = Φ_e^X
  tRed     : TagPair  -- binary  (M0 × M1): X ≤_T Y
  -- Distinguished constants (triples for 0_N, 1_N, empty set z0)
  n0_0 : Nat
  n0_1 : Nat
  n0_2 : Nat
  n1_0 : Nat
  n1_1 : Nat
  n1_2 : Nat
  z0_0 : Nat
  z0_1 : Nat
  z0_2 : Nat
  -- Bridge + OTP parameters for U(n0, w) (independence) and R(X0, d) (isomorphism f)
  bpU : BridgeParams
  bpF : BridgeParams

def AssignParams.allTags (A : AssignParams) : List TagPair :=
  [A.p01, A.p02, A.tSucc, A.tAdd, A.tMul, A.tPair, A.tLtN, A.tMem,
   A.tBit, A.tLen, A.tKleene0, A.tKleene1, A.tInit, A.tVal0, A.tVal1,
   A.tJump, A.tJoin, A.tTot, A.tComp, A.tRed]

def AssignParams.vars (A : AssignParams) : List Nat :=
  [A.aI, A.bI, A.aL, A.bL,
   A.aN0, A.bN0, A.aN1, A.bN1, A.aN2, A.bN2,
   A.aM0, A.bM0, A.aM1, A.bM1, A.aM2, A.bM2,
   A.n0_0, A.n0_1, A.n0_2, A.n1_0, A.n1_1, A.n1_2, A.z0_0, A.z0_1, A.z0_2] ++
  (A.allTags.flatMap TagPair.vars) ++ A.bpU.vars ++ A.bpF.vars

/-- Fixed allocation of an `AssignParams` block occupying `[base, base + 79)`. -/
def AssignParams.mkAt (base : Nat) : AssignParams :=
  { aI := base + 0,  bI := base + 1,  aL := base + 2,  bL := base + 3,
    aN0 := base + 4, bN0 := base + 5, aN1 := base + 6, bN1 := base + 7,
    aN2 := base + 8, bN2 := base + 9, aM0 := base + 10, bM0 := base + 11,
    aM1 := base + 12, bM1 := base + 13, aM2 := base + 14, bM2 := base + 15,
    n0_0 := base + 16, n0_1 := base + 17, n0_2 := base + 18,
    n1_0 := base + 19, n1_1 := base + 20, n1_2 := base + 21,
    z0_0 := base + 22, z0_1 := base + 23, z0_2 := base + 24,
    p01      := ⟨base + 25, base + 26⟩,
    p02      := ⟨base + 27, base + 28⟩,
    tSucc    := ⟨base + 29, base + 30⟩,
    tAdd     := ⟨base + 31, base + 32⟩,
    tMul     := ⟨base + 33, base + 34⟩,
    tPair    := ⟨base + 35, base + 36⟩,
    tLtN     := ⟨base + 37, base + 38⟩,
    tMem     := ⟨base + 39, base + 40⟩,
    tBit     := ⟨base + 41, base + 42⟩,
    tLen     := ⟨base + 43, base + 44⟩,
    tKleene0 := ⟨base + 45, base + 46⟩,
    tKleene1 := ⟨base + 47, base + 48⟩,
    tInit    := ⟨base + 49, base + 50⟩,
    tVal0    := ⟨base + 51, base + 52⟩,
    tVal1    := ⟨base + 53, base + 54⟩,
    tJump    := ⟨base + 55, base + 56⟩,
    tJoin    := ⟨base + 57, base + 58⟩,
    tTot     := ⟨base + 59, base + 60⟩,
    tComp    := ⟨base + 61, base + 62⟩,
    tRed     := ⟨base + 63, base + 64⟩,
    bpU      := BridgeParams.mkAt (base + 65),
    bpF      := BridgeParams.mkAt (base + 72) }

/-- Linked element triple `(v0, v1, v2)` belonging to `N`. -/
def fElemN (A : AssignParams) (v0 v1 v2 s : Nat) : Formula :=
  andList [
    fInAtom v0 A.aN0 A.bN0 s (s + 1) (s + 2),
    fInAtom v1 A.aN1 A.bN1 (s + 3) (s + 4) (s + 5),
    fInAtom v2 A.aN2 A.bN2 (s + 6) (s + 7) (s + 8),
    fRel2Pi A.p01.pos v0 v1 (s + 9),
    fRel2Pi A.p02.pos v0 v2 (s + 10)
  ]

/-- Linked element triple `(v0, v1, v2)` belonging to `M`. -/
def fElemM (A : AssignParams) (v0 v1 v2 s : Nat) : Formula :=
  andList [
    fInAtom v0 A.aM0 A.bM0 s (s + 1) (s + 2),
    fInAtom v1 A.aM1 A.bM1 (s + 3) (s + 4) (s + 5),
    fInAtom v2 A.aM2 A.bM2 (s + 6) (s + 7) (s + 8),
    fRel2Pi A.p01.pos v0 v1 (s + 9),
    fRel2Pi A.p02.pos v0 v2 (s + 10)
  ]

theorem inSigma2_elemN (A : AssignParams) (v0 v1 v2 s : Nat) :
    InSigma 2 (fElemN A v0 v1 v2 s) := by
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact inSigma2_inAtom _ _ _ _ _ _
  · exact inSigma2_inAtom _ _ _ _ _ _
  · exact inSigma2_inAtom _ _ _ _ _ _
  · exact inSigma_lift (inPi1_leJoin2 _ _ _ _)
  · exact inSigma_lift (inPi1_leJoin2 _ _ _ _)

theorem inPi2_elemN (A : AssignParams) (v0 v1 v2 s : Nat) :
    InPi 2 (fElemN A v0 v1 v2 s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact inPi2_inAtom _ _ _ _ _ _
  · exact inPi2_inAtom _ _ _ _ _ _
  · exact inPi2_inAtom _ _ _ _ _ _
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)

theorem inSigma2_elemM (A : AssignParams) (v0 v1 v2 s : Nat) :
    InSigma 2 (fElemM A v0 v1 v2 s) := by
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact inSigma2_inAtom _ _ _ _ _ _
  · exact inSigma2_inAtom _ _ _ _ _ _
  · exact inSigma2_inAtom _ _ _ _ _ _
  · exact inSigma_lift (inPi1_leJoin2 _ _ _ _)
  · exact inSigma_lift (inPi1_leJoin2 _ _ _ _)

theorem inPi2_elemM (A : AssignParams) (v0 v1 v2 s : Nat) :
    InPi 2 (fElemM A v0 v1 v2 s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact inPi2_inAtom _ _ _ _ _ _
  · exact inPi2_inAtom _ _ _ _ _ _
  · exact inPi2_inAtom _ _ _ _ _ _
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)

theorem freeIn_fElemN {A : AssignParams} {v0 v1 v2 s : Nat} {P : Nat → Prop}
    (hA : ∀ v ∈ A.vars, P v) (h0 : P v0) (h1 : P v1) (h2 : P v2) :
    FreeIn (fElemN A v0 v1 v2 s) P := by
  apply freeIn_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact freeIn_fInAtom h0 (hA _ (by simp [AssignParams.vars])) (hA _ (by simp [AssignParams.vars]))
  · exact freeIn_fInAtom h1 (hA _ (by simp [AssignParams.vars])) (hA _ (by simp [AssignParams.vars]))
  · exact freeIn_fInAtom h2 (hA _ (by simp [AssignParams.vars])) (hA _ (by simp [AssignParams.vars]))
  · exact freeIn_fRel2Pi (hA _ (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])) h0 h1
  · exact freeIn_fRel2Pi (hA _ (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])) h0 h2

theorem freeIn_fElemM {A : AssignParams} {v0 v1 v2 s : Nat} {P : Nat → Prop}
    (hA : ∀ v ∈ A.vars, P v) (h0 : P v0) (h1 : P v1) (h2 : P v2) :
    FreeIn (fElemM A v0 v1 v2 s) P := by
  apply freeIn_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact freeIn_fInAtom h0 (hA _ (by simp [AssignParams.vars])) (hA _ (by simp [AssignParams.vars]))
  · exact freeIn_fInAtom h1 (hA _ (by simp [AssignParams.vars])) (hA _ (by simp [AssignParams.vars]))
  · exact freeIn_fInAtom h2 (hA _ (by simp [AssignParams.vars])) (hA _ (by simp [AssignParams.vars]))
  · exact freeIn_fRel2Pi (hA _ (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])) h0 h1
  · exact freeIn_fRel2Pi (hA _ (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])) h0 h2

/-! ### 4. MRDP Diophantine Polynomial AST Compiler (`InSigma 2`) -/

/-- Multivariate polynomial expression over `ℕ` (variables indexed by `Nat`). -/
inductive DiophExpr : Type where
  | zero : DiophExpr
  | one  : DiophExpr
  | var  : Nat → DiophExpr
  | add  : DiophExpr → DiophExpr → DiophExpr
  | mul  : DiophExpr → DiophExpr → DiophExpr

/-- Diophantine equation `lhs = rhs` with `numWits` existential witnesses in `N`. -/
structure DiophEqSpec where
  numWits : Nat
  lhs     : DiophExpr
  rhs     : DiophExpr

/--
  Fixed MRDP Diophantine specifications for the 4 primitive recursive binary
  predicates (`Bit`, `Len`, `Kleene0`, `Kleene1`) and their complements.
  By Matiyasevich–Robinson–Davis–Putnam (1970), each primitive recursive relation
  and its complement is Diophantine over `(ℕ, +, ×)`.
-/
structure MrdpSpecs where
  bitPos     : DiophEqSpec
  bitNeg     : DiophEqSpec
  lenPos     : DiophEqSpec
  lenNeg     : DiophEqSpec
  kleene0Pos : DiophEqSpec
  kleene0Neg : DiophEqSpec
  kleene1Pos : DiophEqSpec
  kleene1Neg : DiophEqSpec

/-- Exact Cantor pairing polynomial: `2z = (x+y)(x+y+1) + 2y` (`var 0 = x, var 1 = y, var 2 = z`). -/
def cantorPairSpec : DiophEqSpec :=
  let x := DiophExpr.var 0
  let y := DiophExpr.var 1
  let z := DiophExpr.var 2
  let xy := DiophExpr.add x y
  { numWits := 0,
    lhs := DiophExpr.add z z,
    rhs := DiophExpr.add (DiophExpr.mul xy (DiophExpr.add xy DiophExpr.one)) (DiophExpr.add y y) }

/--
  Compile a `DiophExpr` into an `InSigma 2` formula asserting that `e` evaluates
  to `out` under environment `env` using `A.tAdd` and `A.tMul`, returning `(φ, nextScratch)`.
-/
def compileDiophExpr (A : AssignParams) (env : Nat → Nat × Nat × Nat)
    (e : DiophExpr) (out : Nat × Nat × Nat) (s : Nat) : Formula × Nat :=
  match e with
  | .zero => (fEq out.1 A.n0_0, s)
  | .one  => (fEq out.1 A.n1_0, s)
  | .var k => (fEq out.1 (env k).1, s)
  | .add e1 e2 =>
    let t1 := (s, s + 1, s + 2)
    let t2 := (s + 3, s + 4, s + 5)
    let (φ1, s1) := compileDiophExpr A env e1 t1 (s + 6)
    let (φ2, s2) := compileDiophExpr A env e2 t2 s1
    let body := andList [
      fElemN A t1.1 t1.2.1 t1.2.2 s2,
      fElemN A t2.1 t2.2.1 t2.2.2 (s2 + 11),
      φ1, φ2,
      fRelSig A.tAdd.neg t1.1 t2.2.1 out.2.2 (s2 + 22)
    ]
    (exList [t1.1, t1.2.1, t1.2.2, t2.1, t2.2.1, t2.2.2] body, s2 + 23)
  | .mul e1 e2 =>
    let t1 := (s, s + 1, s + 2)
    let t2 := (s + 3, s + 4, s + 5)
    let (φ1, s1) := compileDiophExpr A env e1 t1 (s + 6)
    let (φ2, s2) := compileDiophExpr A env e2 t2 s1
    let body := andList [
      fElemN A t1.1 t1.2.1 t1.2.2 s2,
      fElemN A t2.1 t2.2.1 t2.2.2 (s2 + 11),
      φ1, φ2,
      fRelSig A.tMul.neg t1.1 t2.2.1 out.2.2 (s2 + 22)
    ]
    (exList [t1.1, t1.2.1, t1.2.2, t2.1, t2.2.1, t2.2.2] body, s2 + 23)

theorem inSigma2_compileDiophExpr (A : AssignParams) (env : Nat → Nat × Nat × Nat)
    (e : DiophExpr) (out : Nat × Nat × Nat) (s : Nat) :
    InSigma 2 (compileDiophExpr A env e out s).1 := by
  induction e generalizing out s with
  | zero => exact inSigma_mono (inSigma_mono (inSigma0_eq _ _))
  | one  => exact inSigma_mono (inSigma_mono (inSigma0_eq _ _))
  | var k => exact inSigma_mono (inSigma_mono (inSigma0_eq _ _))
  | add e1 e2 ih1 ih2 =>
    simp only [compileDiophExpr]
    apply inSigma_exList
    apply inSigma_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact inSigma2_elemN _ _ _ _ _
    · exact inSigma2_elemN _ _ _ _ _
    · exact ih1 _ _
    · exact ih2 _ _
    · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
  | mul e1 e2 ih1 ih2 =>
    simp only [compileDiophExpr]
    apply inSigma_exList
    apply inSigma_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact inSigma2_elemN _ _ _ _ _
    · exact inSigma2_elemN _ _ _ _ _
    · exact ih1 _ _
    · exact ih2 _ _
    · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)

theorem freeIn_compileDiophExpr {A : AssignParams} {env : Nat → Nat × Nat × Nat}
    {e : DiophExpr} {out : Nat × Nat × Nat} {s : Nat} {P : Nat → Prop}
    (hA : ∀ v ∈ A.vars, P v)
    (henv : ∀ k, P (env k).1 ∧ P (env k).2.1 ∧ P (env k).2.2)
    (hout : P out.1 ∧ P out.2.1 ∧ P out.2.2) :
    FreeIn (compileDiophExpr A env e out s).1 P := by
  induction e generalizing out s P with
  | zero => exact freeIn_fEq hout.1 (hA _ (by simp [AssignParams.vars]))
  | one  => exact freeIn_fEq hout.1 (hA _ (by simp [AssignParams.vars]))
  | var k => exact freeIn_fEq hout.1 (henv k).1
  | add e1 e2 ih1 ih2 =>
    simp only [compileDiophExpr]
    apply freeIn_exList
    apply freeIn_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact freeIn_fElemN (fun v hv => Or.inr (hA v hv))
        (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fElemN (fun v hv => Or.inr (hA v hv))
        (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact ih1 (fun v hv => Or.inr (hA v hv))
        (fun k => ⟨Or.inr (henv k).1, Or.inr (henv k).2.1, Or.inr (henv k).2.2⟩)
        ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
    · exact ih2 (fun v hv => Or.inr (hA v hv))
        (fun k => ⟨Or.inr (henv k).1, Or.inr (henv k).2.1, Or.inr (henv k).2.2⟩)
        ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
    · exact freeIn_fRelSig
        (Or.inr (hA _ (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])))
        (Or.inl (by simp)) (Or.inl (by simp)) (Or.inr hout.2.2)
  | mul e1 e2 ih1 ih2 =>
    simp only [compileDiophExpr]
    apply freeIn_exList
    apply freeIn_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact freeIn_fElemN (fun v hv => Or.inr (hA v hv))
        (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fElemN (fun v hv => Or.inr (hA v hv))
        (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact ih1 (fun v hv => Or.inr (hA v hv))
        (fun k => ⟨Or.inr (henv k).1, Or.inr (henv k).2.1, Or.inr (henv k).2.2⟩)
        ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
    · exact ih2 (fun v hv => Or.inr (hA v hv))
        (fun k => ⟨Or.inr (henv k).1, Or.inr (henv k).2.1, Or.inr (henv k).2.2⟩)
        ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
    · exact freeIn_fRelSig
        (Or.inr (hA _ (by simp [AssignParams.vars, AssignParams.allTags, TagPair.vars])))
        (Or.inl (by simp)) (Or.inl (by simp)) (Or.inr hout.2.2)

/-- Generate `k` consecutive triples starting at `base`. -/
def mkTriples (base : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | k + 1 => (base, base + 1, base + 2) :: mkTriples (base + 3) k

def triplesVars (ts : List (Nat × Nat × Nat)) : List Nat :=
  ts.flatMap fun t => [t.1, t.2.1, t.2.2]

theorem mem_triplesVars_of_mem {ts : List (Nat × Nat × Nat)} {t : Nat × Nat × Nat} (ht : t ∈ ts) :
    t.1 ∈ triplesVars ts ∧ t.2.1 ∈ triplesVars ts ∧ t.2.2 ∈ triplesVars ts := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [triplesVars, List.mem_flatMap] <;> exact ⟨t, ht, by simp⟩

/--
  Compile a Diophantine equation `∃ w⃗ ∈ N, lhs(inputs, w⃗) = rhs(inputs, w⃗)` into
  a literal pure-`{≤}` `InSigma 2` formula!
-/
def fDiophEq (A : AssignParams) (spec : DiophEqSpec)
    (inputs : List (Nat × Nat × Nat)) (s : Nat) : Formula :=
  let wits := mkTriples s spec.numWits
  let s1 := s + 3 * spec.numWits
  let val := (s1, s1 + 1, s1 + 2)
  let allInputs := inputs ++ wits
  let env : Nat → Nat × Nat × Nat := fun k =>
    match allInputs[k]? with
    | some t => t
    | none => (A.n0_0, A.n0_1, A.n0_2)
  let (φLhs, s2) := compileDiophExpr A env spec.lhs val (s1 + 3)
  let (φRhs, s3) := compileDiophExpr A env spec.rhs val s2
  let witElems := wits.map fun t => fElemN A t.1 t.2.1 t.2.2 s3
  exList (triplesVars wits ++ [val.1, val.2.1, val.2.2])
    (andList ([fElemN A val.1 val.2.1 val.2.2 (s3 + 11), φLhs, φRhs] ++ witElems))

theorem inSigma2_fDiophEq (A : AssignParams) (spec : DiophEqSpec)
    (inputs : List (Nat × Nat × Nat)) (s : Nat) :
    InSigma 2 (fDiophEq A spec inputs s) := by
  simp only [fDiophEq]
  apply inSigma_exList
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
  rcases hφ with (rfl | rfl | rfl) | ⟨t, _, rfl⟩
  · exact inSigma2_elemN _ _ _ _ _
  · exact inSigma2_compileDiophExpr _ _ _ _ _
  · exact inSigma2_compileDiophExpr _ _ _ _ _
  · exact inSigma2_elemN _ _ _ _ _

theorem freeIn_fDiophEq {A : AssignParams} {spec : DiophEqSpec}
    {inputs : List (Nat × Nat × Nat)} {s : Nat} {P : Nat → Prop}
    (hA : ∀ v ∈ A.vars, P v)
    (hin : ∀ t ∈ inputs, P t.1 ∧ P t.2.1 ∧ P t.2.2) :
    FreeIn (fDiophEq A spec inputs s) P := by
  simp only [fDiophEq]
  apply freeIn_exList
  let wits := mkTriples s spec.numWits
  let s1 := s + 3 * spec.numWits
  let val := (s1, s1 + 1, s1 + 2)
  have henv : ∀ k : Nat,
      let allInputs := inputs ++ wits
      let t := match allInputs[k]? with | some t => t | none => (A.n0_0, A.n0_1, A.n0_2)
      (t.1 ∈ triplesVars wits ++ [val.1, val.2.1, val.2.2] ∨ P t.1) ∧
      (t.2.1 ∈ triplesVars wits ++ [val.1, val.2.1, val.2.2] ∨ P t.2.1) ∧
      (t.2.2 ∈ triplesVars wits ++ [val.1, val.2.1, val.2.2] ∨ P t.2.2) := by
    intro k
    dsimp only
    cases hget : (inputs ++ wits)[k]? with
    | none =>
      refine ⟨Or.inr (hA _ (by simp [AssignParams.vars])),
              Or.inr (hA _ (by simp [AssignParams.vars])),
              Or.inr (hA _ (by simp [AssignParams.vars]))⟩
    | some t =>
      have hmem : t ∈ inputs ++ wits := List.mem_of_getElem? hget
      rcases List.mem_append.mp hmem with h1 | h2
      · have hp := hin t h1
        exact ⟨Or.inr hp.1, Or.inr hp.2.1, Or.inr hp.2.2⟩
      · have hw := mem_triplesVars_of_mem h2
        exact ⟨Or.inl (List.mem_append_left _ hw.1),
               Or.inl (List.mem_append_left _ hw.2.1),
               Or.inl (List.mem_append_left _ hw.2.2)⟩
  have hval : (val.1 ∈ triplesVars wits ++ [val.1, val.2.1, val.2.2] ∨ P val.1) ∧
      (val.2.1 ∈ triplesVars wits ++ [val.1, val.2.1, val.2.2] ∨ P val.2.1) ∧
      (val.2.2 ∈ triplesVars wits ++ [val.1, val.2.1, val.2.2] ∨ P val.2.2) :=
    ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
  apply freeIn_andList
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
  rcases hφ with (rfl | rfl | rfl) | ⟨t, ht, rfl⟩
  · exact freeIn_fElemN (fun v hv => Or.inr (hA v hv)) hval.1 hval.2.1 hval.2.2
  · exact freeIn_compileDiophExpr (fun v hv => Or.inr (hA v hv)) henv hval
  · exact freeIn_compileDiophExpr (fun v hv => Or.inr (hA v hv)) henv hval
  · have hw := mem_triplesVars_of_mem ht
    exact freeIn_fElemN (fun v hv => Or.inr (hA v hv))
      (Or.inl (List.mem_append_left _ hw.1))
      (Or.inl (List.mem_append_left _ hw.2.1))
      (Or.inl (List.mem_append_left _ hw.2.2))

/-! ### 5. Complete Named `Pi_3` Axiom Suite for `Assign(A, mrdp)` -/

/-- Binary complementarity on atom pairs `(a0,b0) × (a1,b1)` (`InPi 3`). -/
def axComp2 (a0 b0 a1 b1 : Nat) (t : TagPair) (s : Nat) : Formula :=
  let x0 := s; let x1 := s + 1
  allList [x0, x1]
    (imp (and (fInAtom x0 a0 b0 (s + 2) (s + 3) (s + 4))
              (fInAtom x1 a1 b1 (s + 5) (s + 6) (s + 7)))
         (and (imp (fRel2Pi t.pos x0 x1 (s + 8)) (fRel2Sig t.neg x0 x1 (s + 9)))
              (imp (fRel2Sig t.neg x0 x1 (s + 10)) (fRel2Pi t.pos x0 x1 (s + 11)))))

/-- Ternary complementarity on atom triples `(a0,b0) × (a1,b1) × (a2,b2)` (`InPi 3`). -/
def axComp3 (a0 b0 a1 b1 a2 b2 : Nat) (t : TagPair) (s : Nat) : Formula :=
  let x0 := s; let x1 := s + 1; let x2 := s + 2
  allList [x0, x1, x2]
    (imp (andList [
            fInAtom x0 a0 b0 (s + 3) (s + 4) (s + 5),
            fInAtom x1 a1 b1 (s + 6) (s + 7) (s + 8),
            fInAtom x2 a2 b2 (s + 9) (s + 10) (s + 11)])
         (and (imp (fRelPi t.pos x0 x1 x2 (s + 12)) (fRelSig t.neg x0 x1 x2 (s + 13)))
              (imp (fRelSig t.neg x0 x1 x2 (s + 14)) (fRelPi t.pos x0 x1 x2 (s + 15)))))

/-- Copy bijection axioms (totality, surjectivity, functionality, injectivity) (`InPi 3`). -/
def axCopyBij (a0 b0 a1 b1 : Nat) (t : TagPair) (s : Nat) : Formula :=
  let x := s; let y := s + 1; let z := s + 2
  andList [
    all x (imp (fInAtom x a0 b0 (s + 3) (s + 4) (s + 5))
               (ex y (and (fInAtom y a1 b1 (s + 6) (s + 7) (s + 8))
                          (fRel2Sig t.neg x y (s + 9))))),
    all y (imp (fInAtom y a1 b1 (s + 10) (s + 11) (s + 12))
               (ex x (and (fInAtom x a0 b0 (s + 13) (s + 14) (s + 15))
                          (fRel2Sig t.neg x y (s + 16))))),
    allList [x, y, z]
      (imp (andList [fInAtom x a0 b0 (s + 17) (s + 18) (s + 19),
                     fInAtom y a1 b1 (s + 20) (s + 21) (s + 22),
                     fInAtom z a1 b1 (s + 23) (s + 24) (s + 25),
                     fRel2Sig t.neg x y (s + 26),
                     fRel2Sig t.neg x z (s + 27)])
           (fEq y z)),
    allList [x, y, z]
      (imp (andList [fInAtom x a0 b0 (s + 28) (s + 29) (s + 30),
                     fInAtom y a0 b0 (s + 31) (s + 32) (s + 33),
                     fInAtom z a1 b1 (s + 34) (s + 35) (s + 36),
                     fRel2Sig t.neg x z (s + 37),
                     fRel2Sig t.neg y z (s + 38)])
           (fEq x y))
  ]

/-- Distinguished constants `0_N, 1_N ∈ N`, `Succ(0_N, 1_N)`, `z_0 ∈ M`, `∀m∈N ¬Mem(m, z_0)` (`InPi 3`). -/
def axConstants (A : AssignParams) (s : Nat) : Formula :=
  let m0 := s; let m1 := s + 1; let m2 := s + 2
  andList [
    fElemN A A.n0_0 A.n0_1 A.n0_2 (s + 3),
    fElemN A A.n1_0 A.n1_1 A.n1_2 (s + 14),
    fRel2Pi A.tSucc.pos A.n0_0 A.n1_1 (s + 25),
    fElemM A A.z0_0 A.z0_1 A.z0_2 (s + 26),
    allList [m0, m1, m2]
      (imp (fElemN A m0 m1 m2 (s + 37)) (neg (fRel2Sig A.tMem.neg m0 A.z0_1 (s + 48))))
  ]

/-- All 22 complementarity axioms covering every single `TagPair` in `AssignParams` (`InPi 3`). -/
def axAllComp (A : AssignParams) (s : Nat) : Formula :=
  andList [
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.p01      (s + 0),
    axComp2 A.aM0 A.bM0 A.aM1 A.bM1 A.p01      (s + 20),
    axComp2 A.aN0 A.bN0 A.aN2 A.bN2 A.p02      (s + 40),
    axComp2 A.aM0 A.bM0 A.aM2 A.bM2 A.p02      (s + 60),
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.tSucc    (s + 80),
    axComp3 A.aN0 A.bN0 A.aN1 A.bN1 A.aN2 A.bN2 A.tAdd  (s + 100),
    axComp3 A.aN0 A.bN0 A.aN1 A.bN1 A.aN2 A.bN2 A.tMul  (s + 120),
    axComp3 A.aN0 A.bN0 A.aN1 A.bN1 A.aN2 A.bN2 A.tPair (s + 140),
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.tLtN     (s + 160),
    axComp2 A.aN0 A.bN0 A.aM1 A.bM1 A.tMem     (s + 180),
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.tBit     (s + 200),
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.tLen     (s + 220),
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.tKleene0 (s + 240),
    axComp2 A.aN0 A.bN0 A.aN1 A.bN1 A.tKleene1 (s + 260),
    axComp2 A.aM0 A.bM0 A.aN1 A.bN1 A.tInit    (s + 280),
    axComp2 A.aM0 A.bM0 A.aN1 A.bN1 A.tVal0    (s + 300),
    axComp2 A.aM0 A.bM0 A.aN1 A.bN1 A.tVal1    (s + 320),
    axComp2 A.aM0 A.bM0 A.aM1 A.bM1 A.tJump    (s + 340),
    axComp3 A.aM0 A.bM0 A.aM1 A.bM1 A.aM2 A.bM2 A.tJoin (s + 360),
    axComp2 A.aM0 A.bM0 A.aN1 A.bN1 A.tTot     (s + 380),
    axComp3 A.aM0 A.bM0 A.aN1 A.bN1 A.aM2 A.bM2 A.tComp (s + 400),
    axComp2 A.aM0 A.bM0 A.aM1 A.bM1 A.tRed     (s + 420)
  ]

/-- All 4 copy-bijection blocks (`p01, p02` on `N` and `M`) (`InPi 3`). -/
def axAllCopyBij (A : AssignParams) (s : Nat) : Formula :=
  andList [
    axCopyBij A.aN0 A.bN0 A.aN1 A.bN1 A.p01 (s + 0),
    axCopyBij A.aN0 A.bN0 A.aN2 A.bN2 A.p02 (s + 40),
    axCopyBij A.aM0 A.bM0 A.aM1 A.bM1 A.p01 (s + 80),
    axCopyBij A.aM0 A.bM0 A.aM2 A.bM2 A.p02 (s + 120)
  ]

/-- Full Robinson arithmetic `Q^+` + `<_N` + Cantor pairing `tPair` (`InPi 3`). -/
def axQPlusAndPair (A : AssignParams) (s : Nat) : Formula :=
  let x0 := s;      let x1 := s + 1;  let x2 := s + 2
  let y0 := s + 3;  let y1 := s + 4;  let y2 := s + 5
  let z0 := s + 6;  let z1 := s + 7;  let z2 := s + 8
  let u0 := s + 9;  let u1 := s + 10; let u2 := s + 11
  let v0 := s + 12; let v1 := s + 13; let v2 := s + 14
  andList [
    -- Succ totality
    allList [x0, x1, x2]
      (imp (fElemN A x0 x1 x2 (s + 20))
           (exList [y0, y1, y2] (and (fElemN A y0 y1 y2 (s + 31)) (fRel2Sig A.tSucc.neg x0 y1 (s + 42))))),
    -- Succ functionality
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2]
      (imp (andList [fElemN A x0 x1 x2 (s + 43), fElemN A y0 y1 y2 (s + 54), fElemN A z0 z1 z2 (s + 65),
                     fRel2Sig A.tSucc.neg x0 y1 (s + 76), fRel2Sig A.tSucc.neg x0 z1 (s + 77)])
           (fEq y0 z0)),
    -- Succ injectivity
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2]
      (imp (andList [fElemN A x0 x1 x2 (s + 78), fElemN A y0 y1 y2 (s + 89), fElemN A z0 z1 z2 (s + 100),
                     fRel2Sig A.tSucc.neg x0 z1 (s + 111), fRel2Sig A.tSucc.neg y0 z1 (s + 112)])
           (fEq x0 y0)),
    -- Succ never zero
    allList [x0, x1, x2, y0, y1, y2]
      (imp (andList [fElemN A x0 x1 x2 (s + 113), fElemN A y0 y1 y2 (s + 124),
                     fRel2Sig A.tSucc.neg x0 y1 (s + 135)])
           (neg (fEq y0 A.n0_0))),
    -- Predecessor exists for nonzero
    allList [x0, x1, x2]
      (imp (and (fElemN A x0 x1 x2 (s + 136)) (neg (fEq x0 A.n0_0)))
           (exList [y0, y1, y2] (and (fElemN A y0 y1 y2 (s + 147)) (fRel2Sig A.tSucc.neg y0 x1 (s + 158))))),
    -- Add totality
    allList [x0, x1, x2, y0, y1, y2]
      (imp (and (fElemN A x0 x1 x2 (s + 159)) (fElemN A y0 y1 y2 (s + 170)))
           (exList [z0, z1, z2] (and (fElemN A z0 z1 z2 (s + 181)) (fRelSig A.tAdd.neg x0 y1 z2 (s + 192))))),
    -- Add functionality
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2]
      (imp (andList [fElemN A x0 x1 x2 (s + 193), fElemN A y0 y1 y2 (s + 204),
                     fElemN A z0 z1 z2 (s + 215), fElemN A u0 u1 u2 (s + 226),
                     fRelSig A.tAdd.neg x0 y1 z2 (s + 237), fRelSig A.tAdd.neg x0 y1 u2 (s + 238)])
           (fEq z0 u0)),
    -- 0 + x = x and x + 0 = x
    allList [x0, x1, x2]
      (imp (fElemN A x0 x1 x2 (s + 239))
           (and (fRelPi A.tAdd.pos A.n0_0 x1 x2 (s + 250))
                (fRelPi A.tAdd.pos x0 A.n0_1 x2 (s + 251)))),
    -- Add(x, y, z) ∧ Succ(x, u) ∧ Succ(z, v) → Add(u, y, v)
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2, v0, v1, v2]
      (imp (andList [fElemN A x0 x1 x2 (s + 252), fElemN A y0 y1 y2 (s + 263),
                     fElemN A z0 z1 z2 (s + 274), fElemN A u0 u1 u2 (s + 285),
                     fElemN A v0 v1 v2 (s + 296),
                     fRelSig A.tAdd.neg x0 y1 z2 (s + 307),
                     fRel2Sig A.tSucc.neg x0 u1 (s + 308),
                     fRel2Sig A.tSucc.neg z0 v1 (s + 309)])
           (fRelPi A.tAdd.pos u0 y1 v2 (s + 310))),
    -- Add(x, y, z) ∧ Succ(y, u) ∧ Succ(z, v) → Add(x, u, v)
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2, v0, v1, v2]
      (imp (andList [fElemN A x0 x1 x2 (s + 311), fElemN A y0 y1 y2 (s + 322),
                     fElemN A z0 z1 z2 (s + 333), fElemN A u0 u1 u2 (s + 344),
                     fElemN A v0 v1 v2 (s + 355),
                     fRelSig A.tAdd.neg x0 y1 z2 (s + 366),
                     fRel2Sig A.tSucc.neg y0 u1 (s + 367),
                     fRel2Sig A.tSucc.neg z0 v1 (s + 368)])
           (fRelPi A.tAdd.pos x0 u1 v2 (s + 369))),
    -- Mul totality
    allList [x0, x1, x2, y0, y1, y2]
      (imp (and (fElemN A x0 x1 x2 (s + 370)) (fElemN A y0 y1 y2 (s + 381)))
           (exList [z0, z1, z2] (and (fElemN A z0 z1 z2 (s + 392)) (fRelSig A.tMul.neg x0 y1 z2 (s + 403))))),
    -- Mul functionality
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2]
      (imp (andList [fElemN A x0 x1 x2 (s + 404), fElemN A y0 y1 y2 (s + 415),
                     fElemN A z0 z1 z2 (s + 426), fElemN A u0 u1 u2 (s + 437),
                     fRelSig A.tMul.neg x0 y1 z2 (s + 448), fRelSig A.tMul.neg x0 y1 u2 (s + 449)])
           (fEq z0 u0)),
    -- x * 0 = 0
    allList [x0, x1, x2]
      (imp (fElemN A x0 x1 x2 (s + 450))
           (fRelPi A.tMul.pos x0 A.n0_1 A.n0_2 (s + 461))),
    -- Mul(x, y, z) ∧ Succ(y, u) ∧ Add(z, x, v) → Mul(x, u, v)
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2, v0, v1, v2]
      (imp (andList [fElemN A x0 x1 x2 (s + 462), fElemN A y0 y1 y2 (s + 473),
                     fElemN A z0 z1 z2 (s + 484), fElemN A u0 u1 u2 (s + 495),
                     fElemN A v0 v1 v2 (s + 506),
                     fRelSig A.tMul.neg x0 y1 z2 (s + 517),
                     fRel2Sig A.tSucc.neg y0 u1 (s + 518),
                     fRelSig A.tAdd.neg z0 x1 v2 (s + 519)])
           (fRelPi A.tMul.pos x0 u1 v2 (s + 520))),
    -- <_N soundness: x <_N y → ∃d ∈ N (d ≠ 0 ∧ Add(x, d, y))
    allList [x0, x1, x2, y0, y1, y2]
      (imp (andList [fElemN A x0 x1 x2 (s + 521), fElemN A y0 y1 y2 (s + 532),
                     fRel2Sig A.tLtN.neg x0 y1 (s + 543)])
           (exList [z0, z1, z2]
             (andList [fElemN A z0 z1 z2 (s + 544), neg (fEq z0 A.n0_0),
                       fRelSig A.tAdd.neg x0 z1 y2 (s + 555)]))),
    -- <_N completeness: d ≠ 0 ∧ Add(x, d, y) → x <_N y
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2]
      (imp (andList [fElemN A x0 x1 x2 (s + 556), fElemN A y0 y1 y2 (s + 567),
                     fElemN A z0 z1 z2 (s + 578), neg (fEq z0 A.n0_0),
                     fRelSig A.tAdd.neg x0 z1 y2 (s + 589)])
           (fRel2Pi A.tLtN.pos x0 y1 (s + 590))),
    -- Cantor Pairing tPair totality, functionality, and exact polynomial 2z = (x+y)(x+y+1) + 2y
    allList [x0, x1, x2, y0, y1, y2]
      (imp (and (fElemN A x0 x1 x2 (s + 591)) (fElemN A y0 y1 y2 (s + 602)))
           (exList [z0, z1, z2] (and (fElemN A z0 z1 z2 (s + 613)) (fRelSig A.tPair.neg x0 y1 z2 (s + 624))))),
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, u0, u1, u2]
      (imp (andList [fElemN A x0 x1 x2 (s + 625), fElemN A y0 y1 y2 (s + 636),
                     fElemN A z0 z1 z2 (s + 647), fElemN A u0 u1 u2 (s + 658),
                     fRelSig A.tPair.neg x0 y1 z2 (s + 669), fRelSig A.tPair.neg x0 y1 u2 (s + 670)])
           (fEq z0 u0)),
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2]
      (imp (andList [fElemN A x0 x1 x2 (s + 671), fElemN A y0 y1 y2 (s + 682),
                     fElemN A z0 z1 z2 (s + 693), fRelSig A.tPair.neg x0 y1 z2 (s + 704)])
           (fDiophEq A cantorPairSpec [(x0, x1, x2), (y0, y1, y2), (z0, z1, z2)] (s + 705)))
  ]

/-- MRDP Diophantine soundness (`R_sig → posEq`) and completeness (`¬R_pi → negEq`) for a binary `N×N` relation (`InPi 3`). -/
def axMrdpBin (A : AssignParams) (t : TagPair) (posSpec negSpec : DiophEqSpec) (s : Nat) : Formula :=
  let a0 := s; let a1 := s + 1; let a2 := s + 2
  let b0 := s + 3; let b1 := s + 4; let b2 := s + 5
  andList [
    allList [a0, a1, a2, b0, b1, b2]
      (imp (andList [fElemN A a0 a1 a2 (s + 6), fElemN A b0 b1 b2 (s + 17),
                     fRel2Sig t.neg a0 b1 (s + 28)])
           (fDiophEq A posSpec [(a0, a1, a2), (b0, b1, b2)] (s + 29))),
    allList [a0, a1, a2, b0, b1, b2]
      (imp (andList [fElemN A a0 a1 a2 (s + 6), fElemN A b0 b1 b2 (s + 17),
                     neg (fRel2Pi t.pos a0 b1 (s + 28))])
           (fDiophEq A negSpec [(a0, a1, a2), (b0, b1, b2)] (s + 29)))
  ]

/-- All 4 MRDP primitive-recursive verification blocks (`Bit`, `Len`, `Kleene0`, `Kleene1`) (`InPi 3`). -/
def axAllMrdp (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat) : Formula :=
  andList [
    axMrdpBin A A.tBit     mrdp.bitPos     mrdp.bitNeg     (s + 0),
    axMrdpBin A A.tLen     mrdp.lenPos     mrdp.lenNeg     (s + 0),
    axMrdpBin A A.tKleene0 mrdp.kleene0Pos mrdp.kleene0Neg (s + 0),
    axMrdpBin A A.tKleene1 mrdp.kleene1Pos mrdp.kleene1Neg (s + 0)
  ]

/-- Second-order induction on `N^(0)` over all Spector exact pairs `(u, v)` (`InPi 3`). -/
def axInduction2nd (A : AssignParams) (s : Nat) : Formula :=
  let u := s; let v := s + 1
  let n0 := s + 2; let n1 := s + 3; let n2 := s + 4
  let k0 := s + 5; let k1 := s + 6; let k2 := s + 7
  let m0 := s + 8; let m1 := s + 9; let m2 := s + 10
  let indStep :=
    allList [k0, k1, k2, m0, m1, m2]
      (imp (andList [
              fElemN A k0 k1 k2 (s + 11),
              fElemN A m0 m1 m2 (s + 22),
              fRel2Sig A.tSucc.neg k0 m1 (s + 33),
              fInIdeal k0 u v])
           (fInIdeal m0 u v))
  allList [u, v, n0, n1, n2]
    (imp (and (fInIdeal A.n0_0 u v) indStep)
         (imp (fElemN A n0 n1 n2 (s + 34)) (fInIdeal n0 u v)))

/-- Anti-cheat independence axioms for `U(n0, w)` (`InPi 3`). -/
def axIndepU (A : AssignParams) (s : Nat) : Formula :=
  let n0 := s; let n1 := s + 1; let n2 := s + 2
  let k0 := s + 3; let k1 := s + 4; let k2 := s + 5
  let w1 := s + 6; let w2 := s + 7
  andList [
    allList [n0, n1, n2]
      (imp (fElemN A n0 n1 n2 (s + 8))
           (ex w1 (and (fInIdeal w1 A.aL A.bL)
                       (fBridgeGraph A.bpU n0 w1 (s + 19) (s + 20) (s + 21) (s + 22) (s + 23) (s + 24) (s + 25))))),
    allList [k0, k1, k2, n0, n1, n2, w1, w2]
      (imp (andList [
              fElemN A k0 k1 k2 (s + 26),
              fElemN A n0 n1 n2 (s + 37),
              fInIdeal w1 A.aL A.bL,
              fInIdeal w2 A.aL A.bL,
              fRel2Sig A.tLtN.neg k0 n1 (s + 48),
              fBridgeGraph A.bpU k0 w1 (s + 49) (s + 50) (s + 51) (s + 52) (s + 53) (s + 54) (s + 55),
              fBridgeGraph A.bpU n0 w2 (s + 56) (s + 57) (s + 58) (s + 59) (s + 60) (s + 61) (s + 62)])
           (and (le k0 w2) (le w1 w2))),
    allList [n0, n1, n2, w1]
      (imp (andList [
              fElemN A n0 n1 n2 (s + 63),
              fInIdeal w1 A.aL A.bL,
              fBridgeGraph A.bpU n0 w1 (s + 74) (s + 75) (s + 76) (s + 77) (s + 78) (s + 79) (s + 80)])
           (neg (le n0 w1)))
  ]

/-- Full Skolemized `ACA_0` axioms: `Init`, `Val0`, `Val1`, `Jump`, `Join`, `Tot`, `Comp`, `Red` (`InPi 3`). -/
def axACA0 (A : AssignParams) (s : Nat) : Formula :=
  let x0 := s;      let x1 := s + 1;  let x2 := s + 2
  let y0 := s + 3;  let y1 := s + 4;  let y2 := s + 5
  let z0 := s + 6;  let z1 := s + 7;  let z2 := s + 8
  let a0 := s + 9;  let a1 := s + 10; let a2 := s + 11
  let b0 := s + 12; let b1 := s + 13; let b2 := s + 14
  let c0 := s + 15; let c1 := s + 16; let c2 := s + 17
  let d0 := s + 18; let d1 := s + 19; let d2 := s + 20
  let initAnt :=
    allList [c0, c1, c2]
      (imp (andList [fElemN A c0 c1 c2 (s + 30), fRel2Sig A.tLtN.neg c0 b1 (s + 41)])
           (fIff2Delta1Pi1 A.tBit.pos A.tBit.neg a0 c1 A.tMem.pos A.tMem.neg c0 x1
             (s + 42) (s + 43) (s + 44) (s + 45)))
  let totAnt :=
    allList [b0, b1, b2, c0, c1, c2]
      (imp (andList [fElemN A b0 b1 b2 (s + 50), fElemN A c0 c1 c2 (s + 61),
                     fRelSig A.tPair.neg a0 b1 c2 (s + 72)])
           (or (fRel2Pi A.tVal0.pos x0 c1 (s + 73)) (fRel2Pi A.tVal1.pos x0 c1 (s + 74))))
  andList [
    -- Init(X, σ) soundness (Pi_2)
    allList [x0, x1, x2, a0, a1, a2, b0, b1, b2, c0, c1, c2]
      (imp (andList [fElemM A x0 x1 x2 (s + 80), fElemN A a0 a1 a2 (s + 91),
                     fElemN A b0 b1 b2 (s + 102), fElemN A c0 c1 c2 (s + 113),
                     fRel2Sig A.tInit.neg x0 a1 (s + 124),
                     fRel2Sig A.tLen.neg a0 b1 (s + 125),
                     fRel2Sig A.tLtN.neg c0 b1 (s + 126)])
           (fIff2Delta1Pi1 A.tBit.pos A.tBit.neg a0 c1 A.tMem.pos A.tMem.neg c0 x1
             (s + 127) (s + 128) (s + 129) (s + 130))),
    -- Init(X, σ) completeness (Pi_3)
    allList [x0, x1, x2, a0, a1, a2, b0, b1, b2]
      (imp (andList [fElemM A x0 x1 x2 (s + 131), fElemN A a0 a1 a2 (s + 142),
                     fElemN A b0 b1 b2 (s + 153), fRel2Sig A.tLen.neg a0 b1 (s + 164), initAnt])
           (fRel2Sig A.tInit.neg x0 a1 (s + 165))),
    -- Val0 soundness (Pi_3): Val0(X, p) → ∃σ,t,q (Pair(σ,t,q) ∧ Init(X,σ) ∧ Kleene0(p,q))
    allList [x0, x1, x2, a0, a1, a2]
      (imp (andList [fElemM A x0 x1 x2 (s + 166), fElemN A a0 a1 a2 (s + 177),
                     fRel2Sig A.tVal0.neg x0 a1 (s + 188)])
           (exList [b0, b1, b2, c0, c1, c2, d0, d1, d2]
             (andList [fElemN A b0 b1 b2 (s + 189), fElemN A c0 c1 c2 (s + 200),
                       fElemN A d0 d1 d2 (s + 211),
                       fRelSig A.tPair.neg b0 c1 d2 (s + 222),
                       fRel2Sig A.tInit.neg x0 b1 (s + 223),
                       fRel2Sig A.tKleene0.neg a0 d1 (s + 224)]))),
    -- Val0 completeness (Pi_2)
    allList [x0, x1, x2, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
      (imp (andList [fElemM A x0 x1 x2 (s + 225), fElemN A a0 a1 a2 (s + 236),
                     fElemN A b0 b1 b2 (s + 247), fElemN A c0 c1 c2 (s + 258),
                     fElemN A d0 d1 d2 (s + 269),
                     fRelSig A.tPair.neg b0 c1 d2 (s + 280),
                     fRel2Sig A.tInit.neg x0 b1 (s + 281),
                     fRel2Sig A.tKleene0.neg a0 d1 (s + 282)])
           (fRel2Pi A.tVal0.pos x0 a1 (s + 283))),
    -- Val1 soundness (Pi_3)
    allList [x0, x1, x2, a0, a1, a2]
      (imp (andList [fElemM A x0 x1 x2 (s + 284), fElemN A a0 a1 a2 (s + 295),
                     fRel2Sig A.tVal1.neg x0 a1 (s + 306)])
           (exList [b0, b1, b2, c0, c1, c2, d0, d1, d2]
             (andList [fElemN A b0 b1 b2 (s + 307), fElemN A c0 c1 c2 (s + 318),
                       fElemN A d0 d1 d2 (s + 329),
                       fRelSig A.tPair.neg b0 c1 d2 (s + 340),
                       fRel2Sig A.tInit.neg x0 b1 (s + 341),
                       fRel2Sig A.tKleene1.neg a0 d1 (s + 342)]))),
    -- Val1 completeness (Pi_2)
    allList [x0, x1, x2, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
      (imp (andList [fElemM A x0 x1 x2 (s + 343), fElemN A a0 a1 a2 (s + 354),
                     fElemN A b0 b1 b2 (s + 365), fElemN A c0 c1 c2 (s + 376),
                     fElemN A d0 d1 d2 (s + 387),
                     fRelSig A.tPair.neg b0 c1 d2 (s + 398),
                     fRel2Sig A.tInit.neg x0 b1 (s + 399),
                     fRel2Sig A.tKleene1.neg a0 d1 (s + 400)])
           (fRel2Pi A.tVal1.pos x0 a1 (s + 401))),
    -- Jump totality (Pi_3)
    allList [x0, x1, x2]
      (imp (fElemM A x0 x1 x2 (s + 402))
           (exList [y0, y1, y2] (and (fElemM A y0 y1 y2 (s + 413)) (fRel2Sig A.tJump.neg x0 y1 (s + 424))))),
    -- Jump correctness (Pi_2): Jump(X, Y) ∧ Pair(e, e, p) → (e ∈ Y ↔ Val0(X, p) ∨ Val1(X, p))
    allList [x0, x1, x2, y0, y1, y2, a0, a1, a2, b0, b1, b2]
      (imp (andList [fElemM A x0 x1 x2 (s + 425), fElemM A y0 y1 y2 (s + 436),
                     fElemN A a0 a1 a2 (s + 447), fElemN A b0 b1 b2 (s + 458),
                     fRel2Sig A.tJump.neg x0 y1 (s + 469),
                     fRelSig A.tPair.neg a0 a1 b2 (s + 470)])
           (and (imp (fRel2Sig A.tMem.neg a0 y1 (s + 471))
                     (or (fRel2Pi A.tVal0.pos x0 b1 (s + 472)) (fRel2Pi A.tVal1.pos x0 b1 (s + 473))))
                (imp (or (fRel2Sig A.tVal0.neg x0 b1 (s + 474)) (fRel2Sig A.tVal1.neg x0 b1 (s + 475)))
                     (fRel2Pi A.tMem.pos a0 y1 (s + 476))))),
    -- Join totality (Pi_3)
    allList [x0, x1, x2, y0, y1, y2]
      (imp (and (fElemM A x0 x1 x2 (s + 477)) (fElemM A y0 y1 y2 (s + 488)))
           (exList [z0, z1, z2] (and (fElemM A z0 z1 z2 (s + 499)) (fRelSig A.tJoin.neg x0 y1 z2 (s + 510))))),
    -- Join correctness (Pi_2): Join(X,Y,Z) ∧ Add(n,n,e) ∧ Succ(e,o) → (e∈Z ↔ n∈X) ∧ (o∈Z ↔ n∈Y)
    allList [x0, x1, x2, y0, y1, y2, z0, z1, z2, a0, a1, a2, b0, b1, b2, c0, c1, c2]
      (imp (andList [fElemM A x0 x1 x2 (s + 511), fElemM A y0 y1 y2 (s + 522),
                     fElemM A z0 z1 z2 (s + 533), fElemN A a0 a1 a2 (s + 544),
                     fElemN A b0 b1 b2 (s + 555), fElemN A c0 c1 c2 (s + 566),
                     fRelSig A.tJoin.neg x0 y1 z2 (s + 577),
                     fRelSig A.tAdd.neg a0 a1 b2 (s + 578),
                     fRel2Sig A.tSucc.neg b0 c1 (s + 579)])
           (and (fIff2Delta1Pi1 A.tMem.pos A.tMem.neg b0 z1 A.tMem.pos A.tMem.neg a0 x1
                  (s + 580) (s + 581) (s + 582) (s + 583))
                (fIff2Delta1Pi1 A.tMem.pos A.tMem.neg c0 z1 A.tMem.pos A.tMem.neg a0 y1
                  (s + 584) (s + 585) (s + 586) (s + 587)))),
    -- Tot soundness (Pi_2)
    allList [x0, x1, x2, a0, a1, a2, b0, b1, b2, c0, c1, c2]
      (imp (andList [fElemM A x0 x1 x2 (s + 588), fElemN A a0 a1 a2 (s + 599),
                     fElemN A b0 b1 b2 (s + 610), fElemN A c0 c1 c2 (s + 621),
                     fRel2Sig A.tTot.neg x0 a1 (s + 632),
                     fRelSig A.tPair.neg a0 b1 c2 (s + 633)])
           (or (fRel2Pi A.tVal0.pos x0 c1 (s + 634)) (fRel2Pi A.tVal1.pos x0 c1 (s + 635)))),
    -- Tot completeness (Pi_3)
    allList [x0, x1, x2, a0, a1, a2]
      (imp (andList [fElemM A x0 x1 x2 (s + 636), fElemN A a0 a1 a2 (s + 647), totAnt])
           (fRel2Sig A.tTot.neg x0 a1 (s + 658))),
    -- Comp totality (Pi_3): Tot(X, e) → ∃Y ∈ M Comp(X, e, Y)
    allList [x0, x1, x2, a0, a1, a2]
      (imp (andList [fElemM A x0 x1 x2 (s + 659), fElemN A a0 a1 a2 (s + 670),
                     fRel2Sig A.tTot.neg x0 a1 (s + 681)])
           (exList [y0, y1, y2] (and (fElemM A y0 y1 y2 (s + 682)) (fRelSig A.tComp.neg x0 a1 y2 (s + 693))))),
    -- Comp implies Tot (Pi_2)
    allList [x0, x1, x2, a0, a1, a2, y0, y1, y2]
      (imp (andList [fElemM A x0 x1 x2 (s + 694), fElemN A a0 a1 a2 (s + 705),
                     fElemM A y0 y1 y2 (s + 716), fRelSig A.tComp.neg x0 a1 y2 (s + 727)])
           (fRel2Pi A.tTot.pos x0 a1 (s + 728))),
    -- Comp correctness (Pi_2): Comp(X, e, Y) ∧ Pair(e, n, p) → (n ∈ Y ↔ Val1(X, p))
    allList [x0, x1, x2, a0, a1, a2, y0, y1, y2, b0, b1, b2, c0, c1, c2]
      (imp (andList [fElemM A x0 x1 x2 (s + 729), fElemN A a0 a1 a2 (s + 740),
                     fElemM A y0 y1 y2 (s + 751), fElemN A b0 b1 b2 (s + 762),
                     fElemN A c0 c1 c2 (s + 773),
                     fRelSig A.tComp.neg x0 a1 y2 (s + 784),
                     fRelSig A.tPair.neg a0 b1 c2 (s + 785)])
           (fIff2Delta1Pi1 A.tMem.pos A.tMem.neg b0 y1 A.tVal1.pos A.tVal1.neg x0 c1
             (s + 786) (s + 787) (s + 788) (s + 789))),
    -- Red soundness (Pi_3): Red(X, Y) → ∃e ∈ N (Tot(Y, e) ∧ Comp(Y, e, X))
    allList [x0, x1, x2, y0, y1, y2]
      (imp (andList [fElemM A x0 x1 x2 (s + 790), fElemM A y0 y1 y2 (s + 801),
                     fRel2Sig A.tRed.neg x0 y1 (s + 812)])
           (exList [a0, a1, a2]
             (andList [fElemN A a0 a1 a2 (s + 813),
                       fRel2Sig A.tTot.neg y0 a1 (s + 824),
                       fRelSig A.tComp.neg y0 a1 x2 (s + 825)]))),
    -- Red completeness (Pi_2): Tot(Y, e) ∧ Comp(Y, e, X) → Red(X, Y)
    allList [x0, x1, x2, y0, y1, y2, a0, a1, a2]
      (imp (andList [fElemM A x0 x1 x2 (s + 826), fElemM A y0 y1 y2 (s + 837),
                     fElemN A a0 a1 a2 (s + 848),
                     fRel2Sig A.tTot.neg y0 a1 (s + 859),
                     fRelSig A.tComp.neg y0 a1 x2 (s + 860)])
           (fRel2Pi A.tRed.pos x0 y1 (s + 861)))
  ]

/-- Totality of `f` (`∀X∈M ∃d∈I R_F(X0, d)`) (`InPi 3`). -/
def axFTot (A : AssignParams) (s : Nat) : Formula :=
  let x0 := s; let x1 := s + 1; let x2 := s + 2; let d := s + 3
  allList [x0, x1, x2]
    (imp (fElemM A x0 x1 x2 (s + 4))
         (ex d (and (fInIdeal d A.aI A.bI)
                    (fBridgeGraph A.bpF x0 d (s + 15) (s + 16) (s + 17) (s + 18) (s + 19) (s + 20) (s + 21)))))

/-- Surjectivity of `f` (`∀d∈I ∃X∈M R_F(X0, d)`) (`InPi 3`). -/
def axFSurj (A : AssignParams) (s : Nat) : Formula :=
  let d := s; let x0 := s + 1; let x1 := s + 2; let x2 := s + 3
  all d
    (imp (fInIdeal d A.aI A.bI)
         (exList [x0, x1, x2]
           (and (fElemM A x0 x1 x2 (s + 4))
                (fBridgeGraph A.bpF x0 d (s + 15) (s + 16) (s + 17) (s + 18) (s + 19) (s + 20) (s + 21)))))

/-- Order-biconditional of `f` (`InPi 2` ⊆ `InPi 3`). -/
def axFOrder (A : AssignParams) (s : Nat) : Formula :=
  let x0 := s; let x1 := s + 1; let x2 := s + 2
  let y0 := s + 3; let y1 := s + 4; let y2 := s + 5
  let d1 := s + 6; let d2 := s + 7
  allList [x0, x1, x2, y0, y1, y2, d1, d2]
    (imp (andList [
            fElemM A x0 x1 x2 (s + 8),
            fElemM A y0 y1 y2 (s + 19),
            fInIdeal d1 A.aI A.bI,
            fInIdeal d2 A.aI A.bI,
            fBridgeGraph A.bpF x0 d1 (s + 30) (s + 31) (s + 32) (s + 33) (s + 34) (s + 35) (s + 36),
            fBridgeGraph A.bpF y0 d2 (s + 37) (s + 38) (s + 39) (s + 40) (s + 41) (s + 42) (s + 43)])
         (and (imp (fRel2Sig A.tRed.neg x0 y1 (s + 44)) (le d1 d2))
              (imp (le d1 d2) (fRel2Pi A.tRed.pos x0 y1 (s + 45)))))

/--
  Extensionality of `M` (`InPi 3`): two elements of `M` with the same members are equal.
  Without this axiom `Comp`/`Red` are only forced to be SOUND for `≤_T`, not complete
  (`X ≤_T Y` yields some `Z ∈ M` with the same members as `X` and `Red(Z, Y)`, but not
  `Red(X, Y)` itself), so `f` need not be well defined on the degrees `D^M`.
-/
def axMExt (A : AssignParams) (s : Nat) : Formula :=
  let x0 := s;     let x1 := s + 1; let x2 := s + 2
  let y0 := s + 3; let y1 := s + 4; let y2 := s + 5
  let n0 := s + 6; let n1 := s + 7; let n2 := s + 8
  let sameMem :=
    allList [n0, n1, n2]
      (imp (fElemN A n0 n1 n2 (s + 9))
           (fIff2Delta1Pi1 A.tMem.pos A.tMem.neg n0 x1 A.tMem.pos A.tMem.neg n0 y1
             (s + 20) (s + 21) (s + 22) (s + 23)))
  allList [x0, x1, x2, y0, y1, y2]
    (imp (andList [fElemM A x0 x1 x2 (s + 24), fElemM A y0 y1 y2 (s + 35), sameMem])
         (fEq x0 y0))

/--
  **Complete, zero-placeholder `Assign(A, mrdp)` conjunction (`InPi 3`).**
  Every axiom of the Lerman 3-copy coding, `Q^+`, Cantor pairing, MRDP verification,
  anti-cheat standardness, Skolemized `ACA_0`, and the `Σ₂` bridge isomorphism `f`
  is explicitly constructed as a literal `L = {≤}` formula.
-/
def Assign (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat) : Formula :=
  andList [
    axConstants A s,
    axAllComp A s,
    axAllCopyBij A s,
    axQPlusAndPair A s,
    axAllMrdp A mrdp s,
    axInduction2nd A s,
    axIndepU A s,
    axACA0 A s,
    axFTot A s,
    axFSurj A s,
    axFOrder A s,
    axMExt A s
  ]

/-! ### Quantifier-rank (`InPi 3`) proofs for `Assign` -/

theorem inPi3_axComp2 (a0 b0 a1 b1 : Nat) (t : TagPair) (s : Nat) :
    InPi 3 (axComp2 a0 b0 a1 b1 t s) := by
  apply inPi_mono
  apply inPi_allList
  apply inPi_imp
  · exact inSigma_and (inSigma2_inAtom _ _ _ _ _ _) (inSigma2_inAtom _ _ _ _ _ _)
  · apply inPi_and
    · exact inPi_lift (inSigma_imp (inPi1_leJoin2 _ _ _ _) (inSigma1_notLeJoin2 _ _ _ _))
    · exact inPi_mono (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _))

theorem inPi3_axComp3 (a0 b0 a1 b1 a2 b2 : Nat) (t : TagPair) (s : Nat) :
    InPi 3 (axComp3 a0 b0 a1 b1 a2 b2 t s) := by
  apply inPi_mono
  apply inPi_allList
  apply inPi_imp
  · apply inSigma_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> exact inSigma2_inAtom _ _ _ _ _ _
  · apply inPi_and
    · exact inPi_lift (inSigma_imp (inPi1_leJoin3 _ _ _ _ _) (inSigma1_notLeJoin3 _ _ _ _ _))
    · exact inPi_mono (inPi_imp (inSigma1_notLeJoin3 _ _ _ _ _) (inPi1_leJoin3 _ _ _ _ _))

theorem inPi3_axCopyBij (a0 b0 a1 b1 : Nat) (t : TagPair) (s : Nat) :
    InPi 3 (axCopyBij a0 b0 a1 b1 t s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · apply inPi_all
    apply inPi_imp (inSigma_mono (inSigma2_inAtom _ _ _ _ _ _))
    apply inPi_lift
    exact inSigma_ex (inSigma_and (inSigma2_inAtom _ _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)))
  · apply inPi_all
    apply inPi_imp (inSigma_mono (inSigma2_inAtom _ _ _ _ _ _))
    apply inPi_lift
    exact inSigma_ex (inSigma_and (inSigma2_inAtom _ _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)))
  · apply inPi_mono
    apply inPi_allList
    apply inPi_imp
    · apply inSigma_andList
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_inAtom _ _ _ _ _ _
      · exact inSigma2_inAtom _ _ _ _ _ _
      · exact inSigma2_inAtom _ _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · apply inPi_mono
    apply inPi_allList
    apply inPi_imp
    · apply inSigma_andList
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_inAtom _ _ _ _ _ _
      · exact inSigma2_inAtom _ _ _ _ _ _
      · exact inSigma2_inAtom _ _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))

theorem inPi3_axConstants (A : AssignParams) (s : Nat) : InPi 3 (axConstants A s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact inPi_mono (inPi2_elemN _ _ _ _ _)
  · exact inPi_mono (inPi2_elemN _ _ _ _ _)
  · exact inPi_mono (inPi_mono (inPi1_leJoin2 _ _ _ _))
  · exact inPi_mono (inPi2_elemM _ _ _ _ _)
  · apply inPi_mono
    apply inPi_allList
    exact inPi_imp (inSigma2_elemN _ _ _ _ _) (inPi_mono (inPi_neg (inSigma1_notLeJoin2 _ _ _ _)))

theorem inPi3_axAllComp (A : AssignParams) (s : Nat) : InPi 3 (axAllComp A s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact inPi3_axComp2 _ _ _ _ _ _ | exact inPi3_axComp3 _ _ _ _ _ _ _ _

theorem inPi3_axAllCopyBij (A : AssignParams) (s : Nat) : InPi 3 (axAllCopyBij A s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl <;> exact inPi3_axCopyBij _ _ _ _ _ _

theorem inPi3_axQPlusAndPair (A : AssignParams) (s : Nat) : InPi 3 (axQPlusAndPair A s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Succ tot
    exact inPi_allList (inPi_imp (inSigma_mono (inSigma2_elemN _ _ _ _ _))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin2 _ _ _ _))))))
  · -- Succ func
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · -- Succ inj
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · -- Succ nonzero
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi_neg (inSigma0_eq _ _)))
  · -- Pred exists
    exact inPi_allList (inPi_imp
      (inSigma_mono (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma_mono (inSigma_mono (inSigma_neg (inPi0_eq _ _))))))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin2 _ _ _ _))))))
  · -- Add tot
    exact inPi_allList (inPi_imp
      (inSigma_mono (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma2_elemN _ _ _ _ _)))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _))))))
  · -- Add func
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · -- Add zero
    exact inPi_mono (inPi_allList (inPi_imp (inSigma2_elemN _ _ _ _ _)
      (inPi_and (inPi_mono (inPi1_leJoin3 _ _ _ _ _)) (inPi_mono (inPi1_leJoin3 _ _ _ _ _)))))
  · -- Add succ left
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi1_leJoin3 _ _ _ _ _)
  · -- Add succ right
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi1_leJoin3 _ _ _ _ _)
  · -- Mul tot
    exact inPi_allList (inPi_imp
      (inSigma_mono (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma2_elemN _ _ _ _ _)))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _))))))
  · -- Mul func
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · -- Mul zero
    exact inPi_mono (inPi_allList (inPi_imp (inSigma2_elemN _ _ _ _ _) (inPi_mono (inPi1_leJoin3 _ _ _ _ _))))
  · -- Mul succ
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi1_leJoin3 _ _ _ _ _)
  · -- <_N soundness
    apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · apply inPi_lift; apply inSigma_exList; apply inSigma_andList; intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma_mono (inSigma_neg (inPi0_eq _ _)))
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
  · -- <_N completeness
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma_mono (inSigma_neg (inPi0_eq _ _)))
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · -- Pair tot
    exact inPi_allList (inPi_imp
      (inSigma_mono (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma2_elemN _ _ _ _ _)))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _))))))
  · -- Pair func
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · -- Pair Cantor polynomial
    apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_lift (inSigma2_fDiophEq _ _ _ _)

theorem inPi3_axMrdpBin (A : AssignParams) (t : TagPair) (posSpec negSpec : DiophEqSpec) (s : Nat) :
    InPi 3 (axMrdpBin A t posSpec negSpec s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl
  · apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_lift (inSigma2_fDiophEq _ _ _ _)
  · apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma_neg (inPi1_leJoin2 _ _ _ _))
    · exact inPi_lift (inSigma2_fDiophEq _ _ _ _)

theorem inPi3_axAllMrdp (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat) :
    InPi 3 (axAllMrdp A mrdp s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl <;> exact inPi3_axMrdpBin _ _ _ _ _

theorem inPi3_axInduction2nd (A : AssignParams) (s : Nat) :
    InPi 3 (axInduction2nd A s) := by
  apply inPi_allList
  have hStepPi2 : InPi 2 (
      allList [s + 5, s + 6, s + 7, s + 8, s + 9, s + 10]
        (imp (andList [
                fElemN A (s + 5) (s + 6) (s + 7) (s + 11),
                fElemN A (s + 8) (s + 9) (s + 10) (s + 22),
                fRel2Sig A.tSucc.neg (s + 5) (s + 9) (s + 33),
                fInIdeal (s + 5) s (s + 1)])
             (fInIdeal (s + 8) s (s + 1)))) := by
    apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
    · exact inPi_mono (inPi_mono (inPi0_inIdeal _ _ _))
  apply inPi_imp
  · exact inSigma_and (inSigma_mono (inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))))
                      (inSigma_lift hStepPi2)
  · exact inPi_imp (inSigma_mono (inSigma2_elemN _ _ _ _ _))
                   (inPi_mono (inPi_mono (inPi_mono (inPi0_inIdeal _ _ _))))

theorem inPi3_axIndepU (A : AssignParams) (s : Nat) : InPi 3 (axIndepU A s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inPi_allList (inPi_imp (inSigma_mono (inSigma2_elemN _ _ _ _ _))
      (inPi_lift (inSigma_ex (inSigma_and (inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _)))
                                         (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)))))
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
      · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inPi_mono (inPi_mono (inPi_and (inPi0_le _ _) (inPi0_le _ _)))
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inPi_mono (inPi_mono (inPi_neg (inSigma0_le _ _)))

theorem inPi3_axACA0 (A : AssignParams) (s : Nat) : InPi 3 (axACA0 A s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Init sound
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi1_iff2Delta1 _ _ _ _ _ _ _ _ _ _ _ _)
  · -- Init complete
    have hInitAntPi2 : InPi 2 (
        allList [s + 15, s + 16, s + 17]
          (imp (andList [fElemN A (s + 15) (s + 16) (s + 17) (s + 30),
                         fRel2Sig A.tLtN.neg (s + 15) (s + 13) (s + 41)])
               (fIff2Delta1Pi1 A.tBit.pos A.tBit.neg (s + 9) (s + 16) A.tMem.pos A.tMem.neg (s + 15) (s + 1)
                 (s + 42) (s + 43) (s + 44) (s + 45)))) := by
      apply inPi_allList; apply inPi_imp
      · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl
        · exact inSigma2_elemN _ _ _ _ _
        · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inPi_mono (inPi1_iff2Delta1 _ _ _ _ _ _ _ _ _ _ _ _)
    apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma_mono (inSigma2_elemM _ _ _ _ _)
      · exact inSigma_mono (inSigma2_elemN _ _ _ _ _)
      · exact inSigma_mono (inSigma2_elemN _ _ _ _ _)
      · exact inSigma_mono (inSigma_mono (inSigma1_notLeJoin2 _ _ _ _))
      · exact inSigma_lift hInitAntPi2
    · exact inPi_mono (inPi_lift (inSigma1_notLeJoin2 _ _ _ _))
  · -- Val0 sound
    apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · apply inPi_lift; apply inSigma_exList; apply inSigma_andList; intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
  · -- Val0 complete
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · -- Val1 sound
    apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · apply inPi_lift; apply inSigma_exList; apply inSigma_andList; intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
  · -- Val1 complete
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · -- Jump tot
    exact inPi_allList (inPi_imp (inSigma_mono (inSigma2_elemM _ _ _ _ _))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemM _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin2 _ _ _ _))))))
  · -- Jump corr
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · apply inPi_and
      · exact inPi_mono (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi_or (inPi1_leJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _)))
      · exact inPi_mono (inPi_imp (inSigma_or (inSigma1_notLeJoin2 _ _ _ _) (inSigma1_notLeJoin2 _ _ _ _)) (inPi1_leJoin2 _ _ _ _))
  · -- Join tot
    exact inPi_allList (inPi_imp
      (inSigma_mono (inSigma_and (inSigma2_elemM _ _ _ _ _) (inSigma2_elemM _ _ _ _ _)))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemM _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _))))))
  · -- Join corr
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_and (inPi_mono (inPi1_iff2Delta1 _ _ _ _ _ _ _ _ _ _ _ _))
                     (inPi_mono (inPi1_iff2Delta1 _ _ _ _ _ _ _ _ _ _ _ _))
  · -- Tot sound
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi_or (inPi1_leJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _))
  · -- Tot complete
    have hTotAntPi2 : InPi 2 (
        allList [s + 12, s + 13, s + 14, s + 15, s + 16, s + 17]
          (imp (andList [fElemN A (s + 12) (s + 13) (s + 14) (s + 50),
                         fElemN A (s + 15) (s + 16) (s + 17) (s + 61),
                         fRelSig A.tPair.neg (s + 9) (s + 13) (s + 17) (s + 72)])
               (or (fRel2Pi A.tVal0.pos s (s + 16) (s + 73)) (fRel2Pi A.tVal1.pos s (s + 16) (s + 74))))) := by
      apply inPi_allList; apply inPi_imp
      · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl
        · exact inSigma2_elemN _ _ _ _ _
        · exact inSigma2_elemN _ _ _ _ _
        · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inPi_mono (inPi_or (inPi1_leJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _))
    apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma_mono (inSigma2_elemM _ _ _ _ _)
      · exact inSigma_mono (inSigma2_elemN _ _ _ _ _)
      · exact inSigma_lift hTotAntPi2
    · exact inPi_mono (inPi_lift (inSigma1_notLeJoin2 _ _ _ _))
  · -- Comp tot
    apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemM _ _ _ _ _) (inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _))))
  · -- Comp imp Tot
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · -- Comp corr
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi1_iff2Delta1 _ _ _ _ _ _ _ _ _ _ _ _)
  · -- Red sound
    apply inPi_allList; apply inPi_imp
    · apply inSigma_mono; apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · apply inPi_lift; apply inSigma_exList; apply inSigma_andList; intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
  · -- Red complete
    apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
      · exact inSigma_mono (inSigma1_notLeJoin3 _ _ _ _ _)
    · exact inPi_mono (inPi1_leJoin2 _ _ _ _)

theorem inPi3_axFTot (A : AssignParams) (s : Nat) : InPi 3 (axFTot A s) :=
  inPi_allList (inPi_imp (inSigma_mono (inSigma2_elemM _ _ _ _ _))
    (inPi_lift (inSigma_ex (inSigma_and (inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _)))
                                       (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)))))

theorem inPi3_axFSurj (A : AssignParams) (s : Nat) : InPi 3 (axFSurj A s) :=
  inPi_all (inPi_imp (inSigma_mono (inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))))
    (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemM _ _ _ _ _)
                                           (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)))))

theorem inPi3_axFOrder (A : AssignParams) (s : Nat) : InPi 3 (axFOrder A s) := by
  apply inPi_mono; apply inPi_allList; apply inPi_imp
  · apply inSigma_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact inSigma2_elemM _ _ _ _ _
    · exact inSigma2_elemM _ _ _ _ _
    · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
    · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
    · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
  · exact inPi_and
      (inPi_mono (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi_mono (inPi0_le _ _))))
      (inPi_mono (inPi_imp (inSigma_mono (inSigma0_le _ _)) (inPi1_leJoin2 _ _ _ _)))

theorem inPi3_axMExt (A : AssignParams) (s : Nat) : InPi 3 (axMExt A s) := by
  have hAnt : InPi 2 (
      allList [s + 6, s + 7, s + 8]
        (imp (fElemN A (s + 6) (s + 7) (s + 8) (s + 9))
             (fIff2Delta1Pi1 A.tMem.pos A.tMem.neg (s + 6) (s + 1) A.tMem.pos A.tMem.neg (s + 6) (s + 4)
               (s + 20) (s + 21) (s + 22) (s + 23)))) := by
    apply inPi_allList; apply inPi_imp
    · exact inSigma2_elemN _ _ _ _ _
    · exact inPi_mono (inPi1_iff2Delta1 _ _ _ _ _ _ _ _ _ _ _ _)
  apply inPi_allList; apply inPi_imp
  · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact inSigma_mono (inSigma2_elemM _ _ _ _ _)
    · exact inSigma_mono (inSigma2_elemM _ _ _ _ _)
    · exact inSigma_lift hAnt
  · exact inPi_mono (inPi_mono (inPi_mono (inPi0_eq _ _)))

theorem assign_inPi3 (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat) :
    InPi 3 (Assign A mrdp s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inPi3_axConstants _ _
  · exact inPi3_axAllComp _ _
  · exact inPi3_axAllCopyBij _ _
  · exact inPi3_axQPlusAndPair _ _
  · exact inPi3_axAllMrdp _ _ _
  · exact inPi3_axInduction2nd _ _
  · exact inPi3_axIndepU _ _
  · exact inPi3_axACA0 _ _
  · exact inPi3_axFTot _ _
  · exact inPi3_axFSurj _ _
  · exact inPi3_axFOrder _ _
  · exact inPi3_axMExt _ _

/-! ### 6. `Extends(A1, A2, bpIota)` (`InPi 3`) — Complete with `N1` Single-Valuedness & Successor Preservation -/

def Extends (A1 A2 : AssignParams) (bpIota : BridgeParams) (s : Nat) : Formula :=
  let y := s
  let u0 := s + 1;   let u1 := s + 2;   let u2 := s + 3
  let v0 := s + 4;   let v1 := s + 5;   let v2 := s + 6
  let v0' := s + 7;  let v1' := s + 8;  let v2' := s + 9
  let n1_0 := s + 10; let n1_1 := s + 11; let n1_2 := s + 12
  let k1_0 := s + 13; let k1_1 := s + 14; let k1_2 := s + 15
  let n2_0 := s + 16; let n2_1 := s + 17; let n2_2 := s + 18
  let k2_0 := s + 19; let k2_1 := s + 20; let k2_2 := s + 21
  let d1 := s + 22;  let d2 := s + 23
  andList [
    -- I1 ⊆ I2 (Pi_1)
    all y (imp (fInIdeal y A1.aI A1.bI) (fInIdeal y A2.aI A2.bI)),
    -- Totality of ι on N1 (Pi_3)
    allList [u0, u1, u2]
      (imp (fElemN A1 u0 u1 u2 (s + 30))
           (exList [v0, v1, v2]
             (and (fElemN A2 v0 v1 v2 (s + 41))
                  (fBridgeGraph bpIota u0 v0 (s + 52) (s + 53) (s + 54) (s + 55) (s + 56) (s + 57) (s + 58))))),
    -- Single-valuedness of ι on N1 (Pi_2)
    allList [u0, u1, u2, v0, v1, v2, v0', v1', v2']
      (imp (andList [
              fElemN A1 u0 u1 u2 (s + 60),
              fElemN A2 v0 v1 v2 (s + 71),
              fElemN A2 v0' v1' v2' (s + 82),
              fBridgeGraph bpIota u0 v0 (s + 93) (s + 94) (s + 95) (s + 96) (s + 97) (s + 98) (s + 99),
              fBridgeGraph bpIota u0 v0' (s + 100) (s + 101) (s + 102) (s + 103) (s + 104) (s + 105) (s + 106)])
           (fEq v0 v0')),
    -- Totality of ι on M1 (Pi_3)
    allList [u0, u1, u2]
      (imp (fElemM A1 u0 u1 u2 (s + 110))
           (exList [v0, v1, v2]
             (and (fElemM A2 v0 v1 v2 (s + 121))
                  (fBridgeGraph bpIota u0 v0 (s + 132) (s + 133) (s + 134) (s + 135) (s + 136) (s + 137) (s + 138))))),
    -- Single-valuedness of ι on M1 (Pi_2)
    allList [u0, u1, u2, v0, v1, v2, v0', v1', v2']
      (imp (andList [
              fElemM A1 u0 u1 u2 (s + 140),
              fElemM A2 v0 v1 v2 (s + 151),
              fElemM A2 v0' v1' v2' (s + 162),
              fBridgeGraph bpIota u0 v0 (s + 173) (s + 174) (s + 175) (s + 176) (s + 177) (s + 178) (s + 179),
              fBridgeGraph bpIota u0 v0' (s + 180) (s + 181) (s + 182) (s + 183) (s + 184) (s + 185) (s + 186)])
           (fEq v0 v0')),
    -- Zero preservation: E_ι(0_{N1}, 0_{N2}) (Sigma_2)
    fBridgeGraph bpIota A1.n0_0 A2.n0_0 (s + 190) (s + 191) (s + 192) (s + 193) (s + 194) (s + 195) (s + 196),
    -- Successor preservation on N1 (Pi_2): forces ι ↾ N1 = id_ω!
    allList [n1_0, n1_1, n1_2, k1_0, k1_1, k1_2, n2_0, n2_1, n2_2, k2_0, k2_1, k2_2]
      (imp (andList [
              fElemN A1 n1_0 n1_1 n1_2 (s + 200),
              fElemN A1 k1_0 k1_1 k1_2 (s + 211),
              fElemN A2 n2_0 n2_1 n2_2 (s + 222),
              fElemN A2 k2_0 k2_1 k2_2 (s + 233),
              fBridgeGraph bpIota n1_0 n2_0 (s + 244) (s + 245) (s + 246) (s + 247) (s + 248) (s + 249) (s + 250),
              fBridgeGraph bpIota k1_0 k2_0 (s + 251) (s + 252) (s + 253) (s + 254) (s + 255) (s + 256) (s + 257),
              fRel2Sig A1.tSucc.neg n1_0 k1_1 (s + 258)])
           (fRel2Pi A2.tSucc.pos n2_0 k2_1 (s + 259))),
    -- Membership preservation (Pi_2): forces ι(X) = X as subsets of ω
    allList [n1_0, n1_1, n1_2, n2_0, n2_1, n2_2, u0, u1, u2, v0, v1, v2]
      (imp (andList [
              fElemN A1 n1_0 n1_1 n1_2 (s + 260),
              fElemN A2 n2_0 n2_1 n2_2 (s + 271),
              fElemM A1 u0 u1 u2 (s + 282),
              fElemM A2 v0 v1 v2 (s + 293),
              fBridgeGraph bpIota n1_0 n2_0 (s + 304) (s + 305) (s + 306) (s + 307) (s + 308) (s + 309) (s + 310),
              fBridgeGraph bpIota u0 v0 (s + 311) (s + 312) (s + 313) (s + 314) (s + 315) (s + 316) (s + 317)])
           (and (imp (fRel2Sig A1.tMem.neg n1_0 u1 (s + 318)) (fRel2Pi A2.tMem.pos n2_0 v1 (s + 319)))
                (imp (fRel2Sig A2.tMem.neg n2_0 v1 (s + 320)) (fRel2Pi A1.tMem.pos n1_0 u1 (s + 321))))),
    -- Agreement f2 ∘ ι = f1 (Pi_2)
    allList [u0, u1, u2, v0, v1, v2, d1, d2]
      (imp (andList [
              fElemM A1 u0 u1 u2 (s + 330),
              fElemM A2 v0 v1 v2 (s + 341),
              fInIdeal d1 A1.aI A1.bI,
              fInIdeal d2 A2.aI A2.bI,
              fBridgeGraph bpIota u0 v0 (s + 352) (s + 353) (s + 354) (s + 355) (s + 356) (s + 357) (s + 358),
              fBridgeGraph A1.bpF u0 d1 (s + 359) (s + 360) (s + 361) (s + 362) (s + 363) (s + 364) (s + 365),
              fBridgeGraph A2.bpF v0 d2 (s + 366) (s + 367) (s + 368) (s + 369) (s + 370) (s + 371) (s + 372)])
           (fEq d1 d2))
  ]

theorem extends_inPi3 (A1 A2 : AssignParams) (bpIota : BridgeParams) (s : Nat) :
    InPi 3 (Extends A1 A2 bpIota s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inPi_mono (inPi_mono (inPi_all (inPi_imp (inSigma_mono (inSigma0_inIdeal _ _ _))
                                                   (inPi_mono (inPi0_inIdeal _ _ _)))))
  · exact inPi_allList (inPi_imp (inSigma_mono (inSigma2_elemN _ _ _ _ _))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemN _ _ _ _ _) (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)))))
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · exact inPi_allList (inPi_imp (inSigma_mono (inSigma2_elemM _ _ _ _ _))
      (inPi_lift (inSigma_exList (inSigma_and (inSigma2_elemM _ _ _ _ _) (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)))))
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))
  · exact inPi_lift (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)
    · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemN _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inPi_and
        (inPi_mono (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _)))
        (inPi_mono (inPi_imp (inSigma1_notLeJoin2 _ _ _ _) (inPi1_leJoin2 _ _ _ _)))
  · apply inPi_mono; apply inPi_allList; apply inPi_imp
    · apply inSigma_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma2_elemM _ _ _ _ _
      · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
      · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
      · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
    · exact inPi_mono (inPi_mono (inPi0_eq _ _))

/-! ### 7. Anchored Pinning of ANY Arithmetic Degree `d = [Φ_e(∅^(n))]_T` (`InPi 2`) -/

/-- Last element of a non-empty chain `head :: tail`. -/
def chainLast {α : Type} (hd : α) : List α → α
  | [] => hd
  | x :: xs => chainLast x xs

theorem chainLast_mem {α : Type} (hd : α) (tl : List α) :
    chainLast hd tl ∈ hd :: tl := by
  induction tl generalizing hd with
  | nil => simp [chainLast]
  | cons x xs ih =>
    simp only [chainLast]
    exact List.mem_cons_of_mem hd (ih x)

/--
  Pinning formula `PinArith` for `z_d = Φ_e(∅^(n))` inside `M_1`, **explicitly anchored**
  to `A1.z0 = (z0_0, z0_1, z0_2)` (empty set) and `A1.n0 = (n0_0, n0_1, n0_2)` (zero)!
  `jumps` lists the `n` jump triples `[j_1, ..., j_n]` above `A1.z0`,
  `nums` lists the `e` successor triples `[num_1, ..., num_e]` above `A1.n0`.
  Quantifier rank is **strictly `InPi 2`**, independent of `n` and `e`!
-/
def PinArith (A1 : AssignParams)
    (jumps nums : List (Nat × Nat × Nat))
    (zd0 zd1 zd2 s : Nat) : Formula :=
  let z0t := (A1.z0_0, A1.z0_1, A1.z0_2)
  let n0t := (A1.n0_0, A1.n0_1, A1.n0_2)
  let fullJumps := z0t :: jumps
  let fullNums  := n0t :: nums
  let jLast := chainLast z0t jumps
  let nLast := chainLast n0t nums
  let m0 := s; let m1 := s + 1; let m2 := s + 2
  let z0Empty :=
    allList [m0, m1, m2]
      (imp (fElemN A1 m0 m1 m2 (s + 3)) (neg (fRel2Sig A1.tMem.neg m0 A1.z0_1 (s + 14))))
  let jumpElems := jumps.map (fun t => fElemM A1 t.1 t.2.1 t.2.2 (s + 15))
  let numElems  := nums.map  (fun t => fElemN A1 t.1 t.2.1 t.2.2 (s + 26))
  let jumpLinks := (fullJumps.zip (fullJumps.drop 1)).map (fun p => fRel2Pi A1.tJump.pos p.1.1 p.2.2.1 (s + 37))
  let numLinks  := (fullNums.zip  (fullNums.drop 1)).map  (fun p => fRel2Pi A1.tSucc.pos p.1.1 p.2.2.1 (s + 38))
  let finalTot  := fRel2Pi A1.tTot.pos jLast.1 nLast.2.1 (s + 39)
  let finalComp := fRelPi A1.tComp.pos jLast.1 nLast.2.1 zd2 (s + 40)
  andList ([fElemM A1 zd0 zd1 zd2 (s + 41), z0Empty, finalTot, finalComp] ++
           jumpElems ++ numElems ++ jumpLinks ++ numLinks)

theorem pinArith_inPi2 (A1 : AssignParams)
    (jumps nums : List (Nat × Nat × Nat)) (zd0 zd1 zd2 s : Nat) :
    InPi 2 (PinArith A1 jumps nums zd0 zd1 zd2 s) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
  rcases hφ with ((((rfl | rfl | rfl | rfl) | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
  · exact inPi2_elemM _ _ _ _ _
  · exact inPi_allList (inPi_imp (inSigma2_elemN _ _ _ _ _) (inPi_mono (inPi_neg (inSigma1_notLeJoin2 _ _ _ _))))
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · exact inPi_mono (inPi1_leJoin3 _ _ _ _ _)
  · exact inPi2_elemM _ _ _ _ _
  · exact inPi2_elemN _ _ _ _ _
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)
  · exact inPi_mono (inPi1_leJoin2 _ _ _ _)

/-! ### 8. THE MAIN `Delta_6` DEFINING FORMULAS & CLOSED CONCRETE INSTANCES `PhiSigma6_d` / `PhiPi6_d` -/

/-- The 1-round extension clause: `∀z2 ∃A2, bpIota (Assign(A2, mrdp) ∧ Extends(A1, A2, bpIota) ∧ z2 ∈ I2)` (`InPi 5`). -/
def ExtClause (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (z2 s : Nat) : Formula :=
  all z2
    (exList (A2.vars ++ bpIota.vars)
      (andList [
        Assign A2 mrdp s,
        Extends A1 A2 bpIota s,
        fInIdeal z2 A2.aI A2.bI
      ]))

theorem extClause_inPi5 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (z2 s : Nat) :
    InPi 5 (ExtClause A1 A2 bpIota mrdp z2 s) := by
  apply inPi_all
  apply inPi_lift
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact assign_inPi3 A2 mrdp s
  · exact extends_inPi3 A1 A2 bpIota s
  · exact inPi_mono (inPi_mono (inPi_mono (inPi0_inIdeal _ _ _)))

/-- Target match `x ∈ I1 ∧ R_F1(zd0, x)` (`InSigma 2`). -/
def TargetMatch (A1 : AssignParams) (zd0 xVar s : Nat) : Formula :=
  and (fInIdeal xVar A1.aI A1.bI)
      (fBridgeGraph A1.bpF zd0 xVar s (s + 1) (s + 2) (s + 3) (s + 4) (s + 5) (s + 6))

theorem targetMatch_inSigma2 (A1 : AssignParams) (zd0 xVar s : Nat) :
    InSigma 2 (TargetMatch A1 zd0 xVar s) :=
  inSigma_and (inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _)))
              (inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _)

/-- Helper listing all outer existentially/universally bound variables of `A1` + `zd` + `jumps` + `nums`. -/
def outerVars (A1 : AssignParams) (jumps nums : List (Nat × Nat × Nat))
    (zd0 zd1 zd2 : Nat) : List Nat :=
  A1.vars ++ [zd0, zd1, zd2] ++ triplesVars jumps ++ triplesVars nums

/-- Parametric existential `Sigma_6` defining formula `Φ_{Σ₆}(x)` in pure `L = {≤}`. -/
def PhiSigma6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (jumps nums : List (Nat × Nat × Nat))
    (zd0 zd1 zd2 z2 xVar s : Nat) : Formula :=
  exList (outerVars A1 jumps nums zd0 zd1 zd2)
    (andList [
      Assign A1 mrdp s,
      PinArith A1 jumps nums zd0 zd1 zd2 s,
      ExtClause A1 A2 bpIota mrdp z2 s,
      TargetMatch A1 zd0 xVar s
    ])

/-- Parametric universal `Pi_6` defining formula `Φ_{Π₆}(x)` in pure `L = {≤}`. -/
def PhiPi6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (jumps nums : List (Nat × Nat × Nat))
    (zd0 zd1 zd2 z2 xVar s : Nat) : Formula :=
  allList (outerVars A1 jumps nums zd0 zd1 zd2)
    (imp (andList [
            Assign A1 mrdp s,
            PinArith A1 jumps nums zd0 zd1 zd2 s,
            ExtClause A1 A2 bpIota mrdp z2 s])
         (TargetMatch A1 zd0 xVar s))

theorem phiSigma6_inSigma6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (jumps nums : List (Nat × Nat × Nat)) (zd0 zd1 zd2 z2 xVar s : Nat) :
    InSigma 6 (PhiSigma6 A1 A2 bpIota mrdp jumps nums zd0 zd1 zd2 z2 xVar s) := by
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi_mono (inPi_mono (assign_inPi3 A1 mrdp s))
  · exact inPi_mono (inPi_mono (inPi_mono (pinArith_inPi2 A1 jumps nums zd0 zd1 zd2 s)))
  · exact extClause_inPi5 A1 A2 bpIota mrdp z2 s
  · exact inPi_mono (inPi_mono (inPi_lift (targetMatch_inSigma2 A1 zd0 xVar s)))

theorem phiPi6_inPi6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (jumps nums : List (Nat × Nat × Nat)) (zd0 zd1 zd2 z2 xVar s : Nat) :
    InPi 6 (PhiPi6 A1 A2 bpIota mrdp jumps nums zd0 zd1 zd2 z2 xVar s) := by
  apply inPi_allList
  apply inPi_imp
  · apply inSigma_lift
    apply inPi_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact inPi_mono (inPi_mono (assign_inPi3 A1 mrdp s))
    · exact inPi_mono (inPi_mono (inPi_mono (pinArith_inPi2 A1 jumps nums zd0 zd1 zd2 s)))
    · exact extClause_inPi5 A1 A2 bpIota mrdp z2 s
  · exact inPi_mono (inPi_mono (inPi_mono (inPi_lift (targetMatch_inSigma2 A1 zd0 xVar s))))

/--
  **CLOSED CONCRETE `Σ₆` FORMULA `PhiSigma6_d mrdp n e`** for `d = [Φ_e(∅^(n))]_T`:
  Fixed non-colliding variable layout with sole free variable `xVar = 0`,
  all parameters `< 170 + 3*n + 3*e`, and all internal scratch binders `≥ 200 + 3*n + 3*e`.
-/
def PhiSigma6_d (mrdp : MrdpSpecs) (n e : Nat) : Formula :=
  let A1     := AssignParams.mkAt 1
  let zd0    := 80; let zd1 := 81; let zd2 := 82
  let jumps  := mkTriples 83 n
  let nums   := mkTriples (83 + 3 * n) e
  let z2     := 83 + 3 * n + 3 * e
  let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
  let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
  let sBase  := 200 + 3 * n + 3 * e
  PhiSigma6 A1 A2 bpIota mrdp jumps nums zd0 zd1 zd2 z2 0 sBase

/-- **CLOSED CONCRETE `Π₆` FORMULA `PhiPi6_d mrdp n e`** for `d = [Φ_e(∅^(n))]_T`. -/
def PhiPi6_d (mrdp : MrdpSpecs) (n e : Nat) : Formula :=
  let A1     := AssignParams.mkAt 1
  let zd0    := 80; let zd1 := 81; let zd2 := 82
  let jumps  := mkTriples 83 n
  let nums   := mkTriples (83 + 3 * n) e
  let z2     := 83 + 3 * n + 3 * e
  let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
  let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
  let sBase  := 200 + 3 * n + 3 * e
  PhiPi6 A1 A2 bpIota mrdp jumps nums zd0 zd1 zd2 z2 0 sBase

theorem phiSigma6_d_inSigma6 (mrdp : MrdpSpecs) (n e : Nat) :
    InSigma 6 (PhiSigma6_d mrdp n e) :=
  phiSigma6_inSigma6 _ _ _ _ _ _ _ _ _ _ _ _

theorem phiPi6_d_inPi6 (mrdp : MrdpSpecs) (n e : Nat) :
    InPi 6 (PhiPi6_d mrdp n e) :=
  phiPi6_inPi6 _ _ _ _ _ _ _ _ _ _ _ _

/-! ### 9. Kernel-Checked Sole Free Variable (`xVar = 0`) & Non-Collision Theorems -/

private theorem freeIn_axComp2 {a0 b0 a1 b1 : Nat} {t : TagPair} {s : Nat} {P : Nat → Prop}
    (ha0 : P a0) (hb0 : P b0) (ha1 : P a1) (hb1 : P b1) (hp : P t.pos) (hn : P t.neg) :
    FreeIn (axComp2 a0 b0 a1 b1 t s) P := by
  apply freeIn_allList
  apply freeIn_imp
  · exact freeIn_and
      (freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha0) (Or.inr hb0))
      (freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha1) (Or.inr hb1))
  · exact freeIn_and
      (freeIn_imp (freeIn_fRel2Pi (Or.inr hp) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_imp (freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fRel2Pi (Or.inr hp) (Or.inl (by simp)) (Or.inl (by simp))))

private theorem freeIn_axComp3 {a0 b0 a1 b1 a2 b2 : Nat} {t : TagPair} {s : Nat} {P : Nat → Prop}
    (ha0 : P a0) (hb0 : P b0) (ha1 : P a1) (hb1 : P b1) (ha2 : P a2) (hb2 : P b2)
    (hp : P t.pos) (hn : P t.neg) :
    FreeIn (axComp3 a0 b0 a1 b1 a2 b2 t s) P := by
  apply freeIn_allList
  apply freeIn_imp
  · apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha0) (Or.inr hb0)
    · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha1) (Or.inr hb1)
    · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha2) (Or.inr hb2)
  · exact freeIn_and
      (freeIn_imp (freeIn_fRelPi (Or.inr hp) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fRelSig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_imp (freeIn_fRelSig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fRelPi (Or.inr hp) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))))

private theorem freeIn_axCopyBij {a0 b0 a1 b1 : Nat} {t : TagPair} {s : Nat} {P : Nat → Prop}
    (ha0 : P a0) (hb0 : P b0) (ha1 : P a1) (hb1 : P b1) (hn : P t.neg) :
    FreeIn (axCopyBij a0 b0 a1 b1 t s) P := by
  apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact freeIn_all (freeIn_imp (freeIn_fInAtom (Or.inl rfl) (Or.inr ha0) (Or.inr hb0))
      (freeIn_ex (freeIn_and (freeIn_fInAtom (Or.inl rfl) (Or.inr (Or.inr ha1)) (Or.inr (Or.inr hb1)))
                             (freeIn_fRel2Sig (Or.inr (Or.inr hn)) (Or.inr (Or.inl rfl)) (Or.inl rfl)))))
  · exact freeIn_all (freeIn_imp (freeIn_fInAtom (Or.inl rfl) (Or.inr ha1) (Or.inr hb1))
      (freeIn_ex (freeIn_and (freeIn_fInAtom (Or.inl rfl) (Or.inr (Or.inr ha0)) (Or.inr (Or.inr hb0)))
                             (freeIn_fRel2Sig (Or.inr (Or.inr hn)) (Or.inl rfl) (Or.inr (Or.inl rfl))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha0) (Or.inr hb0)
      · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha1) (Or.inr hb1)
      · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha1) (Or.inr hb1)
      · exact freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha0) (Or.inr hb0)
      · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha0) (Or.inr hb0)
      · exact freeIn_fInAtom (Or.inl (by simp)) (Or.inr ha1) (Or.inr hb1)
      · exact freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))

private theorem mem_vars_tag_pos {A : AssignParams} {t : TagPair} (ht : t ∈ A.allTags) :
    t.pos ∈ A.vars := by
  simp only [AssignParams.vars, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inr ⟨t, ht, by simp [TagPair.vars]⟩))

private theorem mem_vars_tag_neg {A : AssignParams} {t : TagPair} (ht : t ∈ A.allTags) :
    t.neg ∈ A.vars := by
  simp only [AssignParams.vars, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inr ⟨t, ht, by simp [TagPair.vars]⟩))

local macro "avMem" : tactic =>
  `(tactic| (first
    | exact mem_vars_tag_pos (by simp [AssignParams.allTags])
    | exact mem_vars_tag_neg (by simp [AssignParams.allTags])
    | (simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by simp))))))

private theorem freeIn_axConstants (A : AssignParams) (s : Nat) :
    FreeIn (axConstants A s) (· ∈ A.vars) := by
  have hA : ∀ v ∈ A.vars, v ∈ A.vars := fun _ h => h
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · exact freeIn_fElemN hA (by avMem) (by avMem) (by avMem)
  · exact freeIn_fElemN hA (by avMem) (by avMem) (by avMem)
  · exact freeIn_fRel2Pi (by avMem) (by avMem) (by avMem)
  · exact freeIn_fElemM hA (by avMem) (by avMem) (by avMem)
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_neg (freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inr (by avMem)))))

private theorem freeIn_axAllComp (A : AssignParams) (s : Nat) :
    FreeIn (axAllComp A s) (· ∈ A.vars) := by
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact freeIn_axComp2 (by avMem) (by avMem) (by avMem) (by avMem) (by avMem) (by avMem)
    | exact freeIn_axComp3 (by avMem) (by avMem) (by avMem) (by avMem) (by avMem) (by avMem) (by avMem) (by avMem)

private theorem freeIn_axAllCopyBij (A : AssignParams) (s : Nat) :
    FreeIn (axAllCopyBij A s) (· ∈ A.vars) := by
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl <;>
    exact freeIn_axCopyBij (by avMem) (by avMem) (by avMem) (by avMem) (by avMem)
private theorem freeIn_axQPlusAndPair (A : AssignParams) (s : Nat) :
  FreeIn (axQPlusAndPair A s) (· ∈ A.vars) := by
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_exList (freeIn_and
        (freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_neg (freeIn_fEq (Or.inl (by simp)) (Or.inr (by avMem)))
  · exact freeIn_allList (freeIn_imp
      (freeIn_and (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_neg (freeIn_fEq (Or.inl (by simp)) (Or.inr (by avMem)))))
      (freeIn_exList (freeIn_and
        (freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))))))
  · exact freeIn_allList (freeIn_imp
      (freeIn_and (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_exList (freeIn_and
        (freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_and (freeIn_fRelPi (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fRelPi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inl (by simp)))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRelPi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRelPi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_allList (freeIn_imp
      (freeIn_and (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_exList (freeIn_and
        (freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_fRelPi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inr (by avMem))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRelPi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_exList; apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_neg (freeIn_fEq (Or.inl (by simp)) (Or.inr (Or.inr (by avMem))))
      · exact freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_neg (freeIn_fEq (Or.inl (by simp)) (Or.inr (by avMem)))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_allList (freeIn_imp
      (freeIn_and (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_exList (freeIn_and
        (freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_fDiophEq (fun _ h => Or.inr h)
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
private theorem freeIn_axAllMrdp (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat) :
    FreeIn (axAllMrdp A mrdp s) (· ∈ A.vars) := by
  have hMrdp : ∀ (t : TagPair) (pSpec nSpec : DiophEqSpec),
      t.pos ∈ A.vars → t.neg ∈ A.vars → FreeIn (axMrdpBin A t pSpec nSpec s) (· ∈ A.vars) := by
    intro t pSpec nSpec hp hn
    apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl
    · apply freeIn_allList; apply freeIn_imp
      · apply freeIn_andList; intro ξ hξ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
        rcases hξ with rfl | rfl | rfl
        · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_fRel2Sig (Or.inr hn) (Or.inl (by simp)) (Or.inl (by simp))
      · apply freeIn_fDiophEq (fun _ h => Or.inr h)
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
    · apply freeIn_allList; apply freeIn_imp
      · apply freeIn_andList; intro ξ hξ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
        rcases hξ with rfl | rfl | rfl
        · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_neg (freeIn_fRel2Pi (Or.inr hp) (Or.inl (by simp)) (Or.inl (by simp)))
      · apply freeIn_fDiophEq (fun _ h => Or.inr h)
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl <;> exact hMrdp _ _ _ (by avMem) (by avMem)

private theorem freeIn_axInduction2nd (A : AssignParams) (s : Nat) :
    FreeIn (axInduction2nd A s) (· ∈ A.vars) := by
  apply freeIn_allList; apply freeIn_imp
  · apply freeIn_and
    · exact freeIn_fInIdeal (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_allList; apply freeIn_imp
      · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl | rfl
        · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp)))
      · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp)))
  · exact freeIn_imp
      (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_fInIdeal (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))

private theorem freeIn_axIndepU (A : AssignParams) (s : Nat) :
    FreeIn (axIndepU A s) (· ∈ A.vars) := by
  have hbpU : ∀ v ∈ A.bpU.vars, v ∈ A.vars := fun v hv => by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inl (Or.inr hv)
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_ex (freeIn_and
        (freeIn_fInIdeal (Or.inl rfl) (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inr (by avMem))))
        (freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inr (hbpU v hv))) (Or.inr (Or.inl (by simp))) (Or.inl rfl)))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inr (by avMem))
      · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inr (by avMem))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpU v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpU v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_and (freeIn_le (Or.inl (by simp)) (Or.inl (by simp))) (freeIn_le (Or.inl (by simp)) (Or.inl (by simp)))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inr (by avMem))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpU v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_neg (freeIn_le (Or.inl (by simp)) (Or.inl (by simp)))
private theorem freeIn_axACA0 (A : AssignParams) (s : Nat) :
  FreeIn (axACA0 A s) (· ∈ A.vars) := by
  apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fIff2Delta1Pi1 (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
        (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · apply freeIn_allList; apply freeIn_imp
        · apply freeIn_andList; intro ξ hξ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
          rcases hξ with rfl | rfl
          · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
          · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))
        · exact freeIn_fIff2Delta1Pi1 (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inr (by avMem)))
            (Or.inr (Or.inl (by simp))) (Or.inl (by simp))
            (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inr (by avMem)))
            (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))
    · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_exList; apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_exList; apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_exList (freeIn_and
        (freeIn_fElemM (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_and
        (freeIn_imp (freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
          (freeIn_or (freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
                     (freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))))
        (freeIn_imp (freeIn_or (freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
                               (freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))))
          (freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))))
  · exact freeIn_allList (freeIn_imp
      (freeIn_and (freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_exList (freeIn_and
        (freeIn_fElemM (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_and
        (freeIn_fIff2Delta1Pi1 (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
          (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fIff2Delta1Pi1 (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
          (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_or (freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
                      (freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · apply freeIn_allList; apply freeIn_imp
        · apply freeIn_andList; intro ξ hξ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hξ
          rcases hξ with rfl | rfl | rfl
          · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
          · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
          · exact freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp)) (Or.inl (by simp))
        · exact freeIn_or (freeIn_fRel2Pi (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp)))
                          (freeIn_fRel2Pi (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp)))
    · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_exList (freeIn_and
        (freeIn_fElemM (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fIff2Delta1Pi1 (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
        (Or.inr (by avMem)) (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_exList; apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRelSig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))
private theorem freeIn_axFTot (A : AssignParams) (s : Nat) :
    FreeIn (axFTot A s) (· ∈ A.vars) := by
  have hbpF : ∀ v ∈ A.bpF.vars, v ∈ A.vars := fun v hv => by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv
  exact freeIn_allList (freeIn_imp
    (freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
    (freeIn_ex (freeIn_and
      (freeIn_fInIdeal (Or.inl rfl) (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inr (by avMem))))
      (freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inr (hbpF v hv))) (Or.inr (Or.inl (by simp))) (Or.inl rfl)))))

private theorem freeIn_axFSurj (A : AssignParams) (s : Nat) :
    FreeIn (axFSurj A s) (· ∈ A.vars) := by
  have hbpF : ∀ v ∈ A.bpF.vars, v ∈ A.vars := fun v hv => by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv
  exact freeIn_all (freeIn_imp
    (freeIn_fInIdeal (Or.inl rfl) (Or.inr (by avMem)) (Or.inr (by avMem)))
    (freeIn_exList (freeIn_and
      (freeIn_fElemM (fun _ h => Or.inr (Or.inr h)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inr (hbpF v hv))) (Or.inl (by simp)) (Or.inr (Or.inl rfl))))))

private theorem freeIn_axFOrder (A : AssignParams) (s : Nat) :
    FreeIn (axFOrder A s) (· ∈ A.vars) := by
  have hbpF : ∀ v ∈ A.bpF.vars, v ∈ A.vars := fun v hv => by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv
  apply freeIn_allList; apply freeIn_imp
  · apply freeIn_andList; intro χ hχ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inr (by avMem))
    · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (by avMem)) (Or.inr (by avMem))
    · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpF v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpF v hv)) (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_and
      (freeIn_imp (freeIn_fRel2Sig (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_le (Or.inl (by simp)) (Or.inl (by simp))))
      (freeIn_imp (freeIn_le (Or.inl (by simp)) (Or.inl (by simp)))
                  (freeIn_fRel2Pi (Or.inr (by avMem)) (Or.inl (by simp)) (Or.inl (by simp))))

private theorem freeIn_axMExt (A : AssignParams) (s : Nat) :
    FreeIn (axMExt A s) (· ∈ A.vars) := by
  apply freeIn_allList
  apply freeIn_imp
  · apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fElemM (fun _ h => Or.inr h) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
    · apply freeIn_allList
      apply freeIn_imp
      · exact freeIn_fElemN (fun _ h => Or.inr (Or.inr h))
          (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fIff2Delta1Pi1
          (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inr (by avMem)))
          (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))
          (Or.inr (Or.inr (by avMem))) (Or.inr (Or.inr (by avMem)))
          (Or.inl (by simp)) (Or.inr (Or.inl (by simp)))
  · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))

theorem freeIn_assign (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat) :
    FreeIn (Assign A mrdp s) (· ∈ A.vars) := by
  apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact freeIn_axConstants _ _
  · exact freeIn_axAllComp _ _
  · exact freeIn_axAllCopyBij _ _
  · exact freeIn_axQPlusAndPair _ _
  · exact freeIn_axAllMrdp _ _ _
  · exact freeIn_axInduction2nd _ _
  · exact freeIn_axIndepU _ _
  · exact freeIn_axACA0 _ _
  · exact freeIn_axFTot _ _
  · exact freeIn_axFSurj _ _
  · exact freeIn_axFOrder _ _
  · exact freeIn_axMExt _ _

theorem freeIn_extends (A1 A2 : AssignParams) (bpIota : BridgeParams) (s : Nat) :
    FreeIn (Extends A1 A2 bpIota s) (fun v => v ∈ A1.vars ∨ v ∈ A2.vars ∨ v ∈ bpIota.vars) := by
  let P := fun v => v ∈ A1.vars ∨ v ∈ A2.vars ∨ v ∈ bpIota.vars
  have hA1 : ∀ v ∈ A1.vars, P v := fun _ h => Or.inl h
  have hA2 : ∀ v ∈ A2.vars, P v := fun _ h => Or.inr (Or.inl h)
  have hbp : ∀ v ∈ bpIota.vars, P v := fun _ h => Or.inr (Or.inr h)
  have hbpF1 : ∀ v ∈ A1.bpF.vars, P v := fun v hv => hA1 v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  have hbpF2 : ∀ v ∈ A2.bpF.vars, P v := fun v hv => hA2 v (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact freeIn_all (freeIn_imp
      (freeIn_fInIdeal (Or.inl rfl) (Or.inr (hA1 _ (by avMem))) (Or.inr (hA1 _ (by avMem))))
      (freeIn_fInIdeal (Or.inl rfl) (Or.inr (hA2 _ (by avMem))) (Or.inr (hA2 _ (by avMem)))))
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_exList (freeIn_and
        (freeIn_fElemN (fun v hv => Or.inr (Or.inr (hA2 v hv))) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inr (hbp v hv))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemM (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_exList (freeIn_and
        (freeIn_fElemM (fun v hv => Or.inr (Or.inr (hA2 v hv))) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
        (freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inr (hbp v hv))) (Or.inr (Or.inl (by simp))) (Or.inl (by simp))))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))
  · exact freeIn_fBridgeGraph hbp (hA1 _ (by avMem)) (hA2 _ (by avMem))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fRel2Sig (Or.inr (hA1 _ (by avMem))) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fRel2Pi (Or.inr (hA2 _ (by avMem))) (Or.inl (by simp)) (Or.inl (by simp))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemN (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemN (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_and
        (freeIn_imp (freeIn_fRel2Sig (Or.inr (hA1 _ (by avMem))) (Or.inl (by simp)) (Or.inl (by simp)))
                    (freeIn_fRel2Pi (Or.inr (hA2 _ (by avMem))) (Or.inl (by simp)) (Or.inl (by simp))))
        (freeIn_imp (freeIn_fRel2Sig (Or.inr (hA2 _ (by avMem))) (Or.inl (by simp)) (Or.inl (by simp)))
                    (freeIn_fRel2Pi (Or.inr (hA1 _ (by avMem))) (Or.inl (by simp)) (Or.inl (by simp))))
  · apply freeIn_allList; apply freeIn_imp
    · apply freeIn_andList; intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact freeIn_fElemM (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fElemM (fun v hv => Or.inr (hA2 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (hA1 _ (by avMem))) (Or.inr (hA1 _ (by avMem)))
      · exact freeIn_fInIdeal (Or.inl (by simp)) (Or.inr (hA2 _ (by avMem))) (Or.inr (hA2 _ (by avMem)))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbp v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpF1 v hv)) (Or.inl (by simp)) (Or.inl (by simp))
      · exact freeIn_fBridgeGraph (fun v hv => Or.inr (hbpF2 v hv)) (Or.inl (by simp)) (Or.inl (by simp))
    · exact freeIn_fEq (Or.inl (by simp)) (Or.inl (by simp))

theorem freeIn_pinArith (A1 : AssignParams) (jumps nums : List (Nat × Nat × Nat))
    (zd0 zd1 zd2 s : Nat) :
    FreeIn (PinArith A1 jumps nums zd0 zd1 zd2 s) (· ∈ outerVars A1 jumps nums zd0 zd1 zd2) := by
  let ov := outerVars A1 jumps nums zd0 zd1 zd2
  have hA1 : ∀ v ∈ A1.vars, v ∈ ov := fun v hv => by
    simp only [ov, outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))
  have hzd0 : zd0 ∈ ov := by simp [ov, outerVars]
  have hzd1 : zd1 ∈ ov := by simp [ov, outerVars]
  have hzd2 : zd2 ∈ ov := by simp [ov, outerVars]
  have hjMem : ∀ t ∈ (A1.z0_0, A1.z0_1, A1.z0_2) :: jumps, t.1 ∈ ov ∧ t.2.1 ∈ ov ∧ t.2.2 ∈ ov := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hmem
    · exact ⟨hA1 _ (by avMem), hA1 _ (by avMem), hA1 _ (by avMem)⟩
    · have hw := mem_triplesVars_of_mem hmem
      exact ⟨by simp only [ov, outerVars, List.mem_append]; exact Or.inl (Or.inr hw.1),
             by simp only [ov, outerVars, List.mem_append]; exact Or.inl (Or.inr hw.2.1),
             by simp only [ov, outerVars, List.mem_append]; exact Or.inl (Or.inr hw.2.2)⟩
  have hnMem : ∀ t ∈ (A1.n0_0, A1.n0_1, A1.n0_2) :: nums, t.1 ∈ ov ∧ t.2.1 ∈ ov ∧ t.2.2 ∈ ov := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hmem
    · exact ⟨hA1 _ (by avMem), hA1 _ (by avMem), hA1 _ (by avMem)⟩
    · have hw := mem_triplesVars_of_mem hmem
      exact ⟨by simp only [ov, outerVars, List.mem_append]; exact Or.inr hw.1,
             by simp only [ov, outerVars, List.mem_append]; exact Or.inr hw.2.1,
             by simp only [ov, outerVars, List.mem_append]; exact Or.inr hw.2.2⟩
  apply freeIn_andList; intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
  rcases hφ with ((((rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
  · exact freeIn_fElemM hA1 hzd0 hzd1 hzd2
  · exact freeIn_allList (freeIn_imp
      (freeIn_fElemN (fun v hv => Or.inr (hA1 v hv)) (Or.inl (by simp)) (Or.inl (by simp)) (Or.inl (by simp)))
      (freeIn_neg (freeIn_fRel2Sig (Or.inr (hA1 _ (by avMem))) (Or.inl (by simp)) (Or.inr (hA1 _ (by avMem))))))
  · exact freeIn_fRel2Pi (hA1 _ (by avMem))
      (hjMem _ (chainLast_mem _ _)).1 (hnMem _ (chainLast_mem _ _)).2.1
  · exact freeIn_fRelPi (hA1 _ (by avMem))
      (hjMem _ (chainLast_mem _ _)).1 (hnMem _ (chainLast_mem _ _)).2.1 hzd2
  · have h := hjMem t (List.mem_cons_of_mem _ ht)
    exact freeIn_fElemM hA1 h.1 h.2.1 h.2.2
  · have h := hnMem t (List.mem_cons_of_mem _ ht)
    exact freeIn_fElemN hA1 h.1 h.2.1 h.2.2
  · have h1 := hjMem p.1 (List.of_mem_zip hp).1
    have h2 := hjMem p.2 (List.mem_of_mem_drop (List.of_mem_zip hp).2)
    exact freeIn_fRel2Pi (hA1 _ (by avMem)) h1.1 h2.2.1
  · have h1 := hnMem p.1 (List.of_mem_zip hp).1
    have h2 := hnMem p.2 (List.mem_of_mem_drop (List.of_mem_zip hp).2)
    exact freeIn_fRel2Pi (hA1 _ (by avMem)) h1.1 h2.2.1

theorem freeIn_extClause (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (z2 s : Nat) :
    FreeIn (ExtClause A1 A2 bpIota mrdp z2 s) (· ∈ A1.vars) := by
  apply freeIn_all
  apply freeIn_exList
  apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact freeIn_mono (fun v hv => Or.inl (List.mem_append_left _ hv)) (freeIn_assign A2 mrdp s)
  · refine freeIn_mono ?_ (freeIn_extends A1 A2 bpIota s)
    intro v hv
    rcases hv with h1 | h2 | h3
    · exact Or.inr (Or.inr h1)
    · exact Or.inl (List.mem_append_left _ h2)
    · exact Or.inl (List.mem_append_right _ h3)
  · exact freeIn_fInIdeal (Or.inr (Or.inl rfl))
      (Or.inl (List.mem_append_left _ (by avMem)))
      (Or.inl (List.mem_append_left _ (by avMem)))

theorem freeIn_targetMatch (A1 : AssignParams) (zd0 xVar s : Nat) :
    FreeIn (TargetMatch A1 zd0 xVar s) (fun v => v ∈ A1.vars ∨ v = zd0 ∨ v = xVar) := by
  have hbpF : ∀ v ∈ A1.bpF.vars, v ∈ A1.vars ∨ v = zd0 ∨ v = xVar := fun v hv =>
    Or.inl (by simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv)
  exact freeIn_and
    (freeIn_fInIdeal (Or.inr (Or.inr rfl)) (Or.inl (by avMem)) (Or.inl (by avMem)))
    (freeIn_fBridgeGraph hbpF (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))

/-- **Sole Free Variable Theorem (`PhiSigma6_d`):** `xVar = 0` is the ONLY free variable of `PhiSigma6_d mrdp n e`. -/
theorem isFree_phiSigma6_d (mrdp : MrdpSpecs) (n e : Nat) :
    ∀ v, isFree v (PhiSigma6_d mrdp n e) = true → v = 0 := by
  unfold PhiSigma6_d PhiSigma6
  apply freeIn_exList
  apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact freeIn_mono (fun v hv => Or.inl (by simp only [outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))))
      (freeIn_assign _ _ _)
  · exact freeIn_mono (fun _ h => Or.inl h) (freeIn_pinArith _ _ _ _ _ _ _)
  · exact freeIn_mono (fun v hv => Or.inl (by simp only [outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))))
      (freeIn_extClause _ _ _ _ _ _)
  · refine freeIn_mono ?_ (freeIn_targetMatch _ _ _ _)
    intro v hv
    rcases hv with h1 | h2 | h3
    · exact Or.inl (by simp only [outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl h1)))
    · subst h2; exact Or.inl (by simp [outerVars])
    · exact Or.inr h3

/-- **Sole Free Variable Theorem (`PhiPi6_d`):** `xVar = 0` is the ONLY free variable of `PhiPi6_d mrdp n e`. -/
theorem isFree_phiPi6_d (mrdp : MrdpSpecs) (n e : Nat) :
    ∀ v, isFree v (PhiPi6_d mrdp n e) = true → v = 0 := by
  unfold PhiPi6_d PhiPi6
  apply freeIn_allList
  apply freeIn_imp
  · apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact freeIn_mono (fun v hv => Or.inl (by simp only [outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))))
        (freeIn_assign _ _ _)
    · exact freeIn_mono (fun _ h => Or.inl h) (freeIn_pinArith _ _ _ _ _ _ _)
    · exact freeIn_mono (fun v hv => Or.inl (by simp only [outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl hv))))
        (freeIn_extClause _ _ _ _ _ _)
  · refine freeIn_mono ?_ (freeIn_targetMatch _ _ _ _)
    intro v hv
    rcases hv with h1 | h2 | h3
    · exact Or.inl (by simp only [outerVars, List.mem_append]; exact Or.inl (Or.inl (Or.inl h1)))
    · subst h2; exact Or.inl (by simp [outerVars])
    · exact Or.inr h3

/-! ### 10. Non-Collision Proof: Every Bound Parameter Variable is Strictly `< sBase` -/

private theorem mem_triplesVars_lt {base k v : Nat} (hv : v ∈ triplesVars (mkTriples base k)) :
    v < base + 3 * k := by
  induction k generalizing base with
  | zero => simp [mkTriples, triplesVars] at hv
  | succ k ih =>
    simp only [mkTriples, triplesVars, List.flatMap_cons, List.mem_append, List.mem_cons,
               List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl | rfl) | htl <;> try omega
    have h := ih htl
    omega

private theorem mem_bridgeParams_mkAt_lt {base v : Nat} (hv : v ∈ (BridgeParams.mkAt base).vars) :
    v < base + 7 := by
  simp only [BridgeParams.mkAt, BridgeParams.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem mem_assignParams_mkAt_lt {base v : Nat} (hv : v ∈ (AssignParams.mkAt base).vars) :
    v < base + 79 := by
  simp only [AssignParams.mkAt, AssignParams.vars, AssignParams.allTags, TagPair.vars,
             BridgeParams.mkAt, BridgeParams.vars, List.mem_append, List.flatMap_cons,
             List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

/--
  **Non-Collision Certificate:** Every parameter variable (`xVar = 0`, `A1`, `zd`, `jumps`,
  `nums`, `z2`, `A2`, `bpIota`) in `PhiSigma6_d mrdp n e` and `PhiPi6_d mrdp n e` lies
  strictly below `sBase = 200 + 3*n + 3*e`, so no internal scratch binder can ever capture
  any parameter or free variable `xVar = 0`.
-/
theorem all_params_lt_sBase (n e v : Nat) :
    let A1     := AssignParams.mkAt 1
    let jumps  := mkTriples 83 n
    let nums   := mkTriples (83 + 3 * n) e
    let z2     := 83 + 3 * n + 3 * e
    let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
    let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
    let sBase  := 200 + 3 * n + 3 * e
    v ∈ (0 :: outerVars A1 jumps nums 80 81 82 ++ [z2] ++ A2.vars ++ bpIota.vars) →
    v < sBase := by
  intro A1 jumps nums z2 A2 bpIota sBase hv
  simp only [outerVars, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hv
  rcases hv with rfl | hA1 | rfl | rfl | rfl | hJ | hN | rfl | hA2 | hbp
  · omega
  · have := mem_assignParams_mkAt_lt hA1; omega
  · omega
  · omega
  · omega
  · have := mem_triplesVars_lt hJ; omega
  · have := mem_triplesVars_lt hN; omega
  · omega
  · have := mem_assignParams_mkAt_lt hA2; omega
  · have := mem_bridgeParams_mkAt_lt hbp; omega

end Delta6Formula
end TuringDelta6
