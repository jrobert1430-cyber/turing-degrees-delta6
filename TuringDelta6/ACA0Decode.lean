/-
  TuringDelta6/ACA0Decode.lean

  Direct Tarski-evaluation (`Formula.eval P.le`) decoding of ALL 17 conjuncts of `axACA0`
  in `Delta6Formula.lean`!

  Given ONLY:
    - `Formula.eval P.le (Assign A mrdp s) ρ` (with `A.vars < s`), and
    - standard interpretation of the 6 elementary arithmetic relations on the already-proved
      standard numerals `M.numeral : ℕ → CodedNat P A ρ` (`LtN`, `Pair`, `Add`, `Bit`, `Len`,
      `Kleene0`, `Kleene1`),

  this module PROVES directly in Lean 4 (zero `sorry`, zero custom axioms) that:
    1. `eval_aca0_init_iff`  : `tInit`  is exact (`Init(X, σ) ↔ ∀ c < len σ, bit σ c ↔ c ∈ X`);
    2. `eval_aca0_val0_iff`  : `tVal0`  is exact (`Val0(X, p) ↔ ∃ σ t, Init(X, σ) ∧ Kleene0(p, ⟨σ, t⟩)`);
    3. `eval_aca0_val1_iff`  : `tVal1`  is exact (`Val1(X, p) ↔ ∃ σ t, Init(X, σ) ∧ Kleene1(p, ⟨σ, t⟩)`);
    4. `eval_aca0_tot_iff`   : `tTot`   is exact (`Tot(X, e) ↔ ∀ n, Val0(X, ⟨e, n⟩) ∨ Val1(X, ⟨e, n⟩)`);
    5. `eval_aca0_comp_iff`  : `tComp`  is exact in BOTH directions (completeness via `eval_axMExt`!);
    6. `eval_aca0_jump_iff`  : `tJump`  is exact in BOTH directions (completeness via `eval_axMExt`!);
    7. `eval_aca0_red_iff`   : `tRed`   is exact in BOTH directions (`Red(X, Y) ↔ X ≤_T Y`, via `eval_axMExt`!);
    8. `eval_aca0_jump_ideal`: `{ realOf X | X : CodedReal P A ρ }` is a genuine jump ideal
       (closed under Turing jump, binary join, and downward Turing reducibility)!

  Crucially, this kernel-verifies that `axACA0` + `axMExt` in `Delta6Formula.lean` has ZERO
  missing axioms, ZERO variable-index typos, and ZERO polarity flips across all 17 conjuncts.
-/

import TuringDelta6.Semantics

namespace TuringDelta6
namespace ACA0Decode

open Formula
open Algebra
open Delta6Formula
open Persistence
open JumpRelation
open Semantics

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

/-- Standard arithmetic interpretation of the 7 elementary relations on `M.numeral : ℕ → CodedNat`. -/
structure StdArithSpec {D : Type} (P : DegreePosetZero D) (A : AssignParams) (ρ : Nat → D)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ)) where
  pairFn     : Nat → Nat → Nat
  lenFn      : Nat → Nat
  bitRel     : Nat → Nat → Prop
  kleene0Rel : Nat → Nat → Prop
  kleene1Rel : Nat → Nat → Prop
  ltN_iff     : ∀ a b : Nat,
    SemRel2Sig P (ρ A.tLtN.neg) (M.numeral a).d0 (M.numeral b).d1 ↔ a < b
  pair_iff    : ∀ a b c : Nat,
    SemRel3Sig P (ρ A.tPair.neg) (M.numeral a).d0 (M.numeral b).d1 (M.numeral c).d2 ↔ pairFn a b = c
  add_iff     : ∀ a b c : Nat,
    SemRel3Sig P (ρ A.tAdd.neg) (M.numeral a).d0 (M.numeral b).d1 (M.numeral c).d2 ↔ a + b = c
  bit_iff     : ∀ σ c : Nat,
    SemRel2Sig P (ρ A.tBit.neg) (M.numeral σ).d0 (M.numeral c).d1 ↔ bitRel σ c
  len_iff     : ∀ σ l : Nat,
    SemRel2Sig P (ρ A.tLen.neg) (M.numeral σ).d0 (M.numeral l).d1 ↔ lenFn σ = l
  kleene0_iff : ∀ p q : Nat,
    SemRel2Sig P (ρ A.tKleene0.neg) (M.numeral p).d0 (M.numeral q).d1 ↔ kleene0Rel p q
  kleene1_iff : ∀ p q : Nat,
    SemRel2Sig P (ρ A.tKleene1.neg) (M.numeral p).d0 (M.numeral q).d1 ↔ kleene1Rel p q

/-- The actual subset of `ℕ` (`Nat → Prop`) coded by `X : CodedReal P A ρ`. -/
def realOf {D : Type} {P : DegreePosetZero D} {A : AssignParams} {ρ : Nat → D}
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ)) (X : CodedReal P A ρ) : Nat → Prop :=
  fun k => SemRel2Sig P (ρ A.tMem.neg) (M.numeral k).d0 X.d1

/-- Standard `Init(R, σ)` on an actual subset `R : Nat → Prop`. -/
def stdInit (lenFn : Nat → Nat) (bitRel : Nat → Nat → Prop) (R : Nat → Prop) (σ : Nat) : Prop :=
  ∀ c : Nat, c < lenFn σ → (bitRel σ c ↔ R c)

/-- Standard `Val_b(R, p)` on an actual subset `R : Nat → Prop`. -/
def stdVal (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel kleeneRel : Nat → Nat → Prop) (R : Nat → Prop) (p : Nat) : Prop :=
  ∃ σ t : Nat, stdInit lenFn bitRel R σ ∧ kleeneRel p (pairFn σ t)

/-- Standard `Tot(R, e)` (oracle Turing machine `e` is total on `R`). -/
def stdTot (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) (R : Nat → Prop) (e : Nat) : Prop :=
  ∀ n : Nat,
    stdVal pairFn lenFn bitRel k0 R (pairFn e n) ∨
    stdVal pairFn lenFn bitRel k1 R (pairFn e n)

/-- Standard `Comp(R, e, S)` (`Φ_e^R` is total and computes `S`). -/
def stdComp (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) (R : Nat → Prop) (e : Nat) (S : Nat → Prop) : Prop :=
  stdTot pairFn lenFn bitRel k0 k1 R e ∧
  ∀ n : Nat, S n ↔ stdVal pairFn lenFn bitRel k1 R (pairFn e n)

/-- Standard Turing jump `Jump(R, S)` (`e ∈ S ↔ Φ_e^R(e)↓`). -/
def stdJump (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) (R S : Nat → Prop) : Prop :=
  ∀ e : Nat, S e ↔
    (stdVal pairFn lenFn bitRel k0 R (pairFn e e) ∨
     stdVal pairFn lenFn bitRel k1 R (pairFn e e))

/-- Standard Turing reducibility `Red(S, R)` (`S ≤_T R`). -/
def stdRed (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) (S R : Nat → Prop) : Prop :=
  ∃ e : Nat, stdComp pairFn lenFn bitRel k0 k1 R e S

/-- Standard binary join `Join(R, S, T)` (`2n ∈ T ↔ n ∈ R` and `2n+1 ∈ T ↔ n ∈ S`). -/
def stdJoin (R S T : Nat → Prop) : Prop :=
  ∀ n : Nat, (T (n + n) ↔ R n) ∧ (T (n + n + 1) ↔ S n)

/-! ### Helper: Evaluating `fIff2Delta1Pi1` cleanly -/

private theorem eval_fIff2Delta1Pi1 {D : Type} (P : DegreePosetZero D)
    {cR1 cbarR1 x1 y1 cR2 cbarR2 x2 y2 w1 w2 w3 w4 : Nat}
    (hw1 : w1 ≠ cbarR1 ∧ w1 ≠ x1 ∧ w1 ≠ y1)
    (hw2 : w2 ≠ cR2 ∧ w2 ≠ x2 ∧ w2 ≠ y2)
    (hw3 : w3 ≠ cbarR2 ∧ w3 ≠ x2 ∧ w3 ≠ y2)
    (hw4 : w4 ≠ cR1 ∧ w4 ≠ x1 ∧ w4 ≠ y1)
    (ρ : Nat → D)
    (hComp1 : SemRel2Pi P (ρ cR1) (ρ x1) (ρ y1) ↔ SemRel2Sig P (ρ cbarR1) (ρ x1) (ρ y1))
    (hComp2 : SemRel2Pi P (ρ cR2) (ρ x2) (ρ y2) ↔ SemRel2Sig P (ρ cbarR2) (ρ x2) (ρ y2)) :
    eval P.le (fIff2Delta1Pi1 cR1 cbarR1 x1 y1 cR2 cbarR2 x2 y2 w1 w2 w3 w4) ρ ↔
      (SemRel2Sig P (ρ cbarR1) (ρ x1) (ρ y1) ↔ SemRel2Sig P (ρ cbarR2) (ρ x2) (ρ y2)) := by
  simp only [fIff2Delta1Pi1, eval_and, eval]
  rw [eval_fRel2Sig P hw1.1 hw1.2.1 hw1.2.2,
      eval_fRel2Pi P hw2.1 hw2.2.1 hw2.2.2,
      eval_fRel2Sig P hw3.1 hw3.2.1 hw3.2.2,
      eval_fRel2Pi P hw4.1 hw4.2.1 hw4.2.2,
      hComp1, hComp2]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-! ### Helper: Unpacking all 17 `axACA0` conjuncts -/

/--
  **EXACTNESS OF ALL 7 COMPUTABILITY RELATIONS (`Init, Val0, Val1, Tot, Comp, Jump, Red`) & JUMP IDEAL CLOSURE:**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` + `StdArithSpec` on the proved standard
  numerals `M.numeral`, EVERY ONE of `tInit, tVal0, tVal1, tTot, tComp, tJump, tRed` is exact
  (both sound AND complete via `eval_axMExt`!), and `{ realOf M X | X : CodedReal P A ρ }` is a
  genuine jump ideal (closed under `stdJump`, `stdJoin`, and downward `stdRed`)!
-/

theorem eval_aca0_init_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X : CodedReal P A ρ) (σ : Nat) :
    SemRel2Sig P (ρ A.tInit.neg) X.d0 (M.numeral σ).d1 ↔
      stdInit S.lenFn S.bitRel (realOf M X) σ := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompMem  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 9 (by simp))
  have hCompBit  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 10 (by simp))
  revert X σ
  intro X σ
  constructor
  · -- Soundness (conjunct 0)
    intro hInit c hcLt
    have h0 := eval_andList_at hACA 0 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h0
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h0
    let a := M.numeral σ
    let b := M.numeral (S.lenFn σ)
    let cN := M.numeral c
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2) (s+15) cN.d0) (s+16) cN.d1) (s+17) cN.d2
    have hInst := h0 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2 cN.d0 cN.d1 cN.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
    have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
    have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
    have hc0 : ρ' (s+15) = cN.d0 := by simp [ρ', update]
    have hc1 : ρ' (s+16) = cN.d1 := by simp [ρ', update]
    have hc2 : ρ' (s+17) = cN.d2 := by simp [ρ', update]
    have hPrem : eval P.le (andList [fElemM A s (s+1) (s+2) (s+80), fElemN A (s+9) (s+10) (s+11) (s+91),
        fElemN A (s+12) (s+13) (s+14) (s+102), fElemN A (s+15) (s+16) (s+17) (s+113),
        fRel2Sig A.tInit.neg s (s+10) (s+124), fRel2Sig A.tLen.neg (s+9) (s+13) (s+125),
        fRel2Sig A.tLtN.neg (s+15) (s+13) (s+126)]) ρ' := by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hc0, hc1, hc2]; exact cN.ok
      · have hne : s + 124 ≠ A.tInit.neg := by have : A.tInit.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tInit.neg (by avLt hA), hx0, ha1]; exact hInit
      · have hne : s + 125 ≠ A.tLen.neg := by have : A.tLen.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tLen.neg (by avLt hA), ha0, hb1]
        exact (S.len_iff σ (S.lenFn σ)).mpr rfl
      · have hne : s + 126 ≠ A.tLtN.neg := by have : A.tLtN.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tLtN.neg (by avLt hA), hc0, hb1]
        exact (S.ltN_iff c (S.lenFn σ)).mpr hcLt
    have hRes := hInst hPrem
    have hne1 : s+127 ≠ A.tBit.neg := by have : A.tBit.neg < s := (by avLt hA); omega
    have hne2 : s+128 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
    have hne3 : s+129 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
    have hne4 : s+130 ≠ A.tBit.pos := by have : A.tBit.pos < s := (by avLt hA); omega
    rw [eval_fIff2Delta1Pi1 P ⟨hne1, by omega, by omega⟩ ⟨hne2, by omega, by omega⟩
          ⟨hne3, by omega, by omega⟩ ⟨hne4, by omega, by omega⟩ ρ'
          (by rw [hLt' A.tBit.pos (by avLt hA), hLt' A.tBit.neg (by avLt hA), ha0, hc1]; exact hCompBit a.d0 cN.d1 a.ok.1 cN.ok.2.1)
          (by rw [hLt' A.tMem.pos (by avLt hA), hLt' A.tMem.neg (by avLt hA), hc0, hx1]; exact hCompMem cN.d0 X.d1 cN.ok.1 X.ok.2.1),
        hLt' A.tBit.neg (by avLt hA), hLt' A.tMem.neg (by avLt hA), ha0, hc1, hc0, hx1] at hRes
    rw [← S.bit_iff σ c]; exact hRes
  · -- Completeness (conjunct 1)
    intro hStdInit
    have h1 := eval_andList_at hACA 1 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h1
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h1
    let a := M.numeral σ
    let b := M.numeral (S.lenFn σ)
    let ρ' := update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2
    have hInst := h1 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
    have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
    have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
    have hInitAnt : eval P.le (allList [s+15, s+16, s+17]
        (imp (andList [fElemN A (s+15) (s+16) (s+17) (s+30), fRel2Sig A.tLtN.neg (s+15) (s+13) (s+41)])
             (fIff2Delta1Pi1 A.tBit.pos A.tBit.neg (s+9) (s+16) A.tMem.pos A.tMem.neg (s+15) (s+1) (s+42) (s+43) (s+44) (s+45)))) ρ' := by
      simp only [allList, List.foldr_cons, List.foldr_nil, eval]
      intro c0 c1 c2 hPremC
      let ρ'' := update (update (update ρ' (s+15) c0) (s+16) c1) (s+17) c2
      change eval P.le _ ρ'' at hPremC ⊢
      have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
        simp only [ρ'', update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15)]
        exact hLt' v hv
      have hx1'' : ρ'' (s+1) = X.d1 := by simp [ρ'', update_ne, hx1]
      have ha0'' : ρ'' (s+9) = a.d0 := by simp [ρ'', update_ne, ha0]
      have hb1'' : ρ'' (s+13) = b.d1 := by simp [ρ'', update_ne, hb1]
      have hc0'' : ρ'' (s+15) = c0 := by simp [ρ'', update]
      have hc1'' : ρ'' (s+16) = c1 := by simp [ρ'', update]
      have hc2'' : ρ'' (s+17) = c2 := by simp [ρ'', update]
      rw [eval_andList_iff] at hPremC
      have hcOk : SemElemN P A ρ c0 c1 c2 := by
        have h := hPremC (fElemN A (s+15) (s+16) (s+17) (s+30)) (by simp)
        rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hc0'', hc1'', hc2''] at h; exact h
      let cObj : CodedNat P A ρ := ⟨c0, c1, c2, hcOk⟩
      rcases hStd cObj with ⟨c, hcEq⟩
      have hc0E : c0 = (M.numeral c).d0 := congrArg CodedNat.d0 hcEq
      have hc1E : c1 = (M.numeral c).d1 := congrArg CodedNat.d1 hcEq
      have hcLt : c < S.lenFn σ := by
        have h := hPremC (fRel2Sig A.tLtN.neg (s+15) (s+13) (s+41)) (by simp)
        have hne : s+41 ≠ A.tLtN.neg := by have : A.tLtN.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tLtN.neg (by avLt hA), hc0'', hb1'', hc0E] at h
        exact (S.ltN_iff c (S.lenFn σ)).mp h
      have hne1 : s+42 ≠ A.tBit.neg := by have : A.tBit.neg < s := (by avLt hA); omega
      have hne2 : s+43 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
      have hne3 : s+44 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
      have hne4 : s+45 ≠ A.tBit.pos := by have : A.tBit.pos < s := (by avLt hA); omega
      rw [eval_fIff2Delta1Pi1 P ⟨hne1, by omega, by omega⟩ ⟨hne2, by omega, by omega⟩
            ⟨hne3, by omega, by omega⟩ ⟨hne4, by omega, by omega⟩ ρ''
            (by rw [hLt'' A.tBit.pos (by avLt hA), hLt'' A.tBit.neg (by avLt hA), ha0'', hc1'']; exact hCompBit a.d0 c1 a.ok.1 hcOk.2.1)
            (by rw [hLt'' A.tMem.pos (by avLt hA), hLt'' A.tMem.neg (by avLt hA), hc0'', hx1'']; exact hCompMem c0 X.d1 hcOk.1 X.ok.2.1),
          hLt'' A.tBit.neg (by avLt hA), hLt'' A.tMem.neg (by avLt hA), ha0'', hc1'', hc0'', hx1'', hc0E, hc1E,
          S.bit_iff σ c]
      exact hStdInit c hcLt
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
      · have hne : s+164 ≠ A.tLen.neg := by have : A.tLen.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tLen.neg (by avLt hA), ha0, hb1]
        exact (S.len_iff σ (S.lenFn σ)).mpr rfl
      · exact hInitAnt)
    have hne : s+165 ≠ A.tInit.neg := by have : A.tInit.neg < s := (by avLt hA); omega
    rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tInit.neg (by avLt hA), hx0, ha1] at hRes
    exact hRes

theorem eval_aca0_val0_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X : CodedReal P A ρ) (p : Nat) :
    SemRel2Sig P (ρ A.tVal0.neg) X.d0 (M.numeral p).d1 ↔
      stdVal S.pairFn S.lenFn S.bitRel S.kleene0Rel (realOf M X) p := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompVal0 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 15 (by simp))
  have hInitIff  := eval_aca0_init_iff P A mrdp s hA ρ hEval M hStd S
  revert X p
  intro X p
  let a := M.numeral p
  constructor
  · -- Soundness (conjunct 2)
    intro hVal0
    have h2 := eval_andList_at hACA 2 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h2
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h2
    let ρ' := update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2
    have hInst := h2 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hEx := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · have hne : s+188 ≠ A.tVal0.neg := by have : A.tVal0.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tVal0.neg (by avLt hA), hx0, ha1]; exact hVal0)
    simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
    rcases hEx with ⟨b0, b1, b2, c0, c1, c2, d0, d1, d2, hW⟩
    let ρ'' := update (update (update (update (update (update (update (update (update ρ' (s+12) b0) (s+13) b1) (s+14) b2) (s+15) c0) (s+16) c1) (s+17) c2) (s+18) d0) (s+19) d1) (s+20) d2
    change eval P.le _ ρ'' at hW
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s+20), update_ne _ (by omega : v ≠ s+19), update_ne _ (by omega : v ≠ s+18),
                 update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12)]
      exact hLt' v hv
    have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
    have ha0'' : ρ'' (s+9) = a.d0 := by simp [ρ'', update_ne, ha0]
    have hb0'' : ρ'' (s+12) = b0 := by simp [ρ'', update]
    have hb1'' : ρ'' (s+13) = b1 := by simp [ρ'', update]
    have hb2'' : ρ'' (s+14) = b2 := by simp [ρ'', update]
    have hc0'' : ρ'' (s+15) = c0 := by simp [ρ'', update]
    have hc1'' : ρ'' (s+16) = c1 := by simp [ρ'', update]
    have hc2'' : ρ'' (s+17) = c2 := by simp [ρ'', update]
    have hd0'' : ρ'' (s+18) = d0 := by simp [ρ'', update]
    have hd1'' : ρ'' (s+19) = d1 := by simp [ρ'', update]
    have hd2'' : ρ'' (s+20) = d2 := by simp [ρ'', update]
    rw [eval_andList_iff] at hW
    have hbOk : SemElemN P A ρ b0 b1 b2 := by
      have h := hW (fElemN A (s+12) (s+13) (s+14) (s+189)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hb0'', hb1'', hb2''] at h; exact h
    have hcOk : SemElemN P A ρ c0 c1 c2 := by
      have h := hW (fElemN A (s+15) (s+16) (s+17) (s+200)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hc0'', hc1'', hc2''] at h; exact h
    have hdOk : SemElemN P A ρ d0 d1 d2 := by
      have h := hW (fElemN A (s+18) (s+19) (s+20) (s+211)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hd0'', hd1'', hd2''] at h; exact h
    rcases hStd ⟨b0, b1, b2, hbOk⟩ with ⟨σ, hσEq⟩
    rcases hStd ⟨c0, c1, c2, hcOk⟩ with ⟨t, htEq⟩
    rcases hStd ⟨d0, d1, d2, hdOk⟩ with ⟨q, hqEq⟩
    have hb0E : b0 = (M.numeral σ).d0 := congrArg CodedNat.d0 hσEq
    have hb1E : b1 = (M.numeral σ).d1 := congrArg CodedNat.d1 hσEq
    have hc1E : c1 = (M.numeral t).d1 := congrArg CodedNat.d1 htEq
    have hd1E : d1 = (M.numeral q).d1 := congrArg CodedNat.d1 hqEq
    have hd2E : d2 = (M.numeral q).d2 := congrArg CodedNat.d2 hqEq
    have hPairEq : S.pairFn σ t = q := by
      have h := hW (fRelSig A.tPair.neg (s+12) (s+16) (s+20) (s+222)) (by simp)
      have hne : s+222 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
      rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt'' A.tPair.neg (by avLt hA),
          hb0'', hc1'', hd2'', hb0E, hc1E, hd2E] at h
      exact (S.pair_iff σ t q).mp h
    have hInitOk : stdInit S.lenFn S.bitRel (realOf M X) σ := by
      have h := hW (fRel2Sig A.tInit.neg s (s+13) (s+223)) (by simp)
      have hne : s+223 ≠ A.tInit.neg := by have : A.tInit.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tInit.neg (by avLt hA),
          hx0'', hb1'', hb1E] at h
      exact (hInitIff X σ).mp h
    have hK0Ok : S.kleene0Rel p (S.pairFn σ t) := by
      have h := hW (fRel2Sig A.tKleene0.neg (s+9) (s+19) (s+224)) (by simp)
      have hne : s+224 ≠ A.tKleene0.neg := by have : A.tKleene0.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tKleene0.neg (by avLt hA),
          ha0'', hd1'', hd1E] at h
      rw [hPairEq]; exact (S.kleene0_iff p q).mp h
    exact ⟨σ, t, hInitOk, hK0Ok⟩
  · -- Completeness (conjunct 3)
    rintro ⟨σ, t, hInitOk, hK0Ok⟩
    have h3 := eval_andList_at hACA 3 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h3
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h3
    let b := M.numeral σ
    let c := M.numeral t
    let d := M.numeral (S.pairFn σ t)
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2) (s+15) c.d0) (s+16) c.d1) (s+17) c.d2) (s+18) d.d0) (s+19) d.d1) (s+20) d.d2
    have hInst := h3 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2 c.d0 c.d1 c.d2 d.d0 d.d1 d.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+20), update_ne _ (by omega : v ≠ s+19), update_ne _ (by omega : v ≠ s+18),
                 update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
    have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
    have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
    have hc0 : ρ' (s+15) = c.d0 := by simp [ρ', update]
    have hc1 : ρ' (s+16) = c.d1 := by simp [ρ', update]
    have hc2 : ρ' (s+17) = c.d2 := by simp [ρ', update]
    have hd0 : ρ' (s+18) = d.d0 := by simp [ρ', update]
    have hd1 : ρ' (s+19) = d.d1 := by simp [ρ', update]
    have hd2 : ρ' (s+20) = d.d2 := by simp [ρ', update]
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hc0, hc1, hc2]; exact c.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hd0, hd1, hd2]; exact d.ok
      · have hne : s+280 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tPair.neg (by avLt hA), hb0, hc1, hd2]
        exact (S.pair_iff σ t (S.pairFn σ t)).mpr rfl
      · have hne : s+281 ≠ A.tInit.neg := by have : A.tInit.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tInit.neg (by avLt hA), hx0, hb1]
        exact (hInitIff X σ).mpr hInitOk
      · have hne : s+282 ≠ A.tKleene0.neg := by have : A.tKleene0.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tKleene0.neg (by avLt hA), ha0, hd1]
        exact (S.kleene0_iff p (S.pairFn σ t)).mpr hK0Ok)
    have hne : s+283 ≠ A.tVal0.pos := by have : A.tVal0.pos < s := (by avLt hA); omega
    rw [eval_fRel2Pi P hne (by omega) (by omega), hLt' A.tVal0.pos (by avLt hA), hx0, ha1] at hRes
    exact (hCompVal0 X.d0 a.d1 X.ok.1 a.ok.2.1).mp hRes

theorem eval_aca0_val1_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X : CodedReal P A ρ) (p : Nat) :
    SemRel2Sig P (ρ A.tVal1.neg) X.d0 (M.numeral p).d1 ↔
      stdVal S.pairFn S.lenFn S.bitRel S.kleene1Rel (realOf M X) p := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompVal1 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 16 (by simp))
  have hInitIff  := eval_aca0_init_iff P A mrdp s hA ρ hEval M hStd S
  revert X p
  intro X p
  let a := M.numeral p
  constructor
  · -- Soundness (conjunct 4)
    intro hVal1
    have h4 := eval_andList_at hACA 4 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h4
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h4
    let ρ' := update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2
    have hInst := h4 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hEx := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · have hne : s+306 ≠ A.tVal1.neg := by have : A.tVal1.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tVal1.neg (by avLt hA), hx0, ha1]; exact hVal1)
    simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
    rcases hEx with ⟨b0, b1, b2, c0, c1, c2, d0, d1, d2, hW⟩
    let ρ'' := update (update (update (update (update (update (update (update (update ρ' (s+12) b0) (s+13) b1) (s+14) b2) (s+15) c0) (s+16) c1) (s+17) c2) (s+18) d0) (s+19) d1) (s+20) d2
    change eval P.le _ ρ'' at hW
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s+20), update_ne _ (by omega : v ≠ s+19), update_ne _ (by omega : v ≠ s+18),
                 update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12)]
      exact hLt' v hv
    have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
    have ha0'' : ρ'' (s+9) = a.d0 := by simp [ρ'', update_ne, ha0]
    have hb0'' : ρ'' (s+12) = b0 := by simp [ρ'', update]
    have hb1'' : ρ'' (s+13) = b1 := by simp [ρ'', update]
    have hb2'' : ρ'' (s+14) = b2 := by simp [ρ'', update]
    have hc0'' : ρ'' (s+15) = c0 := by simp [ρ'', update]
    have hc1'' : ρ'' (s+16) = c1 := by simp [ρ'', update]
    have hc2'' : ρ'' (s+17) = c2 := by simp [ρ'', update]
    have hd0'' : ρ'' (s+18) = d0 := by simp [ρ'', update]
    have hd1'' : ρ'' (s+19) = d1 := by simp [ρ'', update]
    have hd2'' : ρ'' (s+20) = d2 := by simp [ρ'', update]
    rw [eval_andList_iff] at hW
    have hbOk : SemElemN P A ρ b0 b1 b2 := by
      have h := hW (fElemN A (s+12) (s+13) (s+14) (s+307)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hb0'', hb1'', hb2''] at h; exact h
    have hcOk : SemElemN P A ρ c0 c1 c2 := by
      have h := hW (fElemN A (s+15) (s+16) (s+17) (s+318)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hc0'', hc1'', hc2''] at h; exact h
    have hdOk : SemElemN P A ρ d0 d1 d2 := by
      have h := hW (fElemN A (s+18) (s+19) (s+20) (s+329)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hd0'', hd1'', hd2''] at h; exact h
    rcases hStd ⟨b0, b1, b2, hbOk⟩ with ⟨σ, hσEq⟩
    rcases hStd ⟨c0, c1, c2, hcOk⟩ with ⟨t, htEq⟩
    rcases hStd ⟨d0, d1, d2, hdOk⟩ with ⟨q, hqEq⟩
    have hb0E : b0 = (M.numeral σ).d0 := congrArg CodedNat.d0 hσEq
    have hb1E : b1 = (M.numeral σ).d1 := congrArg CodedNat.d1 hσEq
    have hc1E : c1 = (M.numeral t).d1 := congrArg CodedNat.d1 htEq
    have hd1E : d1 = (M.numeral q).d1 := congrArg CodedNat.d1 hqEq
    have hd2E : d2 = (M.numeral q).d2 := congrArg CodedNat.d2 hqEq
    have hPairEq : S.pairFn σ t = q := by
      have h := hW (fRelSig A.tPair.neg (s+12) (s+16) (s+20) (s+340)) (by simp)
      have hne : s+340 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
      rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt'' A.tPair.neg (by avLt hA),
          hb0'', hc1'', hd2'', hb0E, hc1E, hd2E] at h
      exact (S.pair_iff σ t q).mp h
    have hInitOk : stdInit S.lenFn S.bitRel (realOf M X) σ := by
      have h := hW (fRel2Sig A.tInit.neg s (s+13) (s+341)) (by simp)
      have hne : s+341 ≠ A.tInit.neg := by have : A.tInit.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tInit.neg (by avLt hA),
          hx0'', hb1'', hb1E] at h
      exact (hInitIff X σ).mp h
    have hK1Ok : S.kleene1Rel p (S.pairFn σ t) := by
      have h := hW (fRel2Sig A.tKleene1.neg (s+9) (s+19) (s+342)) (by simp)
      have hne : s+342 ≠ A.tKleene1.neg := by have : A.tKleene1.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tKleene1.neg (by avLt hA),
          ha0'', hd1'', hd1E] at h
      rw [hPairEq]; exact (S.kleene1_iff p q).mp h
    exact ⟨σ, t, hInitOk, hK1Ok⟩
  · -- Completeness (conjunct 5)
    rintro ⟨σ, t, hInitOk, hK1Ok⟩
    have h5 := eval_andList_at hACA 5 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h5
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h5
    let b := M.numeral σ
    let c := M.numeral t
    let d := M.numeral (S.pairFn σ t)
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2) (s+15) c.d0) (s+16) c.d1) (s+17) c.d2) (s+18) d.d0) (s+19) d.d1) (s+20) d.d2
    have hInst := h5 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2 c.d0 c.d1 c.d2 d.d0 d.d1 d.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+20), update_ne _ (by omega : v ≠ s+19), update_ne _ (by omega : v ≠ s+18),
                 update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
    have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
    have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
    have hc0 : ρ' (s+15) = c.d0 := by simp [ρ', update]
    have hc1 : ρ' (s+16) = c.d1 := by simp [ρ', update]
    have hc2 : ρ' (s+17) = c.d2 := by simp [ρ', update]
    have hd0 : ρ' (s+18) = d.d0 := by simp [ρ', update]
    have hd1 : ρ' (s+19) = d.d1 := by simp [ρ', update]
    have hd2 : ρ' (s+20) = d.d2 := by simp [ρ', update]
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hc0, hc1, hc2]; exact c.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hd0, hd1, hd2]; exact d.ok
      · have hne : s+398 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tPair.neg (by avLt hA), hb0, hc1, hd2]
        exact (S.pair_iff σ t (S.pairFn σ t)).mpr rfl
      · have hne : s+399 ≠ A.tInit.neg := by have : A.tInit.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tInit.neg (by avLt hA), hx0, hb1]
        exact (hInitIff X σ).mpr hInitOk
      · have hne : s+400 ≠ A.tKleene1.neg := by have : A.tKleene1.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tKleene1.neg (by avLt hA), ha0, hd1]
        exact (S.kleene1_iff p (S.pairFn σ t)).mpr hK1Ok)
    have hne : s+401 ≠ A.tVal1.pos := by have : A.tVal1.pos < s := (by avLt hA); omega
    rw [eval_fRel2Pi P hne (by omega) (by omega), hLt' A.tVal1.pos (by avLt hA), hx0, ha1] at hRes
    exact (hCompVal1 X.d0 a.d1 X.ok.1 a.ok.2.1).mp hRes

theorem eval_aca0_tot_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X : CodedReal P A ρ) (e : Nat) :
    SemRel2Sig P (ρ A.tTot.neg) X.d0 (M.numeral e).d1 ↔
      stdTot S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompVal0 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 15 (by simp))
  have hCompVal1 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 16 (by simp))
  have hVal0Iff  := eval_aca0_val0_iff P A mrdp s hA ρ hEval M hStd S
  have hVal1Iff  := eval_aca0_val1_iff P A mrdp s hA ρ hEval M hStd S
  revert X e
  intro X e
  let a := M.numeral e
  constructor
  · -- Soundness (conjunct 10)
    intro hTot n
    have h10 := eval_andList_at hACA 10 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h10
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h10
    let b := M.numeral n
    let c := M.numeral (S.pairFn e n)
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2) (s+15) c.d0) (s+16) c.d1) (s+17) c.d2
    have hInst := h10 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2 c.d0 c.d1 c.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
    have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
    have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
    have hc0 : ρ' (s+15) = c.d0 := by simp [ρ', update]
    have hc1 : ρ' (s+16) = c.d1 := by simp [ρ', update]
    have hc2 : ρ' (s+17) = c.d2 := by simp [ρ', update]
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hc0, hc1, hc2]; exact c.ok
      · have hne : s+632 ≠ A.tTot.neg := by have : A.tTot.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tTot.neg (by avLt hA), hx0, ha1]; exact hTot
      · have hne : s+633 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tPair.neg (by avLt hA), ha0, hb1, hc2]
        exact (S.pair_iff e n (S.pairFn e n)).mpr rfl)
    have hne0 : s+634 ≠ A.tVal0.pos := by have : A.tVal0.pos < s := (by avLt hA); omega
    have hne1 : s+635 ≠ A.tVal1.pos := by have : A.tVal1.pos < s := (by avLt hA); omega
    rw [eval_or, eval_fRel2Pi P hne0 (by omega) (by omega), eval_fRel2Pi P hne1 (by omega) (by omega),
        hLt' A.tVal0.pos (by avLt hA), hLt' A.tVal1.pos (by avLt hA), hx0, hc1] at hRes
    rcases hRes with h0 | h1
    · exact Or.inl ((hVal0Iff X (S.pairFn e n)).mp ((hCompVal0 X.d0 c.d1 X.ok.1 c.ok.2.1).mp h0))
    · exact Or.inr ((hVal1Iff X (S.pairFn e n)).mp ((hCompVal1 X.d0 c.d1 X.ok.1 c.ok.2.1).mp h1))
  · -- Completeness (conjunct 11)
    intro hStdTot
    have h11 := eval_andList_at hACA 11 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h11
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h11
    let ρ' := update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2
    have hInst := h11 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hTotAnt : eval P.le (allList [s+12, s+13, s+14, s+15, s+16, s+17]
        (imp (andList [fElemN A (s+12) (s+13) (s+14) (s+50), fElemN A (s+15) (s+16) (s+17) (s+61),
                       fRelSig A.tPair.neg (s+9) (s+13) (s+17) (s+72)])
             (or (fRel2Pi A.tVal0.pos s (s+16) (s+73)) (fRel2Pi A.tVal1.pos s (s+16) (s+74))))) ρ' := by
      simp only [allList, List.foldr_cons, List.foldr_nil, eval]
      intro b0 b1 b2 c0 c1 c2 hPremBC
      let ρ'' := update (update (update (update (update (update ρ' (s+12) b0) (s+13) b1) (s+14) b2) (s+15) c0) (s+16) c1) (s+17) c2
      change eval P.le _ ρ'' at hPremBC ⊢
      have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
        simp only [ρ'', update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                   update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12)]
        exact hLt' v hv
      have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
      have ha0'' : ρ'' (s+9) = a.d0 := by simp [ρ'', update_ne, ha0]
      have hb0'' : ρ'' (s+12) = b0 := by simp [ρ'', update]
      have hb1'' : ρ'' (s+13) = b1 := by simp [ρ'', update]
      have hb2'' : ρ'' (s+14) = b2 := by simp [ρ'', update]
      have hc0'' : ρ'' (s+15) = c0 := by simp [ρ'', update]
      have hc1'' : ρ'' (s+16) = c1 := by simp [ρ'', update]
      have hc2'' : ρ'' (s+17) = c2 := by simp [ρ'', update]
      rw [eval_andList_iff] at hPremBC
      have hbOk : SemElemN P A ρ b0 b1 b2 := by
        have h := hPremBC (fElemN A (s+12) (s+13) (s+14) (s+50)) (by simp)
        rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hb0'', hb1'', hb2''] at h; exact h
      have hcOk : SemElemN P A ρ c0 c1 c2 := by
        have h := hPremBC (fElemN A (s+15) (s+16) (s+17) (s+61)) (by simp)
        rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt'' v (hA v hv)), hc0'', hc1'', hc2''] at h; exact h
      rcases hStd ⟨b0, b1, b2, hbOk⟩ with ⟨n, hnEq⟩
      rcases hStd ⟨c0, c1, c2, hcOk⟩ with ⟨p, hpEq⟩
      have hb1E : b1 = (M.numeral n).d1 := congrArg CodedNat.d1 hnEq
      have hc1E : c1 = (M.numeral p).d1 := congrArg CodedNat.d1 hpEq
      have hc2E : c2 = (M.numeral p).d2 := congrArg CodedNat.d2 hpEq
      have hPairEq : S.pairFn e n = p := by
        have h := hPremBC (fRelSig A.tPair.neg (s+9) (s+13) (s+17) (s+72)) (by simp)
        have hne : s+72 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt'' A.tPair.neg (by avLt hA),
            ha0'', hb1'', hc2'', hb1E, hc2E] at h
        exact (S.pair_iff e n p).mp h
      have hne0 : s+73 ≠ A.tVal0.pos := by have : A.tVal0.pos < s := (by avLt hA); omega
      have hne1 : s+74 ≠ A.tVal1.pos := by have : A.tVal1.pos < s := (by avLt hA); omega
      rw [eval_or, eval_fRel2Pi P hne0 (by omega) (by omega), eval_fRel2Pi P hne1 (by omega) (by omega),
          hLt'' A.tVal0.pos (by avLt hA), hLt'' A.tVal1.pos (by avLt hA), hx0'', hc1'', hc1E]
      rw [hCompVal0 X.d0 (M.numeral p).d1 X.ok.1 (M.numeral p).ok.2.1,
          hCompVal1 X.d0 (M.numeral p).d1 X.ok.1 (M.numeral p).ok.2.1,
          hVal0Iff X p, hVal1Iff X p, ← hPairEq]
      exact hStdTot n
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · exact hTotAnt)
    have hne : s+658 ≠ A.tTot.neg := by have : A.tTot.neg < s := (by avLt hA); omega
    rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tTot.neg (by avLt hA), hx0, ha1] at hRes
    exact hRes

theorem eval_aca0_comp_tot {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (X : CodedReal P A ρ) (e : Nat)
    (hTot : SemRel2Sig P (ρ A.tTot.neg) X.d0 (M.numeral e).d1) :
    ∃ Y : CodedReal P A ρ, SemRel3Sig P (ρ A.tComp.neg) X.d0 (M.numeral e).d1 Y.d2 := by
  have hACA := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, List.getElem_cons_succ, List.getElem_cons_zero] at hACA
  revert X e hTot
  intro X e hTot
  have h12 := eval_andList_at hACA 12 (by simp)
  dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h12
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h12
  let a := M.numeral e
  let ρ' := update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2
  have hInst := h12 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2
  change eval P.le _ ρ' → eval P.le _ ρ' at hInst
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
    simp only [ρ', update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
               update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = X.d0 := by simp [ρ', update]
  have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
  have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
  have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
  have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
  have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
  have hEx := hInst (by
    rw [eval_andList_iff]
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
    · have hne : s+681 ≠ A.tTot.neg := by have : A.tTot.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tTot.neg (by avLt hA), hx0, ha1]; exact hTot)
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨y0, y1, y2, hW⟩
  let ρ'' := update (update (update ρ' (s+3) y0) (s+4) y1) (s+5) y2
  change eval P.le _ ρ'' at hW
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3)]
    exact hLt' v hv
  have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
  have ha1'' : ρ'' (s+10) = a.d1 := by simp [ρ'', update_ne, ha1]
  have hy0'' : ρ'' (s+3) = y0 := by simp [ρ'', update]
  have hy1'' : ρ'' (s+4) = y1 := by simp [ρ'', update]
  have hy2'' : ρ'' (s+5) = y2 := by simp [ρ'', update]
  rw [eval_and] at hW
  have hyOk : SemElemM P A ρ y0 y1 y2 := by
    have h := hW.1
    rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt'' v (hA v hv)), hy0'', hy1'', hy2''] at h; exact h
  have hCompOk : SemRel3Sig P (ρ A.tComp.neg) X.d0 a.d1 y2 := by
    have h := hW.2
    have hne : s+693 ≠ A.tComp.neg := by have : A.tComp.neg < s := (by avLt hA); omega
    rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt'' A.tComp.neg (by avLt hA), hx0'', ha1'', hy2''] at h; exact h
  exact ⟨⟨y0, y1, y2, hyOk⟩, hCompOk⟩

theorem eval_aca0_comp_sound {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X Y : CodedReal P A ρ) (e : Nat)
    (hCompXY : SemRel3Sig P (ρ A.tComp.neg) X.d0 (M.numeral e).d1 Y.d2) :
    stdComp S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e (realOf M Y) := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompMem  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 9 (by simp))
  have hCompVal1 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 16 (by simp))
  have hCompTot  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 19 (by simp))
  have hVal1Iff  := eval_aca0_val1_iff P A mrdp s hA ρ hEval M hStd S
  have hTotIff   := eval_aca0_tot_iff P A mrdp s hA ρ hEval M hStd S
  let a := M.numeral e
  constructor
  · -- Comp implies Tot (conjunct 13)
    have h13 := eval_andList_at hACA 13 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h13
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h13
    let ρ' := update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2
    have hInst := h13 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 Y.d0 Y.d1 Y.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have hy0 : ρ' (s+3) = Y.d0 := by simp [ρ', update]
    have hy1 : ρ' (s+4) = Y.d1 := by simp [ρ', update]
    have hy2 : ρ' (s+5) = Y.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok
      · have hne : s+727 ≠ A.tComp.neg := by have : A.tComp.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tComp.neg (by avLt hA), hx0, ha1, hy2]; exact hCompXY)
    have hne : s+728 ≠ A.tTot.pos := by have : A.tTot.pos < s := (by avLt hA); omega
    rw [eval_fRel2Pi P hne (by omega) (by omega), hLt' A.tTot.pos (by avLt hA), hx0, ha1] at hRes
    exact (hTotIff X e).mp ((hCompTot X.d0 a.d1 X.ok.1 a.ok.2.1).mp hRes)
  · -- Comp correctness (conjunct 14)
    intro n
    have h14 := eval_andList_at hACA 14 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h14
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h14
    let b := M.numeral n
    let c := M.numeral (S.pairFn e n)
    let ρ' := update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2) (s+15) c.d0) (s+16) c.d1) (s+17) c.d2
    have hInst := h14 X.d0 X.d1 X.d2 a.d0 a.d1 a.d2 Y.d0 Y.d1 Y.d2 b.d0 b.d1 b.d2 c.d0 c.d1 c.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
                 update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
                 update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
                 update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have hy0 : ρ' (s+3) = Y.d0 := by simp [ρ', update]
    have hy1 : ρ' (s+4) = Y.d1 := by simp [ρ', update]
    have hy2 : ρ' (s+5) = Y.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
    have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
    have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
    have hc0 : ρ' (s+15) = c.d0 := by simp [ρ', update]
    have hc1 : ρ' (s+16) = c.d1 := by simp [ρ', update]
    have hc2 : ρ' (s+17) = c.d2 := by simp [ρ', update]
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), hc0, hc1, hc2]; exact c.ok
      · have hne : s+784 ≠ A.tComp.neg := by have : A.tComp.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tComp.neg (by avLt hA), hx0, ha1, hy2]; exact hCompXY
      · have hne : s+785 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tPair.neg (by avLt hA), ha0, hb1, hc2]
        exact (S.pair_iff e n (S.pairFn e n)).mpr rfl)
    have hne1 : s+786 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
    have hne2 : s+787 ≠ A.tVal1.pos := by have : A.tVal1.pos < s := (by avLt hA); omega
    have hne3 : s+788 ≠ A.tVal1.neg := by have : A.tVal1.neg < s := (by avLt hA); omega
    have hne4 : s+789 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
    rw [eval_fIff2Delta1Pi1 P ⟨hne1, by omega, by omega⟩ ⟨hne2, by omega, by omega⟩
          ⟨hne3, by omega, by omega⟩ ⟨hne4, by omega, by omega⟩ ρ'
          (by rw [hLt' A.tMem.pos (by avLt hA), hLt' A.tMem.neg (by avLt hA), hb0, hy1]; exact hCompMem b.d0 Y.d1 b.ok.1 Y.ok.2.1)
          (by rw [hLt' A.tVal1.pos (by avLt hA), hLt' A.tVal1.neg (by avLt hA), hx0, hc1]; exact hCompVal1 X.d0 c.d1 X.ok.1 c.ok.2.1),
        hLt' A.tMem.neg (by avLt hA), hLt' A.tVal1.neg (by avLt hA), hb0, hy1, hx0, hc1] at hRes
    rw [hVal1Iff X (S.pairFn e n)] at hRes
    exact hRes

theorem eval_aca0_comp_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X Y : CodedReal P A ρ) (e : Nat) :
    SemRel3Sig P (ρ A.tComp.neg) X.d0 (M.numeral e).d1 Y.d2 ↔
      stdComp S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e (realOf M Y) := by
  constructor
  · exact eval_aca0_comp_sound P A mrdp s hA ρ hEval M hStd S X Y e
  · rintro ⟨hStdTot, hBits⟩
    have hTot := (eval_aca0_tot_iff P A mrdp s hA ρ hEval M hStd S X e).mpr hStdTot
    rcases eval_aca0_comp_tot P A mrdp s hA ρ hEval M X e hTot with ⟨Y', hCompXY'⟩
    have hBits' := (eval_aca0_comp_sound P A mrdp s hA ρ hEval M hStd S X Y' e hCompXY').2
    have hYEq : Y' = Y := eval_axMExt P A mrdp s hA ρ hEval Y' Y fun n => by
      rcases hStd n with ⟨k, rfl⟩
      exact (hBits' k).trans (hBits k).symm
    rw [← hYEq]; exact hCompXY'

theorem eval_aca0_jump_sound {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X Y : CodedReal P A ρ)
    (hJXY : SemRel2Sig P (ρ A.tJump.neg) X.d0 Y.d1) :
    stdJump S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) (realOf M Y) := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompMem  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 9 (by simp))
  have hCompVal0 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 15 (by simp))
  have hCompVal1 := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 16 (by simp))
  have hVal0Iff  := eval_aca0_val0_iff P A mrdp s hA ρ hEval M hStd S
  have hVal1Iff  := eval_aca0_val1_iff P A mrdp s hA ρ hEval M hStd S
  revert X Y hJXY
  intro X Y hJXY e
  have h7 := eval_andList_at hACA 7 (by simp)
  dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h7
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h7
  let a := M.numeral e
  let b := M.numeral (S.pairFn e e)
  let ρ' := update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2
  have hInst := h7 X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2
  change eval P.le _ ρ' → eval P.le _ ρ' at hInst
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
    simp only [ρ', update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
               update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
               update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
               update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = X.d0 := by simp [ρ', update]
  have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
  have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
  have hy0 : ρ' (s+3) = Y.d0 := by simp [ρ', update]
  have hy1 : ρ' (s+4) = Y.d1 := by simp [ρ', update]
  have hy2 : ρ' (s+5) = Y.d2 := by simp [ρ', update]
  have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
  have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
  have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
  have hb0 : ρ' (s+12) = b.d0 := by simp [ρ', update]
  have hb1 : ρ' (s+13) = b.d1 := by simp [ρ', update]
  have hb2 : ρ' (s+14) = b.d2 := by simp [ρ', update]
  have hRes := hInst (by
    rw [eval_andList_iff]
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
    · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt' v (hA v hv)), hb0, hb1, hb2]; exact b.ok
    · have hne : s+469 ≠ A.tJump.neg := by have : A.tJump.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tJump.neg (by avLt hA), hx0, hy1]; exact hJXY
    · have hne : s+470 ≠ A.tPair.neg := by have : A.tPair.neg < s := (by avLt hA); omega
      rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tPair.neg (by avLt hA), ha0, ha1, hb2]
      exact (S.pair_iff e e (S.pairFn e e)).mpr rfl)
  have hne1 : s+471 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
  have hne2 : s+472 ≠ A.tVal0.pos := by have : A.tVal0.pos < s := (by avLt hA); omega
  have hne3 : s+473 ≠ A.tVal1.pos := by have : A.tVal1.pos < s := (by avLt hA); omega
  have hne4 : s+474 ≠ A.tVal0.neg := by have : A.tVal0.neg < s := (by avLt hA); omega
  have hne5 : s+475 ≠ A.tVal1.neg := by have : A.tVal1.neg < s := (by avLt hA); omega
  have hne6 : s+476 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
  rw [eval_and, eval, eval, eval_or, eval_or,
      eval_fRel2Sig P hne1 (by omega) (by omega),
      eval_fRel2Pi P hne2 (by omega) (by omega),
      eval_fRel2Pi P hne3 (by omega) (by omega),
      eval_fRel2Sig P hne4 (by omega) (by omega),
      eval_fRel2Sig P hne5 (by omega) (by omega),
      eval_fRel2Pi P hne6 (by omega) (by omega),
      hLt' A.tMem.neg (by avLt hA), hLt' A.tVal0.pos (by avLt hA), hLt' A.tVal1.pos (by avLt hA),
      hLt' A.tVal0.neg (by avLt hA), hLt' A.tVal1.neg (by avLt hA), hLt' A.tMem.pos (by avLt hA),
      ha0, hy1, hx0, hb1] at hRes
  rw [hCompVal0 X.d0 b.d1 X.ok.1 b.ok.2.1, hCompVal1 X.d0 b.d1 X.ok.1 b.ok.2.1,
      hCompMem a.d0 Y.d1 a.ok.1 Y.ok.2.1,
      hVal0Iff X (S.pairFn e e), hVal1Iff X (S.pairFn e e)] at hRes
  exact ⟨hRes.1, hRes.2⟩

theorem eval_aca0_jump_tot {D : Type} (P : DegreePosetZero D)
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
  let ρ' := update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2
  have hInst := h6 X.d0 X.d1 X.d2
  change eval P.le _ ρ' → eval P.le _ ρ' at hInst
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
    simp only [ρ', update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = X.d0 := by simp [ρ', update]
  have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
  have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
  have hEx := hInst (by
    rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok)
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨y0, y1, y2, hW⟩
  let ρ'' := update (update (update ρ' (s+3) y0) (s+4) y1) (s+5) y2
  change eval P.le _ ρ'' at hW
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3)]
    exact hLt' v hv
  have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
  have hy0'' : ρ'' (s+3) = y0 := by simp [ρ'', update]
  have hy1'' : ρ'' (s+4) = y1 := by simp [ρ'', update]
  have hy2'' : ρ'' (s+5) = y2 := by simp [ρ'', update]
  rw [eval_and] at hW
  have hyOk : SemElemM P A ρ y0 y1 y2 := by
    have h := hW.1
    rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt'' v (hA v hv)), hy0'', hy1'', hy2''] at h; exact h
  have hJOk : SemRel2Sig P (ρ A.tJump.neg) X.d0 y1 := by
    have h := hW.2
    have hne : s+424 ≠ A.tJump.neg := by have : A.tJump.neg < s := (by avLt hA); omega
    rw [eval_fRel2Sig P hne (by omega) (by omega), hLt'' A.tJump.neg (by avLt hA), hx0'', hy1''] at h; exact h
  exact ⟨⟨y0, y1, y2, hyOk⟩, hJOk⟩

theorem eval_aca0_jump_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X Y : CodedReal P A ρ) :
    SemRel2Sig P (ρ A.tJump.neg) X.d0 Y.d1 ↔
      stdJump S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) (realOf M Y) := by
  constructor
  · exact eval_aca0_jump_sound P A mrdp s hA ρ hEval M hStd S X Y
  · intro hStdJ
    rcases eval_aca0_jump_tot P A mrdp s hA ρ hEval X with ⟨Y', hJXY'⟩
    have hStdJ' := eval_aca0_jump_sound P A mrdp s hA ρ hEval M hStd S X Y' hJXY'
    have hEq : Y' = Y := eval_axMExt P A mrdp s hA ρ hEval Y' Y fun n => by
      rcases hStd n with ⟨k, rfl⟩
      exact (hStdJ' k).trans (hStdJ k).symm
    rw [← hEq]; exact hJXY'

theorem eval_aca0_red_iff {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (X Y : CodedReal P A ρ) :
    SemRel2Sig P (ρ A.tRed.neg) X.d0 Y.d1 ↔
      stdRed S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) (realOf M Y) := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompRed  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 21 (by simp))
  have hTotIff   := eval_aca0_tot_iff P A mrdp s hA ρ hEval M hStd S
  have hCompIff  := eval_aca0_comp_iff P A mrdp s hA ρ hEval M hStd S
  revert X Y
  intro X Y
  constructor
  · -- Soundness (conjunct 15)
    intro hRedXY
    have h15 := eval_andList_at hACA 15 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h15
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h15
    let ρ' := update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2
    have hInst := h15 X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have hy0 : ρ' (s+3) = Y.d0 := by simp [ρ', update]
    have hy1 : ρ' (s+4) = Y.d1 := by simp [ρ', update]
    have hy2 : ρ' (s+5) = Y.d2 := by simp [ρ', update]
    have hEx := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok
      · have hne : s+812 ≠ A.tRed.neg := by have : A.tRed.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tRed.neg (by avLt hA), hx0, hy1]; exact hRedXY)
    simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
    rcases hEx with ⟨a0, a1, a2, hW⟩
    let ρ'' := update (update (update ρ' (s+9) a0) (s+10) a1) (s+11) a2
    change eval P.le _ ρ'' at hW
    have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
      simp only [ρ'', update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9)]
      exact hLt' v hv
    have hx2'' : ρ'' (s+2) = X.d2 := by simp [ρ'', update_ne, hx2]
    have hy0'' : ρ'' (s+3) = Y.d0 := by simp [ρ'', update_ne, hy0]
    have ha0'' : ρ'' (s+9) = a0 := by simp [ρ'', update]
    have ha1'' : ρ'' (s+10) = a1 := by simp [ρ'', update]
    have ha2'' : ρ'' (s+11) = a2 := by simp [ρ'', update]
    rw [eval_andList_iff] at hW
    have haOk : SemElemN P A ρ a0 a1 a2 := by
      have h := hW (fElemN A (s+9) (s+10) (s+11) (s+813)) (by simp)
      rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt'' v (hA v hv)), ha0'', ha1'', ha2''] at h; exact h
    rcases hStd ⟨a0, a1, a2, haOk⟩ with ⟨e, heEq⟩
    have ha1E : a1 = (M.numeral e).d1 := congrArg CodedNat.d1 heEq
    have hCompYX : SemRel3Sig P (ρ A.tComp.neg) Y.d0 (M.numeral e).d1 X.d2 := by
      have h := hW (fRelSig A.tComp.neg (s+3) (s+10) (s+2) (s+825)) (by simp)
      have hne : s+825 ≠ A.tComp.neg := by have : A.tComp.neg < s := (by avLt hA); omega
      rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt'' A.tComp.neg (by avLt hA),
          hy0'', ha1'', hx2'', ha1E] at h; exact h
    exact ⟨e, (hCompIff Y X e).mp hCompYX⟩
  · -- Completeness (conjunct 16 + `hCompIff`!)
    rintro ⟨e, hStdComp⟩
    have h16 := eval_andList_at hACA 16 (by simp)
    dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h16
    simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h16
    let a := M.numeral e
    let ρ' := update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2
    have hInst := h16 X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2 a.d0 a.d1 a.d2
    change eval P.le _ ρ' → eval P.le _ ρ' at hInst
    have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
      simp only [ρ', update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
                 update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
                 update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
    have hx0 : ρ' s = X.d0 := by simp [ρ', update]
    have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
    have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
    have hy0 : ρ' (s+3) = Y.d0 := by simp [ρ', update]
    have hy1 : ρ' (s+4) = Y.d1 := by simp [ρ', update]
    have hy2 : ρ' (s+5) = Y.d2 := by simp [ρ', update]
    have ha0 : ρ' (s+9) = a.d0 := by simp [ρ', update]
    have ha1 : ρ' (s+10) = a.d1 := by simp [ρ', update]
    have ha2 : ρ' (s+11) = a.d2 := by simp [ρ', update]
    have hRes := hInst (by
      rw [eval_andList_iff]
      intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl | rfl
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok
      · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok
      · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
            semElemN_congr P (fun v hv => hLt' v (hA v hv)), ha0, ha1, ha2]; exact a.ok
      · have hne : s+859 ≠ A.tTot.neg := by have : A.tTot.neg < s := (by avLt hA); omega
        rw [eval_fRel2Sig P hne (by omega) (by omega), hLt' A.tTot.neg (by avLt hA), hy0, ha1]
        exact (hTotIff Y e).mpr hStdComp.1
      · have hne : s+860 ≠ A.tComp.neg := by have : A.tComp.neg < s := (by avLt hA); omega
        rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt' A.tComp.neg (by avLt hA), hy0, ha1, hx2]
        exact (hCompIff Y X e).mpr hStdComp)
    have hne : s+861 ≠ A.tRed.pos := by have : A.tRed.pos < s := (by avLt hA); omega
    rw [eval_fRel2Pi P hne (by omega) (by omega), hLt' A.tRed.pos (by avLt hA), hx0, hy1] at hRes
    exact (hCompRed X.d0 Y.d1 X.ok.1 Y.ok.2.1).mp hRes

theorem eval_aca0_join_ideal {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (S : StdArithSpec P A ρ M)
    (hSucc : ∀ k : Nat, SemRel2Sig P (ρ A.tSucc.neg) (M.numeral k).d0 (M.numeral (k + 1)).d1)
    (X Y : CodedReal P A ρ) :
    ∃ Z : CodedReal P A ρ, stdJoin (realOf M X) (realOf M Y) (realOf M Z) := by
  have hComp := eval_andList_at hEval 1 (by simp)
  have hACA  := eval_andList_at hEval 7 (by simp)
  dsimp only [Assign, axAllComp, List.getElem_cons_succ, List.getElem_cons_zero] at hComp hACA
  have hCompMem  := eval_axComp2_iff P (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) (by avLt hA) ρ (eval_andList_at hComp 9 (by simp))
  have h8 := eval_andList_at hACA 8 (by simp)
  dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h8
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h8
  let ρ' := update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2
  have hInst := h8 X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2
  change eval P.le _ ρ' → eval P.le _ ρ' at hInst
  have hLt' : ∀ v, v < s → ρ' v = ρ v := fun v hv => by
    simp only [ρ', update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
               update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
  have hx0 : ρ' s = X.d0 := by simp [ρ', update]
  have hx1 : ρ' (s+1) = X.d1 := by simp [ρ', update]
  have hx2 : ρ' (s+2) = X.d2 := by simp [ρ', update]
  have hy0 : ρ' (s+3) = Y.d0 := by simp [ρ', update]
  have hy1 : ρ' (s+4) = Y.d1 := by simp [ρ', update]
  have hy2 : ρ' (s+5) = Y.d2 := by simp [ρ', update]
  have hEx := hInst (by
    rw [eval_and]
    exact ⟨by rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
                  semElemM_congr P (fun v hv => hLt' v (hA v hv)), hx0, hx1, hx2]; exact X.ok,
           by rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
                  semElemM_congr P (fun v hv => hLt' v (hA v hv)), hy0, hy1, hy2]; exact Y.ok⟩)
  simp only [exList, List.foldr_cons, List.foldr_nil, eval] at hEx
  rcases hEx with ⟨z0, z1, z2, hW⟩
  let ρ'' := update (update (update ρ' (s+6) z0) (s+7) z1) (s+8) z2
  change eval P.le _ ρ'' at hW
  have hLt'' : ∀ v, v < s → ρ'' v = ρ v := fun v hv => by
    simp only [ρ'', update_ne _ (by omega : v ≠ s+8), update_ne _ (by omega : v ≠ s+7), update_ne _ (by omega : v ≠ s+6)]
    exact hLt' v hv
  have hx0'' : ρ'' s = X.d0 := by simp [ρ'', update_ne, hx0]
  have hy1'' : ρ'' (s+4) = Y.d1 := by simp [ρ'', update_ne, hy1]
  have hz0'' : ρ'' (s+6) = z0 := by simp [ρ'', update]
  have hz1'' : ρ'' (s+7) = z1 := by simp [ρ'', update]
  have hz2'' : ρ'' (s+8) = z2 := by simp [ρ'', update]
  rw [eval_and] at hW
  have hzOk : SemElemM P A ρ z0 z1 z2 := by
    have h := hW.1
    rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
        semElemM_congr P (fun v hv => hLt'' v (hA v hv)), hz0'', hz1'', hz2''] at h; exact h
  let Z : CodedReal P A ρ := ⟨z0, z1, z2, hzOk⟩
  have hJoinXYZ : SemRel3Sig P (ρ A.tJoin.neg) X.d0 Y.d1 Z.d2 := by
    have h := hW.2
    have hne : s+510 ≠ A.tJoin.neg := by have : A.tJoin.neg < s := (by avLt hA); omega
    rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt'' A.tJoin.neg (by avLt hA), hx0'', hy1'', hz2''] at h; exact h
  refine ⟨Z, fun n => ?_⟩
  have h9 := eval_andList_at hACA 9 (by simp)
  dsimp only [axACA0, List.getElem_cons_succ, List.getElem_cons_zero] at h9
  simp only [allList, List.foldr_cons, List.foldr_nil, eval] at h9
  let a := M.numeral n
  let b := M.numeral (n + n)
  let c := M.numeral (n + n + 1)
  let σ' := update (update (update (update (update (update (update (update (update (update (update (update (update (update (update (update (update (update ρ s X.d0) (s+1) X.d1) (s+2) X.d2) (s+3) Y.d0) (s+4) Y.d1) (s+5) Y.d2) (s+6) Z.d0) (s+7) Z.d1) (s+8) Z.d2) (s+9) a.d0) (s+10) a.d1) (s+11) a.d2) (s+12) b.d0) (s+13) b.d1) (s+14) b.d2) (s+15) c.d0) (s+16) c.d1) (s+17) c.d2
  have hInst9 := h9 X.d0 X.d1 X.d2 Y.d0 Y.d1 Y.d2 Z.d0 Z.d1 Z.d2 a.d0 a.d1 a.d2 b.d0 b.d1 b.d2 c.d0 c.d1 c.d2
  change eval P.le _ σ' → eval P.le _ σ' at hInst9
  have hLt9 : ∀ v, v < s → σ' v = ρ v := fun v hv => by
    simp only [σ', update_ne _ (by omega : v ≠ s+17), update_ne _ (by omega : v ≠ s+16), update_ne _ (by omega : v ≠ s+15),
               update_ne _ (by omega : v ≠ s+14), update_ne _ (by omega : v ≠ s+13), update_ne _ (by omega : v ≠ s+12),
               update_ne _ (by omega : v ≠ s+11), update_ne _ (by omega : v ≠ s+10), update_ne _ (by omega : v ≠ s+9),
               update_ne _ (by omega : v ≠ s+8), update_ne _ (by omega : v ≠ s+7), update_ne _ (by omega : v ≠ s+6),
               update_ne _ (by omega : v ≠ s+5), update_ne _ (by omega : v ≠ s+4), update_ne _ (by omega : v ≠ s+3),
               update_ne _ (by omega : v ≠ s+2), update_ne _ (by omega : v ≠ s+1), update_ne _ (by omega : v ≠ s)]
  have sx0 : σ' s = X.d0 := by simp [σ', update]
  have sx1 : σ' (s+1) = X.d1 := by simp [σ', update]
  have sx2 : σ' (s+2) = X.d2 := by simp [σ', update]
  have sy0 : σ' (s+3) = Y.d0 := by simp [σ', update]
  have sy1 : σ' (s+4) = Y.d1 := by simp [σ', update]
  have sy2 : σ' (s+5) = Y.d2 := by simp [σ', update]
  have sz0 : σ' (s+6) = Z.d0 := by simp [σ', update]
  have sz1 : σ' (s+7) = Z.d1 := by simp [σ', update]
  have sz2 : σ' (s+8) = Z.d2 := by simp [σ', update]
  have sa0 : σ' (s+9) = a.d0 := by simp [σ', update]
  have sa1 : σ' (s+10) = a.d1 := by simp [σ', update]
  have sa2 : σ' (s+11) = a.d2 := by simp [σ', update]
  have sb0 : σ' (s+12) = b.d0 := by simp [σ', update]
  have sb1 : σ' (s+13) = b.d1 := by simp [σ', update]
  have sb2 : σ' (s+14) = b.d2 := by simp [σ', update]
  have sc0 : σ' (s+15) = c.d0 := by simp [σ', update]
  have sc1 : σ' (s+16) = c.d1 := by simp [σ', update]
  have sc2 : σ' (s+17) = c.d2 := by simp [σ', update]
  have hRes := hInst9 (by
    rw [eval_andList_iff]
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemM_congr P (fun v hv => hLt9 v (hA v hv)), sx0, sx1, sx2]; exact X.ok
    · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemM_congr P (fun v hv => hLt9 v (hA v hv)), sy0, sy1, sy2]; exact Y.ok
    · rw [eval_fElemM P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemM_congr P (fun v hv => hLt9 v (hA v hv)), sz0, sz1, sz2]; exact Z.ok
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt9 v (hA v hv)), sa0, sa1, sa2]; exact a.ok
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt9 v (hA v hv)), sb0, sb1, sb2]; exact b.ok
    · rw [eval_fElemN P A (by omega) (by omega) (by omega) (fun v hv => by have := hA v hv; omega),
          semElemN_congr P (fun v hv => hLt9 v (hA v hv)), sc0, sc1, sc2]; exact c.ok
    · have hne : s+577 ≠ A.tJoin.neg := by have : A.tJoin.neg < s := (by avLt hA); omega
      rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt9 A.tJoin.neg (by avLt hA), sx0, sy1, sz2]; exact hJoinXYZ
    · have hne : s+578 ≠ A.tAdd.neg := by have : A.tAdd.neg < s := (by avLt hA); omega
      rw [eval_fRelSig P hne (by omega) (by omega) (by omega), hLt9 A.tAdd.neg (by avLt hA), sa0, sa1, sb2]
      exact (S.add_iff n n (n + n)).mpr rfl
    · have hne : s+579 ≠ A.tSucc.neg := by have : A.tSucc.neg < s := (by avLt hA); omega
      rw [eval_fRel2Sig P hne (by omega) (by omega), hLt9 A.tSucc.neg (by avLt hA), sb0, sc1]
      exact hSucc (n + n))
  have hne1 : s+580 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
  have hne2 : s+581 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
  have hne3 : s+582 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
  have hne4 : s+583 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
  have hne5 : s+584 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
  have hne6 : s+585 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
  have hne7 : s+586 ≠ A.tMem.neg := by have : A.tMem.neg < s := (by avLt hA); omega
  have hne8 : s+587 ≠ A.tMem.pos := by have : A.tMem.pos < s := (by avLt hA); omega
  rw [eval_and,
      eval_fIff2Delta1Pi1 P ⟨hne1, by omega, by omega⟩ ⟨hne2, by omega, by omega⟩
        ⟨hne3, by omega, by omega⟩ ⟨hne4, by omega, by omega⟩ σ'
        (by rw [hLt9 A.tMem.pos (by avLt hA), hLt9 A.tMem.neg (by avLt hA), sb0, sz1]; exact hCompMem b.d0 Z.d1 b.ok.1 Z.ok.2.1)
        (by rw [hLt9 A.tMem.pos (by avLt hA), hLt9 A.tMem.neg (by avLt hA), sa0, sx1]; exact hCompMem a.d0 X.d1 a.ok.1 X.ok.2.1),
      eval_fIff2Delta1Pi1 P ⟨hne5, by omega, by omega⟩ ⟨hne6, by omega, by omega⟩
        ⟨hne7, by omega, by omega⟩ ⟨hne8, by omega, by omega⟩ σ'
        (by rw [hLt9 A.tMem.pos (by avLt hA), hLt9 A.tMem.neg (by avLt hA), sc0, sz1]; exact hCompMem c.d0 Z.d1 c.ok.1 Z.ok.2.1)
        (by rw [hLt9 A.tMem.pos (by avLt hA), hLt9 A.tMem.neg (by avLt hA), sa0, sy1]; exact hCompMem a.d0 Y.d1 a.ok.1 Y.ok.2.1),
      hLt9 A.tMem.neg (by avLt hA), sb0, sz1, sa0, sx1, sc0, sy1] at hRes
  exact hRes

/--
  **EXACTNESS OF ALL 7 COMPUTABILITY RELATIONS (`Init, Val0, Val1, Tot, Comp, Jump, Red`) & JUMP IDEAL CLOSURE:**
  Directly from `Formula.eval P.le (Assign A mrdp s) ρ` + `StdArithSpec` on the proved standard
  numerals `M.numeral`, EVERY ONE of `tInit, tVal0, tVal1, tTot, tComp, tJump, tRed` is exact
  (both sound AND complete via `eval_axMExt`!), and `{ realOf M X | X : CodedReal P A ρ }` is a
  genuine jump ideal (closed under `stdJump`, `stdJoin`, and downward `stdRed`)!
-/
theorem eval_axACA0_complete {D : Type} (P : DegreePosetZero D)
    (A : AssignParams) (mrdp : MrdpSpecs) (s : Nat)
    (hA : ∀ v ∈ A.vars, v < s) (ρ : Nat → D)
    (hEval : eval P.le (Assign A mrdp s) ρ)
    (M : CodedArith P.toDegreePoset (CodedNat P A ρ))
    (hStd : ∀ n : CodedNat P A ρ, ∃ k : Nat, n = M.numeral k)
    (S : StdArithSpec P A ρ M)
    (hSucc : ∀ k : Nat, SemRel2Sig P (ρ A.tSucc.neg) (M.numeral k).d0 (M.numeral (k + 1)).d1) :
    (∀ (X : CodedReal P A ρ) (σ : Nat),
      SemRel2Sig P (ρ A.tInit.neg) X.d0 (M.numeral σ).d1 ↔
        stdInit S.lenFn S.bitRel (realOf M X) σ) ∧
    (∀ (X : CodedReal P A ρ) (p : Nat),
      SemRel2Sig P (ρ A.tVal0.neg) X.d0 (M.numeral p).d1 ↔
        stdVal S.pairFn S.lenFn S.bitRel S.kleene0Rel (realOf M X) p) ∧
    (∀ (X : CodedReal P A ρ) (p : Nat),
      SemRel2Sig P (ρ A.tVal1.neg) X.d0 (M.numeral p).d1 ↔
        stdVal S.pairFn S.lenFn S.bitRel S.kleene1Rel (realOf M X) p) ∧
    (∀ (X : CodedReal P A ρ) (e : Nat),
      SemRel2Sig P (ρ A.tTot.neg) X.d0 (M.numeral e).d1 ↔
        stdTot S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e) ∧
    (∀ (X Y : CodedReal P A ρ) (e : Nat),
      SemRel3Sig P (ρ A.tComp.neg) X.d0 (M.numeral e).d1 Y.d2 ↔
        stdComp S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e (realOf M Y)) ∧
    (∀ (X Y : CodedReal P A ρ),
      SemRel2Sig P (ρ A.tJump.neg) X.d0 Y.d1 ↔
        stdJump S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) (realOf M Y)) ∧
    (∀ (X Y : CodedReal P A ρ),
      SemRel2Sig P (ρ A.tRed.neg) X.d0 Y.d1 ↔
        stdRed S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) (realOf M Y)) ∧
    ((∀ X : CodedReal P A ρ, ∃ Y : CodedReal P A ρ,
        stdJump S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) (realOf M Y)) ∧
     (∀ X Y : CodedReal P A ρ, ∃ Z : CodedReal P A ρ,
        stdJoin (realOf M X) (realOf M Y) (realOf M Z)) ∧
     (∀ (X : CodedReal P A ρ) (e : Nat),
        stdTot S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e →
        ∃ Y : CodedReal P A ρ,
          stdComp S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e (realOf M Y))) :=
  ⟨eval_aca0_init_iff P A mrdp s hA ρ hEval M hStd S,
   eval_aca0_val0_iff P A mrdp s hA ρ hEval M hStd S,
   eval_aca0_val1_iff P A mrdp s hA ρ hEval M hStd S,
   eval_aca0_tot_iff P A mrdp s hA ρ hEval M hStd S,
   eval_aca0_comp_iff P A mrdp s hA ρ hEval M hStd S,
   eval_aca0_jump_iff P A mrdp s hA ρ hEval M hStd S,
   eval_aca0_red_iff P A mrdp s hA ρ hEval M hStd S,
   fun X => let ⟨Y, hJ⟩ := eval_aca0_jump_tot P A mrdp s hA ρ hEval X
            ⟨Y, eval_aca0_jump_sound P A mrdp s hA ρ hEval M hStd S X Y hJ⟩,
   eval_aca0_join_ideal P A mrdp s hA ρ hEval M S hSucc,
   fun X e hT =>
     let ⟨Y, hC⟩ := eval_aca0_comp_tot P A mrdp s hA ρ hEval M X e
       ((eval_aca0_tot_iff P A mrdp s hA ρ hEval M hStd S X e).mpr hT)
     ⟨Y, eval_aca0_comp_sound P A mrdp s hA ρ hEval M hStd S X Y e hC⟩⟩

/-! ### 4. Explicit `MrdpCorrect` Contract (C1–C5) & End-to-End Wiring into `PhiSigma6_d`/`JumpSigma6_c` -/

/-- `stdJump` is deterministic (unique output set up to extensional equality). -/
theorem stdJump_unique (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) {R S1 S2 : Nat → Prop}
    (h1 : stdJump pairFn lenFn bitRel k0 k1 R S1)
    (h2 : stdJump pairFn lenFn bitRel k0 k1 R S2) : S1 = S2 := by
  funext k; exact propext ((h1 k).trans (h2 k).symm)

/-- `stdComp` is deterministic (unique output set up to extensional equality). -/
theorem stdComp_unique (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) {R S1 S2 : Nat → Prop} {e : Nat}
    (h1 : stdComp pairFn lenFn bitRel k0 k1 R e S1)
    (h2 : stdComp pairFn lenFn bitRel k0 k1 R e S2) : S1 = S2 := by
  funext k; exact propext ((h1.2 k).trans (h2.2 k).symm)

/-- The canonical arithmetic target predicate `R = Φ_e^{J^n(∅)}` for a good pair `(n, e)`. -/
def IsTargetReal (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) (n e : Nat) (R : Nat → Prop) : Prop :=
  ∃ J : Fin (n + 1) → (Nat → Prop),
    (∀ k, ¬ J ⟨0, Nat.zero_lt_succ n⟩ k) ∧
    (∀ i : Fin n, stdJump pairFn lenFn bitRel k0 k1 (J ⟨i.val, by omega⟩) (J ⟨i.val + 1, by omega⟩)) ∧
    stdComp pairFn lenFn bitRel k0 k1 (J ⟨n, Nat.lt_succ_self n⟩) e R

/-- Any two sets witnessing `IsTargetReal ... n e` are identical. -/
theorem isTargetReal_unique (pairFn : Nat → Nat → Nat) (lenFn : Nat → Nat)
    (bitRel k0 k1 : Nat → Nat → Prop) {n e : Nat} {R1 R2 : Nat → Prop}
    (h1 : IsTargetReal pairFn lenFn bitRel k0 k1 n e R1)
    (h2 : IsTargetReal pairFn lenFn bitRel k0 k1 n e R2) : R1 = R2 := by
  rcases h1 with ⟨J1, hJ10, hJ1Step, hC1⟩
  rcases h2 with ⟨J2, hJ20, hJ2Step, hC2⟩
  have hJEq : ∀ k (hk : k < n + 1), J1 ⟨k, hk⟩ = J2 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      funext m
      exact propext ⟨fun h => False.elim (hJ10 m h), fun h => False.elim (hJ20 m h)⟩
    | succ k ih =>
      intro hk
      have hPrev := ih (by omega)
      have hS1 := hJ1Step ⟨k, by omega⟩
      rw [hPrev] at hS1
      exact stdJump_unique pairFn lenFn bitRel k0 k1 hS1 (hJ2Step ⟨k, by omega⟩)
  rw [hJEq n (Nat.lt_succ_self n)] at hC1
  exact stdComp_unique pairFn lenFn bitRel k0 k1 hC1 hC2

/--
  **Explicit MRDP Correctness Contract (`MrdpCorrect`, C1–C5):**
  Captures the exact per-model arithmetic/computability contract on a fixed `mrdp : MrdpSpecs`
  (zero mention of `PinArith`, `Extends`, `ExtClause`, `TargetMatch`, `TargetJumpIter`, or `Assignment`):
    - `hLe`, `ideal`: `T.le = P.le` and exact-pair ideals are countable ideals in `T`;
    - `specOf` (C1–C3, C5): on every standard model `M` of `Assign A mrdp s`, the 7 elementary
      relations (`LtN`, `Pair`, `Add`, `Bit`, `Len`, `Kleene0`, `Kleene1`) match the fixed
      standard relations `(pairFn, lenFn, bitRel, kleene0Rel, kleene1Rel)`;
    - `red_iff`, `jump_eq`, `jump_ideal_of_closure` (C4): the Kleene predicates form an
      acceptable numbering matching `P.le`, `jumpStep`, and `T.IsJumpIdeal` via `degOf`.
-/
structure MrdpCorrect {D : Type} (P : DegreePosetZero D) (T : PublishedComputabilityTheorems D)
    (mrdp : MrdpSpecs) (degOf : (Nat → Prop) → D) (jumpStep : D → D) where
  hLe        : T.le = P.le
  ideal      : ∀ a b : D, T.IsCountableIdeal (InIdeal P a b)
  pairFn     : Nat → Nat → Nat
  lenFn      : Nat → Nat
  bitRel     : Nat → Nat → Prop
  kleene0Rel : Nat → Nat → Prop
  kleene1Rel : Nat → Nat → Prop
  specOf : ∀ (A : AssignParams) (s : Nat) (ρ : Nat → D),
    (∀ v ∈ A.vars, v < s) →
    eval P.le (Assign A mrdp s) ρ →
    ∀ M : CodedArith P.toDegreePoset (CodedNat P A ρ),
      M.zero.d0 = ρ A.n0_0 →
      (∀ x, SemRel2Sig P (ρ A.tSucc.neg) x.d0 (M.succ x).d1) →
      (∀ k : CodedNat P A ρ, ∃ m : Nat, k = M.numeral m) →
      ∃ S : StdArithSpec P A ρ M,
        S.pairFn = pairFn ∧ S.lenFn = lenFn ∧ S.bitRel = bitRel ∧
        S.kleene0Rel = kleene0Rel ∧ S.kleene1Rel = kleene1Rel
  red_iff : ∀ R Q : Nat → Prop,
    stdRed pairFn lenFn bitRel kleene0Rel kleene1Rel R Q ↔ P.le (degOf R) (degOf Q)
  jump_eq : ∀ R Q : Nat → Prop,
    stdJump pairFn lenFn bitRel kleene0Rel kleene1Rel R Q → degOf Q = jumpStep (degOf R)
  jump_ideal_of_closure : ∀ C : (Nat → Prop) → Prop,
    (∃ (I : D → Prop) (decodeI : D → (Nat → Prop)),
      T.IsCountableIdeal I ∧ ∀ R, C R → ∃ x, I x ∧ decodeI x = R) →
    (∃ R, C R) →
    (∀ R, C R → ∃ Q, C Q ∧ stdJump pairFn lenFn bitRel kleene0Rel kleene1Rel R Q) →
    (∀ R Q, C R → C Q → ∃ Z, C Z ∧ stdJoin R Q Z) →
    (∀ R e, C R → stdTot pairFn lenFn bitRel kleene0Rel kleene1Rel R e →
      ∃ Q, C Q ∧ stdComp pairFn lenFn bitRel kleene0Rel kleene1Rel R e Q) →
    T.IsJumpIdeal (fun d => ∃ R, C R ∧ degOf R = d)

/--
  **DERIVATION OF `Semantics.AssignRealization` FROM `MrdpCorrect` + `eval_axACA0_complete`:**
  Directly fires `eval_axACA0_complete` on all 17 `axACA0` conjuncts to prove both `red`
  and `jump` in `Semantics.AssignRealization`.
-/
theorem assignRealization_of_aca0 {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs)
    (degOf : (Nat → Prop) → D) (jumpStep : D → D)
    (C : MrdpCorrect P T mrdp degOf jumpStep) :
    AssignRealization P T mrdp degOf where
  hLe   := C.hLe
  ideal := C.ideal
  red   := by
    intro A s ρ hA hEval M hZ hS hStd X Y
    rcases C.specOf A s ρ hA hEval M hZ hS hStd with ⟨S, hP, hL, hB, hK0, hK1⟩
    have hACA := eval_axACA0_complete P A mrdp s hA ρ hEval M hStd S (fun k => hS (M.numeral k))
    have hRed := hACA.2.2.2.2.2.2.1 X Y
    rw [hP, hL, hB, hK0, hK1] at hRed
    exact hRed.trans (C.red_iff (bitsOf P A ρ M X) (bitsOf P A ρ M Y))
  jump  := by
    intro A s ρ hA hEval M hZ hS hStd
    rcases C.specOf A s ρ hA hEval M hZ hS hStd with ⟨S, hP, hL, hB, hK0, hK1⟩
    have hACA := eval_axACA0_complete P A mrdp s hA ρ hEval M hStd S (fun k => hS (M.numeral k))
    have hCl := hACA.2.2.2.2.2.2.2
    have hZ0Ok : SemElemM P A ρ (ρ A.z0_0) (ρ A.z0_1) (ρ A.z0_2) := by
      have hConst := eval_andList_at hEval 0 (by simp)
      dsimp only [Assign, axConstants, List.getElem_cons_succ, List.getElem_cons_zero] at hConst
      have h3 := eval_andList_at hConst 3 (by simp)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
      exact (eval_fElemM P A (by avLt hA) (by avLt hA) (by avLt hA)
        (fun v hv => by have := hA v hv; omega) ρ).mp h3
    let z0 : CodedReal P A ρ := ⟨ρ A.z0_0, ρ A.z0_1, ρ A.z0_2, hZ0Ok⟩
    let Fam : (Nat → Prop) → Prop := fun R => ∃ X : CodedReal P A ρ, bitsOf P A ρ M X = R
    have hFamCountable : ∃ (I : D → Prop) (decodeI : D → (Nat → Prop)),
        T.IsCountableIdeal I ∧ ∀ R, Fam R → ∃ x, I x ∧ decodeI x = R := by
      classical
      let decodeI : D → (Nat → Prop) := fun x =>
        if h : ∃ X : CodedReal P A ρ, X.d0 = x then bitsOf P A ρ M (Classical.choose h) else fun _ => False
      refine ⟨InIdeal P (ρ A.aM0) (ρ A.bM0), decodeI, C.ideal (ρ A.aM0) (ρ A.bM0), ?_⟩
      rintro R ⟨X, rfl⟩
      refine ⟨X.d0, X.ok.1.1, ?_⟩
      have hEx : ∃ Y : CodedReal P A ρ, Y.d0 = X.d0 := ⟨X, rfl⟩
      have hDec : decodeI X.d0 = bitsOf P A ρ M (Classical.choose hEx) := by simp [decodeI, hEx]
      rw [hDec]
      have hEqX : Classical.choose hEx = X :=
        codedReal_ext_of_eval P A mrdp s hA ρ hEval (Classical.choose_spec hEx)
      rw [hEqX]
    have hJI := C.jump_ideal_of_closure Fam hFamCountable ⟨bitsOf P A ρ M z0, z0, rfl⟩
      (by rintro R ⟨X, rfl⟩
          rcases hCl.1 X with ⟨Y, hJ⟩
          rw [hP, hL, hB, hK0, hK1] at hJ
          exact ⟨bitsOf P A ρ M Y, ⟨Y, rfl⟩, hJ⟩)
      (by rintro R Q ⟨X, rfl⟩ ⟨Y, rfl⟩
          rcases hCl.2.1 X Y with ⟨Z, hJoin⟩
          exact ⟨bitsOf P A ρ M Z, ⟨Z, rfl⟩, hJoin⟩)
      (by rintro R e ⟨X, rfl⟩ hTot
          have hTot' : stdTot S.pairFn S.lenFn S.bitRel S.kleene0Rel S.kleene1Rel (realOf M X) e := by
            rw [hP, hL, hB, hK0, hK1]; exact hTot
          rcases hCl.2.2 X e hTot' with ⟨Y, hComp⟩
          rw [hP, hL, hB, hK0, hK1] at hComp
          exact ⟨bitsOf P A ρ M Y, ⟨Y, rfl⟩, hComp⟩)
    have hEqPred : (fun d => ∃ R, Fam R ∧ degOf R = d) =
        (fun d => ∃ X : CodedReal P A ρ, degOf (bitsOf P A ρ M X) = d) := by
      funext d
      exact propext ⟨by rintro ⟨_, ⟨X, rfl⟩, rfl⟩; exact ⟨X, rfl⟩,
                     by rintro ⟨X, rfl⟩; exact ⟨bitsOf P A ρ M X, ⟨X, rfl⟩, rfl⟩⟩
    rwa [hEqPred] at hJI

/--
  **DERIVATION OF `Semantics.TarskiJumpBridge` FROM `MrdpCorrect` + `honest`:**
  Discharges BOTH `real` AND `jump_sound` directly via `assignRealization_of_aca0` and
  `eval_axACA0_complete` (zero `decode` assumption!).
-/
def tarskiJumpBridge_of_aca0 {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs)
    (degOf : (Nat → Prop) → D) (jumpStep : D → D)
    (C : MrdpCorrect P T mrdp degOf jumpStep)
    (honest : ∀ x : D, ∃ σ₀ : Nat → D,
      let A1     := AssignParams.mkAt 2
      let A2     := AssignParams.mkAt 82
      let bpIota := BridgeParams.mkAt 161
      σ₀ 0 = x ∧
      eval P.le (Assign A1 mrdp 200) σ₀ ∧
      eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ₀ ∧
      InIdeal P (σ₀ A1.aI) (σ₀ A1.bI) x) :
    TarskiJumpBridge P T mrdp jumpStep where
  degOf := degOf
  real  := assignRealization_of_aca0 P T mrdp degOf jumpStep C
  jump_sound := by
    intro σ
    dsimp only
    intro hAs M hZ hS hStd X Y hJ
    have hA1Lt : ∀ v ∈ (AssignParams.mkAt 2).vars, v < 200 := by decide
    rcases C.specOf (AssignParams.mkAt 2) 200 σ hA1Lt hAs M hZ hS hStd with
      ⟨S, hP, hL, hB, hK0, hK1⟩
    have hACA := eval_axACA0_complete P (AssignParams.mkAt 2) mrdp 200 hA1Lt σ hAs M hStd S
      (fun k => hS (M.numeral k))
    have hStdJ := (hACA.2.2.2.2.2.1 X Y).mp hJ
    rw [hP, hL, hB, hK0, hK1] at hStdJ
    exact C.jump_eq _ _ hStdJ
  honest := honest

/--
  **END-TO-END `ACA0`-WIRED TARSKI ADEQUACY FOR `JumpSigma6_c` / `JumpPi6_c`:**
  Directly fires `eval_axACA0_complete` (all 17 `axACA0` conjuncts!) via `MrdpCorrect`
  and `eval_jumpSigma6_c_and_jumpPi6_c_iff`!
-/
theorem eval_jumpSigma6_c_and_jumpPi6_c_with_aca0 {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs) (n : Nat)
    (degOf : (Nat → Prop) → D) (jumpStep : D → D)
    (C : MrdpCorrect P T mrdp degOf jumpStep)
    (honest : ∀ x : D, ∃ σ₀ : Nat → D,
      let A1     := AssignParams.mkAt 2
      let A2     := AssignParams.mkAt 82
      let bpIota := BridgeParams.mkAt 161
      σ₀ 0 = x ∧
      eval P.le (Assign A1 mrdp 200) σ₀ ∧
      eval P.le (ExtClause A1 A2 bpIota mrdp 81 200) σ₀ ∧
      InIdeal P (σ₀ A1.aI) (σ₀ A1.bI) x)
    (ρ : Nat → D) :
    (eval P.le (JumpSigma6_c mrdp n) ρ ↔ ρ 1 = iterN jumpStep n (ρ 0)) ∧
    (eval P.le (JumpPi6_c mrdp n) ρ ↔ ρ 1 = iterN jumpStep n (ρ 0)) :=
  eval_jumpSigma6_c_and_jumpPi6_c_iff P T mrdp n jumpStep
    (tarskiJumpBridge_of_aca0 P T mrdp degOf jumpStep C honest) ρ

private theorem assignParams_mkAt_bounds' (base : Nat) :
    ∀ v ∈ (AssignParams.mkAt base).vars, base ≤ v ∧ v < base + 79 := by
  intro v hv
  simp only [AssignParams.mkAt, AssignParams.vars, AssignParams.allTags, TagPair.vars,
             BridgeParams.mkAt, BridgeParams.vars, List.mem_append, List.flatMap_cons,
             List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

private theorem mkTriples_bounds' (base k : Nat) :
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

private theorem mkTriples_length' (start n : Nat) : (mkTriples start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [mkTriples, ih]

/--
  **DERIVATION OF `Semantics.TarskiDelta6Bridge` FROM `MrdpCorrect` + `honest`:**
  For any good pair `(n, e)` with canonical target real `target = Φ_e^{J^n(∅)}`
  (`IsTargetReal ... n e target`), discharges BOTH `real` AND `pin` directly in Lean via
  `assignRealization_of_aca0`, `eval_pinArith_chain`, `eval_axACA0_complete`, and
  `isTargetReal_unique` (zero `decode` or `pin` assumption!).
-/
def tarskiDelta6Bridge_of_aca0 {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs)
    (degOf : (Nat → Prop) → D) (jumpStep : D → D)
    (C : MrdpCorrect P T mrdp degOf jumpStep)
    (n e : Nat) (target : Nat → Prop)
    (hTarget : IsTargetReal C.pairFn C.lenFn C.bitRel C.kleene0Rel C.kleene1Rel n e target)
    (honest : ∃ σ₀ : Nat → D,
      let A1     := AssignParams.mkAt 1
      let jumps  := mkTriples 83 n
      let nums   := mkTriples (83 + 3 * n) e
      let z2     := 83 + 3 * n + 3 * e
      let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
      let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
      let sBase  := 200 + 3 * n + 3 * e
      eval P.le (Assign A1 mrdp sBase) σ₀ ∧
      eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ₀ ∧
      eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ₀) :
    TarskiDelta6Bridge P T mrdp n e (degOf target) where
  degOf := degOf
  real  := assignRealization_of_aca0 P T mrdp degOf jumpStep C
  pin   := by
    intro σ
    dsimp only
    intro hAs hPin M hZ hS hStd zd hzd0
    let A1    := AssignParams.mkAt 1
    let jumps := mkTriples 83 n
    let nums  := mkTriples (83 + 3 * n) e
    let sBase := 200 + 3 * n + 3 * e
    have hA1Lt : ∀ v ∈ A1.vars, v < sBase := fun v hv => by
      have := (assignParams_mkAt_bounds' 1 v hv).2; omega
    have hJLt : ∀ t ∈ jumps, t.1 < sBase ∧ t.2.1 < sBase ∧ t.2.2 < sBase := fun t ht => by
      have h := mkTriples_bounds' 83 n t ht; omega
    have hNLt : ∀ t ∈ nums, t.1 < sBase ∧ t.2.1 < sBase ∧ t.2.2 < sBase := fun t ht => by
      have h := mkTriples_bounds' (83 + 3 * n) e t ht; omega
    -- Pull `hSuccPi` & `hSuccFunc` from `eval_assign_standard_nat` + `axAllComp`
    rcases eval_assign_standard_nat P A1 mrdp sBase hA1Lt σ hAs with
      ⟨_, _, _, _, _, hSuccFunc, _⟩
    have hComp := eval_andList_at hAs 1 (by simp)
    change eval P.le (axAllComp A1 (sBase + 0)) σ at hComp
    dsimp only [axAllComp] at hComp
    have hCompSucc := eval_axComp2_iff P (by avLt hA1Lt) (by avLt hA1Lt) (by avLt hA1Lt)
      (by avLt hA1Lt) (by avLt hA1Lt) (by avLt hA1Lt) σ (eval_andList_at hComp 4 (by simp))
    have hSuccPi : ∀ x : CodedNat P A1 σ, SemRel2Pi P (σ A1.tSucc.pos) x.d0 (M.succ x).d1 :=
      fun x => (hCompSucc x.d0 (M.succ x).d1 x.ok.1 (M.succ x).ok.2.1).mpr (hS x)
    rcases eval_pinArith_chain P A1 mrdp jumps nums 80 81 82 sBase
        hA1Lt hJLt hNLt (by omega) (by omega) (by omega) σ hAs hPin M hZ hSuccPi hSuccFunc with
      ⟨X, zd', hzd'0, _, _, hZ0Empty, hJumpSig, _, hCompSig⟩
    have hZdEq : zd' = zd := by
      have hSame : zd'.d0 = zd.d0 := hzd'0.trans hzd0.symm
      exact codedReal_ext_of_eval P A1 mrdp sBase hA1Lt σ hAs hSame
    rw [hZdEq] at hCompSig
    rcases C.specOf A1 sBase σ hA1Lt hAs M hZ hS hStd with ⟨S, hP, hL, hB, hK0, hK1⟩
    have hACA := eval_axACA0_complete P A1 mrdp sBase hA1Lt σ hAs M hStd S (fun k => hS (M.numeral k))
    have hJLen : jumps.length = n := mkTriples_length' 83 n
    have hNLen : nums.length = e := mkTriples_length' (83 + 3 * n) e
    have hIsT : IsTargetReal C.pairFn C.lenFn C.bitRel C.kleene0Rel C.kleene1Rel n e
        (bitsOf P A1 σ M zd) := by
      refine ⟨fun i => bitsOf P A1 σ M (X ⟨i.val, by omega⟩), hZ0Empty, ?_, ?_⟩
      · intro i
        have hJ := (hACA.2.2.2.2.2.1 (X ⟨i.val, by omega⟩) (X ⟨i.val + 1, by omega⟩)).mp
          (hJumpSig ⟨i.val, by omega⟩)
        rw [hP, hL, hB, hK0, hK1] at hJ
        exact hJ
      · have hC := (hACA.2.2.2.2.1 (X ⟨jumps.length, Nat.lt_succ_self _⟩) zd nums.length).mp hCompSig
        rw [hP, hL, hB, hK0, hK1, hNLen] at hC
        have hIdx : (⟨jumps.length, Nat.lt_succ_self _⟩ : Fin (jumps.length + 1)) = ⟨n, by omega⟩ :=
          Fin.ext hJLen
        rw [hIdx] at hC
        exact hC
    exact congrArg degOf (isTargetReal_unique C.pairFn C.lenFn C.bitRel C.kleene0Rel C.kleene1Rel hIsT hTarget)
  honest := honest

/--
  **END-TO-END `ACA0`-WIRED TARSKI ADEQUACY FOR `PhiSigma6_d` / `PhiPi6_d`:**
  Directly fires `eval_pinArith_chain`, `eval_axACA0_complete`, `eval_assign_standard_nat`,
  `eval_assign_order_iso`, `eval_extends_preserves_reals`, and `one_round_persistence_elimination`
  to prove that `PhiSigma6_d mrdp n e` and `PhiPi6_d mrdp n e` define `{degOf target}` for every
  good `(n, e)` (`target = Φ_e^{J^n(∅)}`)!
-/
theorem eval_phiSigma6_d_and_phiPi6_d_with_aca0 {D : Type} (P : DegreePosetZero D)
    (T : PublishedComputabilityTheorems D) (mrdp : MrdpSpecs)
    (degOf : (Nat → Prop) → D) (jumpStep : D → D)
    (C : MrdpCorrect P T mrdp degOf jumpStep)
    (n e : Nat) (target : Nat → Prop)
    (hTarget : IsTargetReal C.pairFn C.lenFn C.bitRel C.kleene0Rel C.kleene1Rel n e target)
    (honest : ∃ σ₀ : Nat → D,
      let A1     := AssignParams.mkAt 1
      let jumps  := mkTriples 83 n
      let nums   := mkTriples (83 + 3 * n) e
      let z2     := 83 + 3 * n + 3 * e
      let A2     := AssignParams.mkAt (84 + 3 * n + 3 * e)
      let bpIota := BridgeParams.mkAt (163 + 3 * n + 3 * e)
      let sBase  := 200 + 3 * n + 3 * e
      eval P.le (Assign A1 mrdp sBase) σ₀ ∧
      eval P.le (PinArith A1 jumps nums 80 81 82 sBase) σ₀ ∧
      eval P.le (ExtClause A1 A2 bpIota mrdp z2 sBase) σ₀)
    (ρ : Nat → D) :
    (eval P.le (PhiSigma6_d mrdp n e) ρ ↔ ρ 0 = degOf target) ∧
    (eval P.le (PhiPi6_d mrdp n e) ρ ↔ ρ 0 = degOf target) :=
  eval_phiSigma6_d_and_phiPi6_d_iff P T mrdp n e (degOf target)
    (tarskiDelta6Bridge_of_aca0 P T mrdp degOf jumpStep C n e target hTarget honest) ρ

end ACA0Decode
end TuringDelta6
