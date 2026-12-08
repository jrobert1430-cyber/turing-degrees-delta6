/-
  TuringDelta6/JumpRelation.lean

  Closed, zero-placeholder literal `L = {≤}` formulas for the iterated-jump RELATION
  `w = x^(n)` (two free variables `x = 0`, `w = 1`, NO pinning), built from the same
  `Assign` / `ExtClause` machinery as `Delta6Formula.lean`:

    JumpSigma6_c mrdp n  :  ∃A1 [Assign(A1) ∧ ExtClause(A1) ∧ TargetJumpIter_n(A1, x, w)]
    JumpPi6_c    mrdp n  :  ∀A1 [(Assign(A1) ∧ ExtClause(A1) ∧ x ∈ I1) → TargetJumpIter_n(A1, x, w)]

  where `TargetJumpIter_n(A1, x, w)` says
    `∃X_0, …, X_n ∈ M1 (Jump(X_i, X_{i+1}) for i < n ∧ x, w ∈ I1 ∧ R_F(X_0, x) ∧ R_F(X_n, w))`.
  `n = 1` is the Turing jump relation `w = x'`.

  WHAT IS PROVED HERE (kernel-checked, standard axioms only):
    * `jumpSigma6_c_inSigma6`, `jumpPi6_c_inPi6`  — rank, uniformly in `n` and `mrdp`;
    * `isFree_jumpSigma6_c`, `isFree_jumpPi6_c`    — every free variable is `0` or `1`;
    * `jump_params_lt_sBase`                       — every parameter index is `< 200`.
  WHAT IS NOT PROVED HERE: that these formulas define `w = x^(n)` in `(D, ≤_T)`.
  That is the same paper-level semantic claim as for `PhiSigma6_d` (Lemma 2.1, Lemma 2.2,
  honest-witness existence, rigidity), and inherits every caveat in
  `docs/VERIFICATION_BOUNDARY.md`.
-/
import TuringDelta6.Delta6Formula

namespace TuringDelta6
namespace JumpRelation
open Formula Delta6Formula

/--
  `∃X_0 … X_n ∈ M1` with `Jump(X_i, X_{i+1})`, `x, w ∈ I1`, `R_F(X_0, x)`, `R_F(X_n, w)`
  (`InSigma 2`, independent of `n`).
  Chain triples occupy `[s, s + 3(n+1))`; scratch starts at `s + 3(n+1)`.
-/
def TargetJumpIter (A1 : AssignParams) (n xVar wVar s : Nat) : Formula :=
  let x0t : Nat × Nat × Nat := (s, s + 1, s + 2)
  let rest := mkTriples (s + 3) n
  let chain := x0t :: rest
  let last := chainLast x0t rest
  let sc := s + 3 + 3 * n
  let elems := chain.map (fun t => fElemM A1 t.1 t.2.1 t.2.2 sc)
  let links := (chain.zip (chain.drop 1)).map
    (fun p => fRel2Sig A1.tJump.neg p.1.1 p.2.2.1 (sc + 11))
  exList (triplesVars chain)
    (andList ([fInIdeal xVar A1.aI A1.bI,
               fInIdeal wVar A1.aI A1.bI,
               fBridgeGraph A1.bpF x0t.1 xVar
                 (sc + 12) (sc + 13) (sc + 14) (sc + 15) (sc + 16) (sc + 17) (sc + 18),
               fBridgeGraph A1.bpF last.1 wVar
                 (sc + 19) (sc + 20) (sc + 21) (sc + 22) (sc + 23) (sc + 24) (sc + 25)]
              ++ elems ++ links))

theorem targetJumpIter_inSigma2 (A1 : AssignParams) (n xVar wVar s : Nat) :
    InSigma 2 (TargetJumpIter A1 n xVar wVar s) := by
  apply inSigma_exList
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
  rcases hφ with ((rfl | rfl | rfl | rfl) | ⟨t, _, rfl⟩) | ⟨p, _, rfl⟩
  · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
  · exact inSigma_mono (inSigma_mono (inSigma0_inIdeal _ _ _))
  · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
  · exact inSigma2_bridgeGraph _ _ _ _ _ _ _ _ _ _
  · exact inSigma2_elemM _ _ _ _ _
  · exact inSigma_mono (inSigma1_notLeJoin2 _ _ _ _)

theorem freeIn_targetJumpIter (A1 : AssignParams) (n xVar wVar s : Nat) :
    FreeIn (TargetJumpIter A1 n xVar wVar s)
      (fun v => v ∈ A1.vars ∨ v = xVar ∨ v = wVar) := by
  apply freeIn_exList
  have haI : A1.aI ∈ A1.vars := by simp [AssignParams.vars]
  have hbI : A1.bI ∈ A1.vars := by simp [AssignParams.vars]
  have hJ : A1.tJump.neg ∈ A1.vars := by
    simp [AssignParams.vars, AssignParams.allTags, TagPair.vars]
  have hbpF : ∀ v ∈ A1.bpF.vars, v ∈ A1.vars := fun v hv => by
    simp only [AssignParams.vars, List.mem_append]; exact Or.inr hv
  apply freeIn_andList
  intro φ hφ
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hφ
  rcases hφ with ((rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨p, hp, rfl⟩
  · exact freeIn_fInIdeal (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl haI)) (Or.inr (Or.inl hbI))
  · exact freeIn_fInIdeal (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl haI)) (Or.inr (Or.inl hbI))
  · exact freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inl (hbpF v hv)))
      (Or.inl (mem_triplesVars_of_mem (List.mem_cons_self)).1) (Or.inr (Or.inr (Or.inl rfl)))
  · exact freeIn_fBridgeGraph (fun v hv => Or.inr (Or.inl (hbpF v hv)))
      (Or.inl (mem_triplesVars_of_mem (chainLast_mem _ _)).1) (Or.inr (Or.inr (Or.inr rfl)))
  · have h := mem_triplesVars_of_mem (List.mem_cons.mpr ht)
    exact freeIn_fElemM (fun v hv => Or.inr (Or.inl hv)) (Or.inl h.1) (Or.inl h.2.1) (Or.inl h.2.2)
  · have h1 := mem_triplesVars_of_mem (List.of_mem_zip hp).1
    have h2 := mem_triplesVars_of_mem (List.mem_of_mem_drop (List.of_mem_zip hp).2)
    exact freeIn_fRel2Sig (Or.inr (Or.inl hJ)) (Or.inl h1.1) (Or.inl h2.2.1)

/-- Parametric `Σ₆` formula for `w = x^(n)`. -/
def JumpSigma6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (n z2 xVar wVar s : Nat) : Formula :=
  exList A1.vars
    (andList [
      Assign A1 mrdp s,
      ExtClause A1 A2 bpIota mrdp z2 s,
      TargetJumpIter A1 n xVar wVar s
    ])

/-- Parametric `Π₆` formula for `w = x^(n)` (antecedent carries `x ∈ I1`). -/
def JumpPi6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (n z2 xVar wVar s : Nat) : Formula :=
  allList A1.vars
    (imp (andList [
            Assign A1 mrdp s,
            ExtClause A1 A2 bpIota mrdp z2 s,
            fInIdeal xVar A1.aI A1.bI])
         (TargetJumpIter A1 n xVar wVar s))

theorem jumpSigma6_inSigma6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (n z2 xVar wVar s : Nat) :
    InSigma 6 (JumpSigma6 A1 A2 bpIota mrdp n z2 xVar wVar s) := by
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inPi_mono (inPi_mono (assign_inPi3 A1 mrdp s))
  · exact extClause_inPi5 A1 A2 bpIota mrdp z2 s
  · exact inPi_mono (inPi_mono (inPi_lift (targetJumpIter_inSigma2 A1 n xVar wVar s)))

theorem jumpPi6_inPi6 (A1 A2 : AssignParams) (bpIota : BridgeParams) (mrdp : MrdpSpecs)
    (n z2 xVar wVar s : Nat) :
    InPi 6 (JumpPi6 A1 A2 bpIota mrdp n z2 xVar wVar s) := by
  apply inPi_allList
  apply inPi_imp
  · apply inSigma_lift
    apply inPi_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact inPi_mono (inPi_mono (assign_inPi3 A1 mrdp s))
    · exact extClause_inPi5 A1 A2 bpIota mrdp z2 s
    · exact inPi_mono (inPi_mono (inPi_mono (inPi_mono (inPi_mono (inPi0_inIdeal _ _ _)))))
  · exact inPi_mono (inPi_mono (inPi_mono (inPi_lift (targetJumpIter_inSigma2 A1 n xVar wVar s))))

/--
  **CLOSED `Σ₆` FORMULA for `w = x^(n)`.** Layout: `x = 0`, `w = 1`, `A1 = [2, 81)`,
  `z2 = 81`, `A2 = [82, 161)`, `bpIota = [161, 168)`, all scratch binders `≥ 200`.
-/
def JumpSigma6_c (mrdp : MrdpSpecs) (n : Nat) : Formula :=
  JumpSigma6 (AssignParams.mkAt 2) (AssignParams.mkAt 82) (BridgeParams.mkAt 161) mrdp n 81 0 1 200

/-- **CLOSED `Π₆` FORMULA for `w = x^(n)`** (same layout). -/
def JumpPi6_c (mrdp : MrdpSpecs) (n : Nat) : Formula :=
  JumpPi6 (AssignParams.mkAt 2) (AssignParams.mkAt 82) (BridgeParams.mkAt 161) mrdp n 81 0 1 200

theorem jumpSigma6_c_inSigma6 (mrdp : MrdpSpecs) (n : Nat) : InSigma 6 (JumpSigma6_c mrdp n) :=
  jumpSigma6_inSigma6 _ _ _ _ _ _ _ _ _

theorem jumpPi6_c_inPi6 (mrdp : MrdpSpecs) (n : Nat) : InPi 6 (JumpPi6_c mrdp n) :=
  jumpPi6_inPi6 _ _ _ _ _ _ _ _ _

/-- Every free variable of `JumpSigma6_c mrdp n` is `x = 0` or `w = 1`. -/
theorem isFree_jumpSigma6_c (mrdp : MrdpSpecs) (n : Nat) :
    ∀ v, isFree v (JumpSigma6_c mrdp n) = true → v = 0 ∨ v = 1 := by
  unfold JumpSigma6_c JumpSigma6
  apply freeIn_exList
  apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact freeIn_mono (fun _ hv => Or.inl hv) (freeIn_assign _ _ _)
  · exact freeIn_mono (fun _ hv => Or.inl hv) (freeIn_extClause _ _ _ _ _ _)
  · exact freeIn_mono (fun _ hv => hv) (freeIn_targetJumpIter _ _ _ _ _)

/-- Every free variable of `JumpPi6_c mrdp n` is `x = 0` or `w = 1`. -/
theorem isFree_jumpPi6_c (mrdp : MrdpSpecs) (n : Nat) :
    ∀ v, isFree v (JumpPi6_c mrdp n) = true → v = 0 ∨ v = 1 := by
  unfold JumpPi6_c JumpPi6
  apply freeIn_allList
  apply freeIn_imp
  · apply freeIn_andList; intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact freeIn_mono (fun _ hv => Or.inl hv) (freeIn_assign _ _ _)
    · exact freeIn_mono (fun _ hv => Or.inl hv) (freeIn_extClause _ _ _ _ _ _)
    · exact freeIn_fInIdeal (Or.inr (Or.inl rfl))
        (Or.inl (by simp [AssignParams.vars])) (Or.inl (by simp [AssignParams.vars]))
  · exact freeIn_mono (fun _ hv => hv) (freeIn_targetJumpIter _ _ _ _ _)

/-- Every parameter index (`x`, `w`, `A1`, `z2`, `A2`, `bpIota`) is `< 200`, the scratch base. -/
theorem jump_params_lt_sBase (v : Nat) :
    v ∈ (0 :: 1 :: (AssignParams.mkAt 2).vars ++ [81] ++ (AssignParams.mkAt 82).vars
          ++ (BridgeParams.mkAt 161).vars) → v < 200 := by
  intro hv
  simp only [AssignParams.mkAt, AssignParams.vars, AssignParams.allTags, TagPair.vars,
             BridgeParams.mkAt, BridgeParams.vars, List.mem_append, List.flatMap_cons,
             List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

end JumpRelation
end TuringDelta6
