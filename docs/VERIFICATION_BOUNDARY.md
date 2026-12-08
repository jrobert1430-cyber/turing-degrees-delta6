# Verification Boundary & Referee Checklist (Core $\Delta_6$ Repository)

This file records the exact boundary between:
1. **Unconditionally kernel-verified Lean 4.36 theorems** (zero external hypotheses),
2. **Kernel-verified Lean 4.36 reductions parameterized by explicit published-theorem / forcing records** (no global `axiom` declarations; the hypotheses carry the computability-theoretic weight), and
3. **Paper-level proofs** in [paper/main.tex](../paper/main.tex) and [docs/EXPOSITION.md](EXPOSITION.md) that have not yet been refereed or instantiated on a concrete Lean formalization of $(\mathcal{D}_T, \le_T)$.

All core Lean theorems compile cleanly under `leanprover/lean4:v4.36.0` (`lake build`, **22/22 jobs**, `13,486` LOC across `9` core modules + root import, `0` errors, `0` warnings, `0` `sorry`, no custom `axiom` declarations, `0` `native_decide`/`unsafe`/`@[extern]`). Running `lake env lean scripts/audit_axioms.lean` confirms all **80 audited core headline theorems** depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(All standalone Level 2–5 lower bounds, $C_\omega$ confinement theorems, and $\Sigma_1$-bridge obstructions have been cleanly split into the companion zero-dependency Lean 4.36 repository `turing-degrees-obstructions` — 6 modules, `7,077` LOC, `60/60` audited theorems.)*

## 1. Unconditionally Kernel-Verified in Lean 4.36 (Zero External Hypotheses)

| File | LOC | Key Declarations | What It Certifies |
|---|---:|---|---|
| `TuringDelta6/Syntax.lean` | 872 | `Formula`, `Prenex`, `InSigma`, `InPi`, `prenexNeg_sound`, `prenex_and_closed`, `isFree` | Pure $\mathcal{L} = \{\le\}$ syntax, Tarski semantics, literal alternating quantifier-block hierarchy |
| `TuringDelta6/Delta6Formula.lean` | 3,190 | `Assign` (12 conjuncts incl. `axMExt`), `Extends`, `PinArith`, `PhiSigma6_d`, `PhiPi6_d`, `isFree_phiSigma6_d`/`Pi6_d`, `all_params_lt_sBase` | Zero-placeholder closed $\Delta_6$ formula family indexed by `MrdpSpecs`, exact $\Sigma_6/\Pi_6$ prenex ranks, sole free var `x = 0` (`11,524` binders, `0` shadows via Python AST check) |
| `TuringDelta6/JumpRelation.lean` | 194 | `TargetJumpIter`, `JumpSigma6_c`, `JumpPi6_c`, `isFree_jumpSigma6_c`/`Pi6_c`, `jump_params_lt_sBase` | Closed uniform $\Delta_6$ formula family for $w = x^{(n)}$ (`x = 0, w = 1`, `11,514` binders, `0` shadows via Python AST check) |
| `TuringDelta6/Algebra.lean` | 562 | `cl_idempotent`, `cl_pair_posTag`/`negTag`, `cl_pair02_*`, `cl_triple_*`, `graph_is_order_iso` | 3-copy `(0,1)+(0,2)+(0,1,2)` closure algebra & order-isomorphism soundness |
| `TuringDelta6/Persistence.lean` | 473 | `single_bit_flip_extraction` | Combinatorial bit-flip extraction on total Boolean functionals |
| `TuringDelta6/ForcingBridge.lean` | 1,149 | `bridgeDecoder_computes`, `otpDecoder_computes`, `extend_to_convergence_bit_flip`, `off_branch_agrees_on_S`, `finite_pigeonhole_hit`, `otpHomeo_preserves_genericity` | Concrete `(⇐)` finite-use decoders, partial-oracle bit-flip walk, off-branch invariance, pigeonhole, XOR OTP homeomorphism + $n$-genericity preservation |
| `TuringDelta6/Semantics.lean` | 3,538 | `eval_assign_order_iso`, `eval_axMExt`, `eval_extends_preserves_reals`, `eval_assign_jump_tot`, `extends_I_sub`, `assignment_of_codes`, `numeral_d0_congr`, `eval_targetJumpIter_standard` | Direct Tarski-evaluation (`Formula.eval P.le`) theorems on the literal ASTs |
| `TuringDelta6/ACA0Decode.lean` | 1,801 | `eval_aca0_init_iff`..`eval_aca0_red_iff`, `eval_aca0_join_ideal`, `eval_axACA0_complete`, `isTargetReal_unique` | Direct Tarski-evaluation decoding of all 17 `axACA0` conjuncts (completeness via `eval_axMExt`) |
| `TuringDelta6/NonVacuity.lean` | 1,698 | `ExactPairChain`, `RigidChain`, `lermanClosedUSL_toUSL0`, `nonempty_lemma22Context` (`DegOp`), `lemma22Context_infinite_antichain`, `lemma22Context_bridge_not_above_C` | Explicit `Nonempty` consistency models & non-collapse proofs for all core abstract interfaces |

## 2. Parameterized Reductions & Paper-Level Components

- **`Algebra.CodedArith.is_standard` / `Semantics.eval_assign_standard_nat`:** Modulo Spector (1956) Exact Pair Theorem (`DegreePoset.spector_exact_pair`).
- **`Persistence.one_round_persistence_elimination` / `dual_delta6_adequacy`:** Modulo `PublishedComputabilityTheorems` (Slaman–Woodin 2005 Theorems 3.2.3/3.2.4, 4.1.4/7.2.4, 4.1.7, 4.4.3 + OpenAI Rigidity Theorem).
- **`ForcingBridge.step1_collapse_derived` / `lemma_2_2_exactness`:** Modulo computability-restricted `Lemma22Context` (`IsComputable`; abstract `DegOp` consistency witnessed in `NonVacuity.lean`; concrete Cohen 2-genericity forcing over $(\mathcal{D}_T, \le_T)$ remains paper-level in `paper/main.tex` §4).
- **`Semantics` + `ACA0Decode` End-to-End Theorems:** Parameterized by per-model `AssignRealization` (derived in `ACA0Decode.lean` from countability-guarded `MrdpCorrect` C1–C5 + `eval_axACA0_complete`) + `PublishedComputabilityTheorems` + `honest`. Instantiating concrete MRDP polynomials satisfying C1–C5, honest-witness existence (Lemma 2.3), and a concrete Lean formalization of $(\mathcal{D}_T, \le_T)$ remain paper-level.
