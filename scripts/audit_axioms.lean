import TuringDelta6

-- Syntax
#print axioms TuringDelta6.Formula.prenex_and_closed

-- Delta6Formula (closed arithmetic degree definitions)
#print axioms TuringDelta6.Delta6Formula.assign_inPi3
#print axioms TuringDelta6.Delta6Formula.extends_inPi3
#print axioms TuringDelta6.Delta6Formula.pinArith_inPi2
#print axioms TuringDelta6.Delta6Formula.phiSigma6_inSigma6
#print axioms TuringDelta6.Delta6Formula.phiPi6_inPi6
#print axioms TuringDelta6.Delta6Formula.phiSigma6_d_inSigma6
#print axioms TuringDelta6.Delta6Formula.phiPi6_d_inPi6
#print axioms TuringDelta6.Delta6Formula.isFree_phiSigma6_d
#print axioms TuringDelta6.Delta6Formula.isFree_phiPi6_d
#print axioms TuringDelta6.Delta6Formula.all_params_lt_sBase

-- JumpRelation (closed uniform Delta_6 iterated jump relation w = x^(n))
#print axioms TuringDelta6.JumpRelation.targetJumpIter_inSigma2
#print axioms TuringDelta6.JumpRelation.jumpSigma6_c_inSigma6
#print axioms TuringDelta6.JumpRelation.jumpPi6_c_inPi6
#print axioms TuringDelta6.JumpRelation.isFree_jumpSigma6_c
#print axioms TuringDelta6.JumpRelation.isFree_jumpPi6_c
#print axioms TuringDelta6.JumpRelation.jump_params_lt_sBase

-- Algebra (Lerman 3-copy (0,1)+(0,2)+(0,1,2) closure, anti-cheat standardness, graph iso)
#print axioms TuringDelta6.Algebra.cl_idempotent
#print axioms TuringDelta6.Algebra.cl_pair_posTag
#print axioms TuringDelta6.Algebra.cl_pair_negTag
#print axioms TuringDelta6.Algebra.cl_pair02_posTag
#print axioms TuringDelta6.Algebra.cl_pair02_negTag
#print axioms TuringDelta6.Algebra.cl_triple_posTag
#print axioms TuringDelta6.Algebra.cl_triple_negTag
#print axioms TuringDelta6.Algebra.CodedArith.is_standard
#print axioms TuringDelta6.Algebra.graph_is_order_iso

-- Persistence (1-round persistence elimination, dual Delta_6 adequacy, bit-flip extraction)
#print axioms TuringDelta6.Persistence.one_round_persistence_elimination
#print axioms TuringDelta6.Persistence.dual_delta6_adequacy
#print axioms TuringDelta6.Persistence.single_bit_flip_extraction

-- ForcingBridge (Lemma 2.2 concrete decoders, partial-oracle bit-flip, OTP homeo, load-bearing assembly)
#print axioms TuringDelta6.ForcingBridge.bridgeDecoder_computes
#print axioms TuringDelta6.ForcingBridge.otpDecoder_computes
#print axioms TuringDelta6.ForcingBridge.extend_to_convergence_bit_flip
#print axioms TuringDelta6.ForcingBridge.off_branch_agrees_on_S
#print axioms TuringDelta6.ForcingBridge.finite_pigeonhole_hit
#print axioms TuringDelta6.ForcingBridge.otpHomeo_preserves_genericity
#print axioms TuringDelta6.ForcingBridge.step1_collapse_derived
#print axioms TuringDelta6.ForcingBridge.lemma_2_2_exactness

-- Semantics (Non-vacuous end-to-end Tarski-evaluation semantic bridge via AssignRealization)
#print axioms TuringDelta6.Semantics.eval_assign_standard_nat
#print axioms TuringDelta6.Semantics.eval_assign_order_iso
#print axioms TuringDelta6.Semantics.eval_axMExt
#print axioms TuringDelta6.Semantics.eval_extends_preserves_reals_standard
#print axioms TuringDelta6.Semantics.eval_pinArith_standard
#print axioms TuringDelta6.Semantics.eval_pinArith_chain
#print axioms TuringDelta6.Semantics.eval_extClause_standard
#print axioms TuringDelta6.Semantics.eval_assign_jump_tot
#print axioms TuringDelta6.Semantics.extends_I_sub
#print axioms TuringDelta6.Semantics.assignment_of_codes
#print axioms TuringDelta6.Semantics.numeral_d0_congr
#print axioms TuringDelta6.Semantics.realize_extClause_assignment
#print axioms TuringDelta6.Semantics.eval_phiSigma6_d_and_phiPi6_d_iff
#print axioms TuringDelta6.Semantics.eval_targetJumpIter_standard
#print axioms TuringDelta6.Semantics.eval_jumpSigma6_c_and_jumpPi6_c_iff

-- ACA0Decode (Direct Tarski-evaluation decoding of all 17 axACA0 axioms + countability-guarded MrdpCorrect C1-C5)
#print axioms TuringDelta6.ACA0Decode.eval_aca0_init_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_val0_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_val1_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_tot_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_comp_tot
#print axioms TuringDelta6.ACA0Decode.eval_aca0_comp_sound
#print axioms TuringDelta6.ACA0Decode.eval_aca0_comp_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_jump_tot
#print axioms TuringDelta6.ACA0Decode.eval_aca0_jump_sound
#print axioms TuringDelta6.ACA0Decode.eval_aca0_jump_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_red_iff
#print axioms TuringDelta6.ACA0Decode.eval_aca0_join_ideal
#print axioms TuringDelta6.ACA0Decode.eval_axACA0_complete
#print axioms TuringDelta6.ACA0Decode.isTargetReal_unique
#print axioms TuringDelta6.ACA0Decode.assignRealization_of_aca0
#print axioms TuringDelta6.ACA0Decode.tarskiJumpBridge_of_aca0
#print axioms TuringDelta6.ACA0Decode.eval_jumpSigma6_c_and_jumpPi6_c_with_aca0
#print axioms TuringDelta6.ACA0Decode.tarskiDelta6Bridge_of_aca0
#print axioms TuringDelta6.ACA0Decode.eval_phiSigma6_d_and_phiPi6_d_with_aca0

-- NonVacuity (Consistency, Non-Vacuity & Non-Collapse across ALL core Δ₆ parameterized interfaces)
#print axioms TuringDelta6.NonVacuity.ExactPairChain.spector_exact_pair
#print axioms TuringDelta6.NonVacuity.nonempty_degreePoset_and_codedArith
#print axioms TuringDelta6.NonVacuity.RigidChain.aut_eq_id
#print axioms TuringDelta6.NonVacuity.RigidChain.honestAssignment_extendable
#print axioms TuringDelta6.NonVacuity.nonempty_publishedComputabilityTheorems
#print axioms TuringDelta6.NonVacuity.lermanClosedUSL_toUSL0
#print axioms TuringDelta6.NonVacuity.lemma22Context_infinite_antichain
#print axioms TuringDelta6.NonVacuity.lemma22Context_bridge_not_above_C
#print axioms TuringDelta6.NonVacuity.nonempty_lemma22Context
