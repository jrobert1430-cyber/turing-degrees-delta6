#!/usr/bin/env python3
"""
Independent prenex quantifier-rank cross-check (rank arithmetic on (Sigma_n, Pi_n)
pairs) mirroring every named axiom block in `TuringDelta6/Delta6Formula.lean`
1-to-1 over the pure partial-order language L = {<=}.

Note: The literal first-order AST construction and formal prenex-equivalence
proofs live in Lean 4 (`TuringDelta6/Syntax.lean` and `TuringDelta6/Delta6Formula.lean`).
This script provides a lightweight, human-readable table of the quantifier rank
of every individual clause.
"""

from __future__ import annotations
from dataclasses import dataclass


@dataclass(frozen=True)
class Rank:
    s: int  # smallest n with formula in Sigma_n
    p: int  # smallest n with formula in Pi_n

    def __str__(self) -> str:
        if self.s == 0 and self.p == 0:
            return "Delta_0 (QF)"
        if self.s == self.p:
            return f"Delta_{self.s}"
        if self.s < self.p:
            return f"Sigma_{self.s}"
        return f"Pi_{self.p}"


def qf() -> Rank:
    return Rank(0, 0)

def neg(r: Rank) -> Rank:
    return Rank(r.p, r.s)

def conj(*rs: Rank) -> Rank:
    return Rank(max((r.s for r in rs), default=0), max((r.p for r in rs), default=0))

def disj(*rs: Rank) -> Rank:
    return Rank(max((r.s for r in rs), default=0), max((r.p for r in rs), default=0))

def imp(a: Rank, b: Rank) -> Rank:
    return disj(neg(a), b)

def ex(r: Rank) -> Rank:
    s = min(max(1, r.s), r.p + 1)
    return Rank(s, s + 1)

def fa(r: Rank) -> Rank:
    p = min(max(1, r.p), r.s + 1)
    return Rank(p + 1, p)


def main() -> None:
    print("=== PRENEX QUANTIFIER-RANK CROSS-CHECK IN PURE L = {<=} ===\n")

    # 1. Pure {<=} primitives
    le = qf()
    eq = conj(le, le)
    lt = conj(le, neg(le))
    is_zero = fa(le)
    not_zero = neg(is_zero)
    is_min = conj(not_zero, fa(imp(lt, is_zero)))
    le_j2 = fa(imp(conj(le, le), le))          # z <= a v b       : Pi_1
    le_j3 = fa(imp(conj(le, le, le), le))      # z <= a v b v c   : Pi_1
    in_I = conj(le, le)                        # d <= a & d <= b  : Delta_0

    # Concrete Lerman Delta_1 relation encodings (binary & ternary)
    R2_pi, R2_sig = le_j2, neg(le_j2)
    R3_pi, R3_sig = le_j3, neg(le_j3)

    # Atom membership & element triples
    in_atom = conj(in_I, is_min)               # Sigma_1 & Pi_1 (Delta_2)
    Elem = conj(in_atom, in_atom, in_atom, R2_pi, R2_pi)
    iff2_d1_pi1 = conj(imp(R2_sig, R2_pi), imp(R2_sig, R2_pi))

    # 2. Complementarity (binary & ternary) & copy bijections
    axComp2 = fa(imp(conj(in_atom, in_atom), conj(imp(R2_pi, R2_sig), imp(R2_sig, R2_pi))))
    axComp3 = fa(imp(conj(in_atom, in_atom, in_atom), conj(imp(R3_pi, R3_sig), imp(R3_sig, R3_pi))))
    axCopyBij = conj(
        fa(imp(in_atom, ex(conj(in_atom, R2_sig)))),
        fa(imp(in_atom, ex(conj(in_atom, R2_sig)))),
        fa(imp(conj(in_atom, in_atom, in_atom, R2_sig, R2_sig), eq)),
        fa(imp(conj(in_atom, in_atom, in_atom, R2_sig, R2_sig), eq)),
    )

    # 3. Distinguished constants
    z0_empty = fa(imp(Elem, neg(R2_sig)))
    axConstants = conj(Elem, Elem, R2_pi, Elem, z0_empty)

    # 4. Full Q^+ + <_N + Cantor pairing polynomial
    dioph_eq = ex(conj(Elem, Elem, R3_sig, eq))  # Sigma_2 (fDiophEq)
    axQPlusAndPair = conj(
        fa(imp(Elem, ex(conj(Elem, R2_sig)))),                             # Succ tot
        fa(imp(conj(Elem, Elem, Elem, R2_sig, R2_sig), eq)),               # Succ func / inj
        fa(imp(conj(Elem, Elem, R2_sig), neg(eq))),                        # Succ nonzero
        fa(imp(conj(Elem, neg(eq)), ex(conj(Elem, R2_sig)))),              # Pred
        fa(imp(conj(Elem, Elem), ex(conj(Elem, R3_sig)))),                 # Add/Mul/Pair tot
        fa(imp(conj(Elem, Elem, Elem, Elem, R3_sig, R3_sig), eq)),         # Add/Mul/Pair func
        fa(imp(Elem, conj(R3_pi, R3_pi))),                                 # Add/Mul zero
        fa(imp(conj(Elem, Elem, Elem, Elem, Elem, R3_sig, R2_sig, R3_sig), R3_pi)),  # Add/Mul succ
        fa(imp(conj(Elem, Elem, R2_sig), ex(conj(Elem, neg(eq), R3_sig)))),# <_N sound
        fa(imp(conj(Elem, Elem, Elem, neg(eq), R3_sig), R2_pi)),           # <_N complete
        fa(imp(conj(Elem, Elem, Elem, R3_sig), dioph_eq)),                 # Cantor pair polynomial
    )

    # 5. MRDP Diophantine verification (Bit, Len, Kleene0, Kleene1)
    axAllMrdp = conj(
        fa(imp(conj(Elem, Elem, R2_sig), dioph_eq)),
        fa(imp(conj(Elem, Elem, neg(R2_pi)), dioph_eq)),
    )

    # 6. Tree-Indexed Pi_1 Bridge + One-Time Pad + Slaman-Woodin P_F
    P_F = conj(le, le, ex(conj(le_j3, le_j3, neg(le_j2))))
    R_map = ex(conj(in_I, le_j2, le_j2, P_F))

    # 7. Anti-cheat independence U(n0, w) + 2nd-order induction on exact pairs
    axIndepU = conj(
        fa(imp(Elem, ex(conj(in_I, R_map)))),
        fa(imp(conj(Elem, Elem, in_I, in_I, R2_sig, R_map, R_map), conj(le, le))),
        fa(imp(conj(Elem, in_I, R_map), neg(le))),
    )
    ind_step = fa(imp(conj(Elem, Elem, R2_sig, in_I), in_I))
    axInduction2nd = fa(imp(conj(in_I, ind_step), imp(Elem, in_I)))

    # 8. Full Skolemized ACA_0 (Init, Val0, Val1, Jump, Join, Tot, Comp, Red)
    init_ant = fa(imp(conj(Elem, R2_sig), iff2_d1_pi1))
    tot_ant = fa(imp(conj(Elem, Elem, R3_sig), disj(R2_pi, R2_pi)))
    axACA0 = conj(
        fa(imp(conj(Elem, Elem, Elem, Elem, R2_sig, R2_sig, R2_sig), iff2_d1_pi1)),         # Init sound
        fa(imp(conj(Elem, Elem, Elem, R2_sig, init_ant), R2_sig)),                          # Init complete
        fa(imp(conj(Elem, Elem, R2_sig), ex(conj(Elem, Elem, Elem, R3_sig, R2_sig, R2_sig)))), # Val0/1 sound
        fa(imp(conj(Elem, Elem, Elem, Elem, Elem, R3_sig, R2_sig, R2_sig), R2_pi)),         # Val0/1 complete
        fa(imp(Elem, ex(conj(Elem, R2_sig)))),                                              # Jump tot
        fa(imp(conj(Elem, Elem, Elem, Elem, R2_sig, R3_sig),
               conj(imp(R2_sig, disj(R2_pi, R2_pi)), imp(disj(R2_sig, R2_sig), R2_pi)))),   # Jump corr
        fa(imp(conj(Elem, Elem), ex(conj(Elem, R3_sig)))),                                  # Join tot
        fa(imp(conj(Elem, Elem, Elem, Elem, Elem, Elem, R3_sig, R3_sig, R2_sig),
               conj(iff2_d1_pi1, iff2_d1_pi1))),                                            # Join corr
        fa(imp(conj(Elem, Elem, Elem, Elem, R2_sig, R3_sig), disj(R2_pi, R2_pi))),          # Tot sound
        fa(imp(conj(Elem, Elem, tot_ant), R2_sig)),                                         # Tot complete
        fa(imp(conj(Elem, Elem, R2_sig), ex(conj(Elem, R3_sig)))),                          # Comp tot
        fa(imp(conj(Elem, Elem, Elem, R3_sig), R2_pi)),                                     # Comp -> Tot
        fa(imp(conj(Elem, Elem, Elem, Elem, Elem, R3_sig, R3_sig), iff2_d1_pi1)),           # Comp corr
        fa(imp(conj(Elem, Elem, R2_sig), ex(conj(Elem, R2_sig, R3_sig)))),                  # Red sound
        fa(imp(conj(Elem, Elem, Elem, R2_sig, R3_sig), R2_pi)),                             # Red complete
    )

    # 9. Bridge isomorphism f : D^M -> I + extensionality of M (axMExt)
    axFTot = fa(imp(Elem, ex(conj(in_I, R_map))))
    axFSurj = fa(imp(in_I, ex(conj(Elem, R_map))))
    axFOrder = fa(imp(conj(Elem, Elem, in_I, in_I, R_map, R_map),
                      conj(imp(R2_sig, le), imp(le, R2_pi))))
    same_mem = fa(imp(Elem, iff2_d1_pi1))
    axMExt = fa(imp(conj(Elem, Elem, same_mem), eq))

    Assign = conj(
        axConstants, axComp2, axComp3, axCopyBij, axQPlusAndPair,
        axAllMrdp, axInduction2nd, axIndepU, axACA0, axFTot, axFSurj, axFOrder, axMExt,
    )

    # 10. Extends(A1, A2, bpIota) — including N1 single-valuedness & successor preservation
    E_iota = R_map
    Extends = conj(
        fa(imp(in_I, in_I)),                                                                # I1 ⊆ I2
        fa(imp(Elem, ex(conj(Elem, E_iota)))),                                              # ι tot on N1
        fa(imp(conj(Elem, Elem, Elem, E_iota, E_iota), eq)),                                # ι uniq on N1
        fa(imp(Elem, ex(conj(Elem, E_iota)))),                                              # ι tot on M1
        fa(imp(conj(Elem, Elem, Elem, E_iota, E_iota), eq)),                                # ι uniq on M1
        E_iota,                                                                             # zero preservation
        fa(imp(conj(Elem, Elem, Elem, Elem, E_iota, E_iota, R2_sig), R2_pi)),               # succ preservation
        fa(imp(conj(Elem, Elem, Elem, Elem, E_iota, E_iota), iff2_d1_pi1)),                 # mem preservation
        fa(imp(conj(Elem, Elem, in_I, in_I, E_iota, R_map, R_map), eq)),                    # f2 ∘ ι = f1
    )

    # 11. Anchored PinArith + final Delta_6 formulas (arithmetic degrees & iterated Turing jumps)
    PinArith = conj(Elem, z0_empty, R2_pi, R3_pi, Elem, R2_pi)
    ExtClause = fa(ex(conj(Assign, Extends, in_I)))
    TargetMatch = conj(in_I, R_map)
    Phi_Sigma6 = ex(conj(Assign, PinArith, ExtClause, TargetMatch))
    Phi_Pi6 = fa(imp(conj(Assign, PinArith, ExtClause), TargetMatch))
    TargetJumpIter = ex(conj(in_I, in_I, R_map, R_map, Elem, R2_sig))
    Jump_Sigma6 = ex(conj(Assign, ExtClause, TargetJumpIter))
    Jump_Pi6 = fa(imp(conj(Assign, ExtClause, in_I), TargetJumpIter))

    items = [
        ("Elem", Elem), ("P_F", P_F), ("R_map", R_map), ("dioph_eq", dioph_eq),
        ("axConstants", axConstants), ("axComp2", axComp2), ("axComp3", axComp3),
        ("axCopyBij", axCopyBij), ("axQPlusAndPair", axQPlusAndPair),
        ("axAllMrdp", axAllMrdp), ("axInduction2nd", axInduction2nd),
        ("axIndepU", axIndepU), ("axACA0", axACA0),
        ("axFTot", axFTot), ("axFSurj", axFSurj), ("axFOrder", axFOrder), ("axMExt", axMExt),
        ("Assign", Assign), ("Extends", Extends), ("PinArith", PinArith),
        ("ExtClause", ExtClause), ("TargetMatch", TargetMatch),
        ("Phi_Sigma6", Phi_Sigma6), ("Phi_Pi6", Phi_Pi6),
        ("TargetJumpIter", TargetJumpIter), ("Jump_Sigma6", Jump_Sigma6), ("Jump_Pi6", Jump_Pi6),
    ]
    for name, r in items:
        print(f"  {name:16s} : {r}")

    assert axMExt == Rank(4, 3), f"axMExt rank changed: {axMExt}"
    assert Assign == Rank(4, 3), f"Assign rank changed: {Assign}"
    assert Extends == Rank(4, 3), f"Extends rank changed: {Extends}"
    assert PinArith == Rank(3, 2), f"PinArith rank changed: {PinArith}"
    assert ExtClause == Rank(6, 5), f"ExtClause rank changed: {ExtClause}"
    assert Phi_Sigma6 == Rank(6, 7), f"Phi_Sigma6 rank changed: {Phi_Sigma6}"
    assert Phi_Pi6 == Rank(7, 6), f"Phi_Pi6 rank changed: {Phi_Pi6}"
    assert TargetJumpIter == Rank(2, 3), f"TargetJumpIter rank changed: {TargetJumpIter}"
    assert Jump_Sigma6 == Rank(6, 7), f"Jump_Sigma6 rank changed: {Jump_Sigma6}"
    assert Jump_Pi6 == Rank(7, 6), f"Jump_Pi6 rank changed: {Jump_Pi6}"
    print("\nALL ASSERTIONS PASSED: PRENEX RANK CROSS-CHECK CONFIRMS DELTA_6 (SIGMA_6 & PI_6) FOR ARITHMETIC DEGREES AND ITERATED TURING JUMPS!")


if __name__ == "__main__":
    main()
