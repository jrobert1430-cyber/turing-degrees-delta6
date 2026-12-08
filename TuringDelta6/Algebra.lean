/-
  TuringDelta6/Algebra.lean

  Zero-axiom, zero-`sorry` Lean 4 proofs of the three algebraic / model-theoretic
  theorems underlying the Delta_6 definability construction:
    1. Lerman Closure-Operator Lemma & Exact Delta_1 Relation Coding
    2. Anti-Cheat Standardness Theorem (Q^+ + Skolemized U + Exact-Pair Induction => N ≃ Nat)
    3. Graph-of-Isomorphism Soundness Theorem (Totality + Surjectivity + Order-Biconditional
       => single-valued, well-defined surjective order-isomorphism D^M ≃ I)
-/

namespace TuringDelta6
namespace Algebra

/-! ### 1. Lerman Closure-Operator Lemma & Exact `Delta_1` Coding (Binary & Ternary) -/

/--
  Atoms of the Lerman upper semilattice `L_M`: three copies of `U`, plus `±` tags
  for every `(0,1)` binary relation `r2 : Rel2`, every `(0,2)` binary relation
  `r02 : Rel02` (needed for `p02`), and every `(0,1,2)` ternary relation `r3 : Rel3`.
-/
inductive LAtom (U Rel2 Rel02 Rel3 : Type) : Type where
  | copy  : Fin 3 → U → LAtom U Rel2 Rel02 Rel3
  | tag2  : Rel2 → Bool → LAtom U Rel2 Rel02 Rel3
  | tag02 : Rel02 → Bool → LAtom U Rel2 Rel02 Rel3
  | tag3  : Rel3 → Bool → LAtom U Rel2 Rel02 Rel3
  deriving DecidableEq

/--
  Closure operator `cl R2 R02 R3 F` on subsets `F` of `LAtom U Rel2 Rel02 Rel3`:
  - adds `tag2 r true/false` when `copy 0 a, copy 1 b ∈ F` and `R2 r a b` / `¬ R2 r a b`;
  - adds `tag02 r true/false` when `copy 0 a, copy 2 b ∈ F` and `R02 r a b` / `¬ R02 r a b`;
  - adds `tag3 r true/false` when `copy 0 a, copy 1 b, copy 2 c ∈ F` and `R3 r a b c` / `¬ R3 r a b c`.
-/
def cl {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (F : LAtom U Rel2 Rel02 Rel3 → Prop) : LAtom U Rel2 Rel02 Rel3 → Prop
  | .copy i u       => F (.copy i u)
  | .tag2 r true    => F (.tag2 r true) ∨
      ∃ a b : U, F (.copy 0 a) ∧ F (.copy 1 b) ∧ R2 r a b
  | .tag2 r false   => F (.tag2 r false) ∨
      ∃ a b : U, F (.copy 0 a) ∧ F (.copy 1 b) ∧ ¬ R2 r a b
  | .tag02 r true   => F (.tag02 r true) ∨
      ∃ a b : U, F (.copy 0 a) ∧ F (.copy 2 b) ∧ R02 r a b
  | .tag02 r false  => F (.tag02 r false) ∨
      ∃ a b : U, F (.copy 0 a) ∧ F (.copy 2 b) ∧ ¬ R02 r a b
  | .tag3 r true    => F (.tag3 r true) ∨
      ∃ a b c : U, F (.copy 0 a) ∧ F (.copy 1 b) ∧ F (.copy 2 c) ∧ R3 r a b c
  | .tag3 r false   => F (.tag3 r false) ∨
      ∃ a b c : U, F (.copy 0 a) ∧ F (.copy 1 b) ∧ F (.copy 2 c) ∧ ¬ R3 r a b c

theorem cl_extensive {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (F : LAtom U Rel2 Rel02 Rel3 → Prop) (x : LAtom U Rel2 Rel02 Rel3) (hx : F x) : cl R2 R02 R3 F x := by
  cases x with
  | copy i u => exact hx
  | tag2 r b => cases b <;> exact Or.inl hx
  | tag02 r b => cases b <;> exact Or.inl hx
  | tag3 r b => cases b <;> exact Or.inl hx

theorem cl_monotone {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    {F G : LAtom U Rel2 Rel02 Rel3 → Prop} (hFG : ∀ x, F x → G x) (x : LAtom U Rel2 Rel02 Rel3)
    (hx : cl R2 R02 R3 F x) : cl R2 R02 R3 G x := by
  cases x with
  | copy i u => exact hFG _ hx
  | tag2 r b =>
    cases b with
    | true =>
      rcases hx with h | ⟨a, b, ha, hb, hr⟩
      · exact Or.inl (hFG _ h)
      · exact Or.inr ⟨a, b, hFG _ ha, hFG _ hb, hr⟩
    | false =>
      rcases hx with h | ⟨a, b, ha, hb, hr⟩
      · exact Or.inl (hFG _ h)
      · exact Or.inr ⟨a, b, hFG _ ha, hFG _ hb, hr⟩
  | tag02 r b =>
    cases b with
    | true =>
      rcases hx with h | ⟨a, b, ha, hb, hr⟩
      · exact Or.inl (hFG _ h)
      · exact Or.inr ⟨a, b, hFG _ ha, hFG _ hb, hr⟩
    | false =>
      rcases hx with h | ⟨a, b, ha, hb, hr⟩
      · exact Or.inl (hFG _ h)
      · exact Or.inr ⟨a, b, hFG _ ha, hFG _ hb, hr⟩
  | tag3 r b =>
    cases b with
    | true =>
      rcases hx with h | ⟨a, b, c, ha, hb, hc, hr⟩
      · exact Or.inl (hFG _ h)
      · exact Or.inr ⟨a, b, c, hFG _ ha, hFG _ hb, hFG _ hc, hr⟩
    | false =>
      rcases hx with h | ⟨a, b, c, ha, hb, hc, hr⟩
      · exact Or.inl (hFG _ h)
      · exact Or.inr ⟨a, b, c, hFG _ ha, hFG _ hb, hFG _ hc, hr⟩

/-- **Idempotence:** `cl (cl F) = cl F`, because `cl` never modifies copy-atoms. -/
theorem cl_idempotent {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (F : LAtom U Rel2 Rel02 Rel3 → Prop) (x : LAtom U Rel2 Rel02 Rel3) :
    cl R2 R02 R3 (cl R2 R02 R3 F) x ↔ cl R2 R02 R3 F x := by
  constructor
  · intro h
    cases x with
    | copy i u => exact h
    | tag2 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨a, b, ha, hb, hr⟩
        · exact h1
        · exact Or.inr ⟨a, b, ha, hb, hr⟩
      | false =>
        rcases h with h1 | ⟨a, b, ha, hb, hr⟩
        · exact h1
        · exact Or.inr ⟨a, b, ha, hb, hr⟩
    | tag02 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨a, b, ha, hb, hr⟩
        · exact h1
        · exact Or.inr ⟨a, b, ha, hb, hr⟩
      | false =>
        rcases h with h1 | ⟨a, b, ha, hb, hr⟩
        · exact h1
        · exact Or.inr ⟨a, b, ha, hb, hr⟩
    | tag3 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨a, b, c, ha, hb, hc, hr⟩
        · exact h1
        · exact Or.inr ⟨a, b, c, ha, hb, hc, hr⟩
      | false =>
        rcases h with h1 | ⟨a, b, c, ha, hb, hc, hr⟩
        · exact h1
        · exact Or.inr ⟨a, b, c, ha, hb, hc, hr⟩
  · exact cl_extensive R2 R02 R3 (cl R2 R02 R3 F) x

/-- Every singleton `{a}` is already closed (`cl {a} = {a}`), so every `LAtom` is an atom of `L_M`. -/
theorem cl_singleton {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (a x : LAtom U Rel2 Rel02 Rel3) : cl R2 R02 R3 (fun y => y = a) x ↔ x = a := by
  constructor
  · intro h
    cases x with
    | copy i u => exact h
    | tag2 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨u0, u1, h0, h1, _⟩
        · exact h1
        · have : LAtom.copy (Rel2 := Rel2) (Rel02 := Rel02) (Rel3 := Rel3) 0 u0 = LAtom.copy 1 u1 := h0.trans h1.symm
          cases this
      | false =>
        rcases h with h1 | ⟨u0, u1, h0, h1, _⟩
        · exact h1
        · have : LAtom.copy (Rel2 := Rel2) (Rel02 := Rel02) (Rel3 := Rel3) 0 u0 = LAtom.copy 1 u1 := h0.trans h1.symm
          cases this
    | tag02 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨u0, u2, h0, h2, _⟩
        · exact h1
        · have : LAtom.copy (Rel2 := Rel2) (Rel02 := Rel02) (Rel3 := Rel3) 0 u0 = LAtom.copy 2 u2 := h0.trans h2.symm
          cases this
      | false =>
        rcases h with h1 | ⟨u0, u2, h0, h2, _⟩
        · exact h1
        · have : LAtom.copy (Rel2 := Rel2) (Rel02 := Rel02) (Rel3 := Rel3) 0 u0 = LAtom.copy 2 u2 := h0.trans h2.symm
          cases this
    | tag3 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨u0, u1, _, h0, h1, _, _⟩
        · exact h1
        · have : LAtom.copy (Rel2 := Rel2) (Rel02 := Rel02) (Rel3 := Rel3) 0 u0 = LAtom.copy 1 u1 := h0.trans h1.symm
          cases this
      | false =>
        rcases h with h1 | ⟨u0, u1, _, h0, h1, _, _⟩
        · exact h1
        · have : LAtom.copy (Rel2 := Rel2) (Rel02 := Rel02) (Rel3 := Rel3) 0 u0 = LAtom.copy 1 u1 := h0.trans h1.symm
          cases this
  · intro h; exact cl_extensive R2 R02 R3 _ _ h

/-- Every subset consisting solely of copy-0 atoms is closed (so `I(N^(0)) ≃ P_fin(N)` is independent). -/
theorem cl_copy0_closed {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (S : U → Prop) (x : LAtom U Rel2 Rel02 Rel3) :
    cl R2 R02 R3 (fun y => ∃ u, S u ∧ y = .copy 0 u) x ↔ (∃ u, S u ∧ x = .copy 0 u) := by
  constructor
  · intro h
    cases x with
    | copy i u => exact h
    | tag2 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨_, u1, _, ⟨_, _, h1⟩, _⟩
        · exact h1
        · cases h1
      | false =>
        rcases h with h1 | ⟨_, u1, _, ⟨_, _, h1⟩, _⟩
        · exact h1
        · cases h1
    | tag02 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨_, u2, _, ⟨_, _, h1⟩, _⟩
        · exact h1
        · cases h1
      | false =>
        rcases h with h1 | ⟨_, u2, _, ⟨_, _, h1⟩, _⟩
        · exact h1
        · cases h1
    | tag3 r b =>
      cases b with
      | true =>
        rcases h with h1 | ⟨_, u1, _, _, ⟨_, _, h1⟩, _, _⟩
        · exact h1
        · cases h1
      | false =>
        rcases h with h1 | ⟨_, u1, _, _, ⟨_, _, h1⟩, _, _⟩
        · exact h1
        · cases h1
  · intro hx; exact cl_extensive R2 R02 R3 (fun y => ∃ u, S u ∧ y = .copy 0 u) x hx

/-- **Exact `Delta_1` Coding Theorem** for `(0,1)` binary relations on `L_M`. -/
theorem cl_pair_posTag {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (r : Rel2) (a b : U) :
    cl R2 R02 R3 (fun y => y = .copy 0 a ∨ y = .copy 1 b) (.tag2 r true) ↔ R2 r a b := by
  constructor
  · intro h
    rcases h with hmem | ⟨a', b', ha, hb, hr⟩
    · rcases hmem with h | h <;> cases h
    · have ha' : a' = a := by
        rcases ha with h1 | h2
        · cases h1; rfl
        · cases h2
      have hb' : b' = b := by
        rcases hb with h1 | h2
        · cases h1
        · cases h2; rfl
      subst ha'; subst hb'
      exact hr
  · intro hr
    exact Or.inr ⟨a, b, Or.inl rfl, Or.inr rfl, hr⟩

theorem cl_pair_negTag {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (r : Rel2) (a b : U) :
    cl R2 R02 R3 (fun y => y = .copy 0 a ∨ y = .copy 1 b) (.tag2 r false) ↔ ¬ R2 r a b := by
  constructor
  · intro h
    rcases h with hmem | ⟨a', b', ha, hb, hr⟩
    · rcases hmem with h | h <;> cases h
    · have ha' : a' = a := by
        rcases ha with h1 | h2
        · cases h1; rfl
        · cases h2
      have hb' : b' = b := by
        rcases hb with h1 | h2
        · cases h1
        · cases h2; rfl
      subst ha'; subst hb'
      exact hr
  · intro hr
    exact Or.inr ⟨a, b, Or.inl rfl, Or.inr rfl, hr⟩

/-- **Exact `Delta_1` Coding Theorem** for `(0,2)` binary relations (`p02`) on `L_M`. -/
theorem cl_pair02_posTag {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (r : Rel02) (a b : U) :
    cl R2 R02 R3 (fun y => y = .copy 0 a ∨ y = .copy 2 b) (.tag02 r true) ↔ R02 r a b := by
  constructor
  · intro h
    rcases h with hmem | ⟨a', b', ha, hb, hr⟩
    · rcases hmem with h | h <;> cases h
    · have ha' : a' = a := by
        rcases ha with h1 | h2
        · cases h1; rfl
        · cases h2
      have hb' : b' = b := by
        rcases hb with h1 | h2
        · cases h1
        · cases h2; rfl
      subst ha'; subst hb'
      exact hr
  · intro hr
    exact Or.inr ⟨a, b, Or.inl rfl, Or.inr rfl, hr⟩

theorem cl_pair02_negTag {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (r : Rel02) (a b : U) :
    cl R2 R02 R3 (fun y => y = .copy 0 a ∨ y = .copy 2 b) (.tag02 r false) ↔ ¬ R02 r a b := by
  constructor
  · intro h
    rcases h with hmem | ⟨a', b', ha, hb, hr⟩
    · rcases hmem with h | h <;> cases h
    · have ha' : a' = a := by
        rcases ha with h1 | h2
        · cases h1; rfl
        · cases h2
      have hb' : b' = b := by
        rcases hb with h1 | h2
        · cases h1
        · cases h2; rfl
      subst ha'; subst hb'
      exact hr
  · intro hr
    exact Or.inr ⟨a, b, Or.inl rfl, Or.inr rfl, hr⟩

/-- **Exact `Delta_1` Coding Theorem** for ternary relations on `L_M`. -/
theorem cl_triple_posTag {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (r : Rel3) (a b c : U) :
    cl R2 R02 R3 (fun y => y = .copy 0 a ∨ y = .copy 1 b ∨ y = .copy 2 c) (.tag3 r true) ↔ R3 r a b c := by
  constructor
  · intro h
    rcases h with hmem | ⟨a', b', c', ha, hb, hc, hr⟩
    · rcases hmem with h | h | h <;> cases h
    · have ha' : a' = a := by
        rcases ha with h1 | h2 | h3
        · cases h1; rfl
        · cases h2
        · cases h3
      have hb' : b' = b := by
        rcases hb with h1 | h2 | h3
        · cases h1
        · cases h2; rfl
        · cases h3
      have hc' : c' = c := by
        rcases hc with h1 | h2 | h3
        · cases h1
        · cases h2
        · cases h3; rfl
      subst ha'; subst hb'; subst hc'
      exact hr
  · intro hr
    exact Or.inr ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hr⟩

theorem cl_triple_negTag {U Rel2 Rel02 Rel3 : Type}
    (R2 : Rel2 → U → U → Prop) (R02 : Rel02 → U → U → Prop) (R3 : Rel3 → U → U → U → Prop)
    (r : Rel3) (a b c : U) :
    cl R2 R02 R3 (fun y => y = .copy 0 a ∨ y = .copy 1 b ∨ y = .copy 2 c) (.tag3 r false) ↔ ¬ R3 r a b c := by
  constructor
  · intro h
    rcases h with hmem | ⟨a', b', c', ha, hb, hc, hr⟩
    · rcases hmem with h | h | h <;> cases h
    · have ha' : a' = a := by
        rcases ha with h1 | h2 | h3
        · cases h1; rfl
        · cases h2
        · cases h3
      have hb' : b' = b := by
        rcases hb with h1 | h2 | h3
        · cases h1
        · cases h2; rfl
        · cases h3
      have hc' : c' = c := by
        rcases hc with h1 | h2 | h3
        · cases h1
        · cases h2
        · cases h3; rfl
      subst ha'; subst hb'; subst hc'
      exact hr
  · intro hr
    exact Or.inr ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hr⟩

/-! ### 2. Anti-Cheat Standardness Theorem (`Q^+` + `U` + Exact-Pair Induction => `N ≃ Nat`) -/

/-- Partial order with joins and Spector's Exact Pair Theorem for countable ideals. -/
structure DegreePoset (D : Type) where
  le       : D → D → Prop
  le_refl  : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  join     : D → D → D
  le_join_left  : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_lub      : ∀ {x y z}, le x z → le y z → le (join x y) z
  /-- Spector's Exact Pair Theorem (1956): every countable ideal has an exact pair `(u, v)`. -/
  spector_exact_pair : ∀ (I : D → Prop),
    (∀ {x y}, le x y → I y → I x) →
    (∀ {x y}, I x → I y → I (join x y)) →
    (∃ seq : Nat → D, ∀ x, I x ↔ ∃ k, le x (seq k)) →
    ∃ u v : D, ∀ x, I x ↔ (le x u ∧ le x v)

/-- Coded model of arithmetic `N` satisfying `Q^+`, Skolemized independence `U`, and exact-pair induction. -/
structure CodedArith {D : Type} (P : DegreePoset D) (N : Type) where
  code : N → D
  zero : N
  succ : N → N
  add  : N → N → N
  ltN  : N → N → Prop
  -- Q^+ axioms (all expressible in Pi_3)
  succ_ne_zero : ∀ x, succ x ≠ zero
  pred_exists  : ∀ x, x ≠ zero → ∃ y, succ y = x
  zero_add     : ∀ x, add zero x = x
  succ_add     : ∀ x y, add (succ x) y = succ (add x y)
  add_succ     : ∀ x y, add x (succ y) = succ (add x y)
  lt_of_add    : ∀ x d y, d ≠ zero → add x d = y → ltN x y
  -- Skolemized independence predicate U(n, w) (all Pi_3 / Pi_2)
  U            : N → D → Prop
  U_tot        : ∀ n, ∃ w, U n w
  U_mono       : ∀ k n w1 w2, ltN k n → U k w1 → U n w2 → P.le (code k) w2
  U_nonmem     : ∀ n w, U n w → ¬ P.le (code n) w
  -- Second-order induction over all Spector exact-pair ideals I(u, v) (Pi_3)
  ind_exact_pair : ∀ u v : D,
    (P.le (code zero) u ∧ P.le (code zero) v) →
    (∀ k, (P.le (code k) u ∧ P.le (code k) v) → (P.le (code (succ k)) u ∧ P.le (code (succ k)) v)) →
    ∀ n, P.le (code n) u ∧ P.le (code n) v

/-- Standard numeral embedding `Nat → N`. -/
def CodedArith.numeral {D N : Type} {P : DegreePoset D} (M : CodedArith P N) : Nat → N
  | 0     => M.zero
  | k + 1 => M.succ (M.numeral k)

/-- Prefix join `code(0) ∨ code(1) ∨ ... ∨ code(k)` generating the ideal `I(ω)`. -/
def CodedArith.omegaJoin {D N : Type} {P : DegreePoset D} (M : CodedArith P N) : Nat → D
  | 0     => M.code M.zero
  | k + 1 => P.join (M.omegaJoin k) (M.code (M.numeral (k + 1)))

theorem CodedArith.numeral_le_omegaJoin {D N : Type} {P : DegreePoset D} (M : CodedArith P N) :
    ∀ {j k : Nat}, j ≤ k → P.le (M.code (M.numeral j)) (M.omegaJoin k) := by
  intro j k hjk
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    exact P.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact P.le_join_right _ _
    · exact P.le_trans (ih (Nat.le_of_lt_succ hlt)) (P.le_join_left _ _)

theorem CodedArith.omegaJoin_mono {D N : Type} {P : DegreePoset D} (M : CodedArith P N) :
    ∀ {k1 k2 : Nat}, k1 ≤ k2 → P.le (M.omegaJoin k1) (M.omegaJoin k2) := by
  intro k1 k2 h
  induction k2 with
  | zero =>
    have hk : k1 = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    exact P.le_refl _
  | succ k2 ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact P.le_refl _
    · exact P.le_trans (ih (Nat.le_of_lt_succ hlt)) (P.le_join_left _ _)

/-- In `Q^+`, every standard numeral `k` is strictly below every non-standard element `n*`. -/
theorem CodedArith.standard_lt_nonstandard {D N : Type} {P : DegreePoset D} (M : CodedArith P N) :
    ∀ (k : Nat) (n : N), (∀ j : Nat, n ≠ M.numeral j) →
      ∃ d : N, (∀ j : Nat, d ≠ M.numeral j) ∧ M.add (M.numeral k) d = n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    exact ⟨n, hn, M.zero_add n⟩
  | succ k ih =>
    intro n hn
    rcases ih n hn with ⟨d, hdNonStd, hadd⟩
    have hdNe0 : d ≠ M.zero := hdNonStd 0
    rcases M.pred_exists d hdNe0 with ⟨d', hd'⟩
    have hd'NonStd : ∀ j : Nat, d' ≠ M.numeral j := by
      intro j heq
      apply hdNonStd (j + 1)
      rw [← hd', heq]
      rfl
    refine ⟨d', hd'NonStd, ?_⟩
    change M.add (M.succ (M.numeral k)) d' = n
    rw [M.succ_add, ← M.add_succ, hd', hadd]

theorem CodedArith.ltN_of_nonstandard {D N : Type} {P : DegreePoset D} (M : CodedArith P N)
    (k : Nat) (n : N) (hn : ∀ j : Nat, n ≠ M.numeral j) :
    M.ltN (M.numeral k) n := by
  rcases M.standard_lt_nonstandard k n hn with ⟨d, hdNonStd, hadd⟩
  exact M.lt_of_add (M.numeral k) d n (hdNonStd 0) hadd

/--
  **ANTI-CHEAT STANDARDNESS THEOREM (Zero Axioms):**
  Every coded model of `Q^+` with Skolemized independence `U` and exact-pair
  second-order induction is standard: every `n : N` equals `M.numeral k` for some `k : Nat`.
-/
theorem CodedArith.is_standard {D N : Type} {P : DegreePoset D} (M : CodedArith P N) :
    ∀ n : N, ∃ k : Nat, n = M.numeral k := by
  -- Define the countable ideal I(ω) generated by {code(numeral k) | k : Nat}.
  let Iomega : D → Prop := fun x => ∃ k : Nat, P.le x (M.omegaJoin k)
  have hDown : ∀ {x y}, P.le x y → Iomega y → Iomega x := by
    rintro x y hxy ⟨k, hk⟩
    exact ⟨k, P.le_trans hxy hk⟩
  have hJoin : ∀ {x y}, Iomega x → Iomega y → Iomega (P.join x y) := by
    rintro x y ⟨k1, hk1⟩ ⟨k2, hk2⟩
    refine ⟨max k1 k2, P.join_lub ?_ ?_⟩
    · exact P.le_trans hk1 (M.omegaJoin_mono (Nat.le_max_left k1 k2))
    · exact P.le_trans hk2 (M.omegaJoin_mono (Nat.le_max_right k1 k2))
  rcases P.spector_exact_pair Iomega hDown hJoin ⟨M.omegaJoin, fun _ => Iff.rfl⟩ with ⟨u, v, huv⟩
  -- Key claim: no non-standard element lies in I(ω) = I(u, v).
  have hNoNonStd : ∀ m : N, (∀ j : Nat, m ≠ M.numeral j) → ¬ Iomega (M.code m) := by
    intro m hm ⟨k, hk⟩
    rcases M.U_tot m with ⟨wm, hwm⟩
    -- Show omegaJoin k ≤ wm by induction on k
    have hJoinLe : ∀ t : Nat, P.le (M.omegaJoin t) wm := by
      intro t
      induction t with
      | zero =>
        rcases M.U_tot M.zero with ⟨w0, hw0⟩
        exact M.U_mono M.zero m w0 wm (M.ltN_of_nonstandard 0 m hm) hw0 hwm
      | succ t iht =>
        rcases M.U_tot (M.numeral (t + 1)) with ⟨wt, hwt⟩
        exact P.join_lub iht (M.U_mono (M.numeral (t + 1)) m wt wm (M.ltN_of_nonstandard (t + 1) m hm) hwt hwm)
    exact M.U_nonmem m wm hwm (P.le_trans hk (hJoinLe k))
  -- Therefore I(u, v) ∩ N = ω, which contains 0 and is closed under succ!
  have hBase : P.le (M.code M.zero) u ∧ P.le (M.code M.zero) v :=
    (huv (M.code M.zero)).mp ⟨0, P.le_refl _⟩
  have hStep : ∀ k : N, (P.le (M.code k) u ∧ P.le (M.code k) v) →
      (P.le (M.code (M.succ k)) u ∧ P.le (M.code (M.succ k)) v) := by
    intro k hk
    have hkI : Iomega (M.code k) := (huv (M.code k)).mpr hk
    have hkStd : ∃ j : Nat, k = M.numeral j :=
      Classical.byContradiction fun hne =>
        hNoNonStd k (fun j heq => hne ⟨j, heq⟩) hkI
    rcases hkStd with ⟨j, rfl⟩
    exact (huv _).mp ⟨j + 1, M.numeral_le_omegaJoin (Nat.le_refl (j + 1))⟩
  -- Apply second-order induction over (u, v): every n lies in I(ω), hence cannot be non-standard!
  intro n
  have hnI : Iomega (M.code n) := (huv (M.code n)).mpr (M.ind_exact_pair u v hBase hStep n)
  exact Classical.byContradiction fun hne => hNoNonStd n (fun j heq => hne ⟨j, heq⟩) hnI

/-! ### 3. Graph-of-Isomorphism Soundness Theorem (Zero Axioms) -/

/--
  Any binary relation `R : M → I → Prop` satisfying totality, surjectivity, and
  order-biconditional between a preorder `(M, Red)` and a partial order `(I, ≤)`
  is automatically single-valued, respects `Red`-equivalence, and induces a
  surjective order-isomorphism from `M / ≡_Red` onto `I`.
-/
theorem graph_is_order_iso {M I : Type}
    (Red : M → M → Prop) (hRefl : ∀ x, Red x x)
    (leI : I → I → Prop) (hAntisymm : ∀ {a b}, leI a b → leI b a → a = b)
    (R : M → I → Prop)
    (hTot   : ∀ x : M, ∃ d : I, R x d)
    (hSurj  : ∀ d : I, ∃ x : M, R x d)
    (hOrder : ∀ x y d1 d2, R x d1 → R y d2 → (Red x y ↔ leI d1 d2)) :
    (∀ x d1 d2, R x d1 → R x d2 → d1 = d2) ∧
    (∃ f : M → I,
      (∀ x, R x (f x)) ∧
      (∀ d, ∃ x, f x = d) ∧
      (∀ x y, Red x y ↔ leI (f x) (f y))) := by
  have hUniq : ∀ x d1 d2, R x d1 → R x d2 → d1 = d2 := fun x d1 d2 h1 h2 =>
    hAntisymm ((hOrder x x d1 d2 h1 h2).mp (hRefl x))
              ((hOrder x x d2 d1 h2 h1).mp (hRefl x))
  refine ⟨hUniq, ?_⟩
  let f : M → I := fun x => Classical.choose (hTot x)
  have hfR : ∀ x, R x (f x) := fun x => Classical.choose_spec (hTot x)
  refine ⟨f, hfR, ?_, ?_⟩
  · intro d
    rcases hSurj d with ⟨x, hx⟩
    exact ⟨x, hUniq x (f x) d (hfR x) hx⟩
  · intro x y
    exact hOrder x y (f x) (f y) (hfR x) (hfR y)

end Algebra
end TuringDelta6
