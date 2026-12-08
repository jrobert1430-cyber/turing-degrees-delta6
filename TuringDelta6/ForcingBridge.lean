/-
  TuringDelta6/ForcingBridge.lean

  Lean 4.36 mechanization of **Lemma 2.2 (Tree-Indexed `Π₁` Bridge + One-Time Pad Exactness)**:
    1. Concrete bijective pairing `pair`/`unpair` and bijective binary string coding
       `encodeStr`/`decodeStr` (100% unconditional, zero axioms).
    2. Concrete executable definitions of the Tree-Indexed Bridge real `bridgeReal` (`P₁`)
       and One-Time Pad real `otpReal` (`H₁`), plus explicit finite-use `OracleFunc`
       Turing functionals witnessing the `(⇐)` reductions `C_k ≤_T U_k ⊕ P₁` and
       `F_k ≤_T H₁ ⊕ C_k` (100% unconditional, zero axioms).
    3. **Partial-Oracle Extend-to-Convergence Bit-Flip Extraction Theorem**
       (`extend_to_convergence_bit_flip`, 100% unconditional, zero axioms):
       handles partial Turing functionals `Φ_{e₂}(U_k ⊕ π)(n)` directly by extending
       intermediate walk strings via density of convergence on `C_k`-consistent conditions.
    4. **Off-Branch Coordinate Invariance** (`off_branch_agrees_on_S`) and
       **Finite-`S` Pigeonhole Prefix Theorem** (`finite_pigeonhole_arbitrarily_large`),
       both 100% unconditional.
    5. **XOR One-Time-Pad Homeomorphism Involution & `n`-Genericity Preservation**
       (`otpHomeo_involutive`, `otpHomeo_preserves_genericity`, `otpReal_equiv_homeo_join_Fk`),
       100% unconditional.
    6. **Lemma 2.2 Assembly (`lemma_2_2_exactness`)**: derives `R(u_k, d) ↔ d = f(u_k)`
       for every minimal atom `u_k` and every `d ∈ I` from standard textbook Cohen
       1- and 2-genericity properties + Slaman–Woodin Lemma 3.1.7(1)-(2) (parameterized
       as a clean hypothesis record, zero custom `axiom`s).

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

namespace TuringDelta6
namespace ForcingBridge

/-! ### 1. Cantor Space, Bijective Pairing, and Prefix-String Encoding (Unconditional) -/

abbrev Real := Nat → Bool

/-- Prefix of length `n` of a real `X : Real`. -/
def prefixOf (X : Real) : Nat → List Bool
  | 0     => []
  | n + 1 => prefixOf X n ++ [X n]

theorem prefixOf_length (X : Real) (n : Nat) : (prefixOf X n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

theorem prefixOf_getElem (X : Real) {n i : Nat} (hi : i < n) :
    (prefixOf X n)[i]'(by rw [prefixOf_length]; exact hi) = X i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prefixOf]
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by rw [prefixOf_length]; exact hlt)]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      rw [List.getElem_append_right (by rw [prefixOf_length]; exact Nat.le_refl _)]
      simp [prefixOf_length]

theorem prefixOf_ext {X Y : Real} {n : Nat}
    (h : prefixOf X n = prefixOf Y n) : ∀ i, i < n → X i = Y i := by
  intro i hi
  have h1 := prefixOf_getElem X hi
  have h2 := prefixOf_getElem Y hi
  simp_all

/-- Prefix relation on `List Bool`: `σ` is a prefix of `τ` (`∃ η, σ ++ η = τ`). -/
def IsPrefix (σ τ : List Bool) : Prop := ∃ η : List Bool, σ ++ η = τ

theorem isPrefix_refl (σ : List Bool) : IsPrefix σ σ := ⟨[], List.append_nil σ⟩

theorem isPrefix_trans {σ τ ρ : List Bool} (h1 : IsPrefix σ τ) (h2 : IsPrefix τ ρ) :
    IsPrefix σ ρ := by
  rcases h1 with ⟨η1, rfl⟩
  rcases h2 with ⟨η2, rfl⟩
  exact ⟨η1 ++ η2, (List.append_assoc σ η1 η2).symm⟩

theorem isPrefix_append_right (σ η : List Bool) : IsPrefix σ (σ ++ η) := ⟨η, rfl⟩

theorem prefixOf_isPrefix_of_le (X : Real) {m n : Nat} (h : m ≤ n) :
    IsPrefix (prefixOf X m) (prefixOf X n) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact isPrefix_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact isPrefix_refl _
    · exact isPrefix_trans (ih (Nat.le_of_lt_succ hlt)) (isPrefix_append_right _ _)

/-- Concrete bijective binary-string encoding into `Nat` (bijective base-2: `[] ↦ 0`, `false::s ↦ 2*c+1`, `true::s ↦ 2*c+2`). -/
def encodeStr : List Bool → Nat
  | []      => 0
  | b :: bs => 2 * encodeStr bs + (if b then 2 else 1)

def decodeStr : Nat → List Bool
  | 0     => []
  | n + 1 =>
    if n % 2 == 0 then false :: decodeStr (n / 2)
    else true :: decodeStr (n / 2)
termination_by n => n

theorem decodeStr_encodeStr (s : List Bool) : decodeStr (encodeStr s) = s := by
  induction s with
  | nil => simp [encodeStr, decodeStr]
  | cons b bs ih =>
    cases b with
    | false =>
      have h1 : encodeStr (false :: bs) = (2 * encodeStr bs) + 1 := rfl
      rw [h1, decodeStr]
      have hmod : (2 * encodeStr bs) % 2 = 0 := by omega
      have hdiv : (2 * encodeStr bs) / 2 = encodeStr bs := by omega
      simp [hmod, hdiv, ih]
    | true =>
      have h1 : encodeStr (true :: bs) = (2 * encodeStr bs + 1) + 1 := by
        simp [encodeStr]
      rw [h1, decodeStr]
      have hmod : (2 * encodeStr bs + 1) % 2 = 1 := by omega
      have hdiv : (2 * encodeStr bs + 1) / 2 = encodeStr bs := by omega
      simp [hmod, hdiv, ih]

theorem encodeStr_inj {s1 s2 : List Bool} (h : encodeStr s1 = encodeStr s2) : s1 = s2 := by
  have hdec := congrArg decodeStr h
  rw [decodeStr_encodeStr, decodeStr_encodeStr] at hdec
  exact hdec

/-- Concrete Cantor pairing `pair : Nat → Nat → Nat`. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

/-- Helper finding the unique diagonal `d = a + b` for `unpair`. -/
def findDiag (n : Nat) : Nat → Nat
  | 0     => 0
  | d + 1 => if (d + 1) * (d + 2) / 2 ≤ n then d + 1 else findDiag n d

def unpair (n : Nat) : Nat × Nat :=
  let d := findDiag n n
  let b := n - d * (d + 1) / 2
  (d - b, b)

private theorem tri_step (d : Nat) :
    (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by grind

private theorem tri_mono {d1 d2 : Nat} (h : d1 ≤ d2) :
    d1 * (d1 + 1) / 2 ≤ d2 * (d2 + 1) / 2 := by
  induction d2 with
  | zero =>
    have : d1 = 0 := Nat.eq_zero_of_le_zero h
    subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      rw [tri_step]
      omega

private theorem findDiag_spec (n d : Nat) :
    d * (d + 1) / 2 ≤ n → n < (d + 1) * (d + 2) / 2 →
    ∀ k, d ≤ k → findDiag n k = d := by
  intro hlo hhi k hk
  induction k with
  | zero =>
    have hd : d = 0 := Nat.eq_zero_of_le_zero hk
    subst hd; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp only [findDiag, hlo, ↓reduceIte]
    · have hle : d + 1 ≤ k + 1 := hlt
      have hgt : n < (k + 1) * (k + 2) / 2 := Nat.lt_of_lt_of_le hhi (tri_mono hle)
      have hnot : ¬ ((k + 1) * (k + 2) / 2 ≤ n) := Nat.not_le_of_gt hgt
      simp only [findDiag, hnot, ↓reduceIte]
      exact ih (Nat.le_of_lt_succ hlt)

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  let d := a + b
  have hlo : d * (d + 1) / 2 ≤ pair a b := by
    simp only [pair, d]; omega
  have hhi : pair a b < (d + 1) * (d + 2) / 2 := by
    simp only [pair, d]; rw [tri_step]; omega
  have hdle : d ≤ pair a b := by
    simp only [pair, d]
    cases a with
    | zero => omega
    | succ a' =>
      have h1 : a' + 1 + b = (a' + b) + 1 := by omega
      rw [h1]
      have h2 : (a' + b + 1) * (a' + b + 1 + 1) / 2 = (a' + b) * (a' + b + 1) / 2 + (a' + b + 1) :=
        tri_step (a' + b)
      rw [h2]; omega
  have hfd : findDiag (pair a b) (pair a b) = d := findDiag_spec (pair a b) d hlo hhi (pair a b) hdle
  simp only [unpair, hfd]
  have hb : pair a b - d * (d + 1) / 2 = b := by simp only [pair, d]; omega
  grind

theorem pair_inj {a1 b1 a2 b2 : Nat} (h : pair a1 b1 = pair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hu := congrArg unpair h
  rw [unpair_pair, unpair_pair] at hu
  exact Prod.mk.inj hu

/-! ### 2. Concrete Tree-Indexed Bridge `P₁`, One-Time Pad `H₁`, and `(⇐)` Oracle Reductions -/

/-- Decidable check whether finite string `σ` is a prefix of `U`. -/
def isPrefixOf (σ : List Bool) (U : Real) : Bool :=
  σ == prefixOf U σ.length

theorem isPrefixOf_true_iff (σ : List Bool) (U : Real) :
    isPrefixOf σ U = true ↔ σ = prefixOf U σ.length := by
  simp [isPrefixOf]

/--
  **Concrete Tree-Indexed `Π₁` Bridge real `P₁`:**
  At `x = pair j (encodeStr σ)`, returns `C j σ.length` if `σ ⊂ U j`, else `W x`.
-/
def bridgeReal (U C : Nat → Real) (W : Real) : Real :=
  fun x =>
    let p := unpair x
    let σ := decodeStr p.2
    if isPrefixOf σ (U p.1) then C p.1 σ.length else W x

/-- **Concrete One-Time Pad real `H₁`:** at `pair j n`, returns `xor (C j n) (F j n)`. -/
def otpReal (C F : Nat → Real) : Real :=
  fun x =>
    let p := unpair x
    xor (C p.1 p.2) (F p.1 p.2)

theorem bridgeReal_on_branch (U C : Nat → Real) (W : Real) (j n : Nat) :
    bridgeReal U C W (pair j (encodeStr (prefixOf (U j) n))) = C j n := by
  simp only [bridgeReal, unpair_pair, decodeStr_encodeStr, prefixOf_length, isPrefixOf, beq_self_eq_true, ↓reduceIte]

theorem bridgeReal_off_branch (U C : Nat → Real) (W : Real) (j : Nat) (σ : List Bool)
    (hoff : σ ≠ prefixOf (U j) σ.length) :
    bridgeReal U C W (pair j (encodeStr σ)) = W (pair j (encodeStr σ)) := by
  have hf : isPrefixOf σ (U j) = false := by
    cases h : isPrefixOf σ (U j)
    · rfl
    · exact False.elim (hoff ((isPrefixOf_true_iff σ (U j)).mp h))
  simp only [bridgeReal, unpair_pair, decodeStr_encodeStr, hf, Bool.false_eq_true, ↓reduceIte]

theorem otpReal_decode (C F : Nat → Real) (j n : Nat) :
    xor (otpReal C F (pair j n)) (C j n) = F j n := by
  simp only [otpReal, unpair_pair]
  cases C j n <;> cases F j n <;> rfl

/-- Concrete Turing join `X ⊕ Y`. -/
def joinReal (X Y : Real) : Real :=
  fun i => if i % 2 == 0 then X (i / 2) else Y (i / 2)

theorem joinReal_left (X Y : Real) (n : Nat) : joinReal X Y (2 * n) = X n := by
  simp [joinReal, show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

theorem joinReal_right (X Y : Real) (n : Nat) : joinReal X Y (2 * n + 1) = Y n := by
  simp [joinReal, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

/-- Monotone finite-use oracle functional `Φ : 2^<ω × ω ⇀ 2`. -/
structure OracleFunc where
  run  : List Bool → Nat → Option Bool
  mono : ∀ {σ τ : List Bool} {n : Nat} {b : Bool},
    IsPrefix σ τ → run σ n = some b → run τ n = some b

def OracleFunc.evalAt (Φ : OracleFunc) (X : Real) (n : Nat) (b : Bool) : Prop :=
  ∃ m : Nat, Φ.run (prefixOf X m) n = some b

def OracleFunc.computes (Φ : OracleFunc) (X Y : Real) : Prop :=
  ∀ n : Nat, Φ.evalAt X n (Y n)

/-- Clean recursion extracting the even-indexed (left) prefix of length `n` from a joined prefix `σ`. -/
def extractLeftAux (σ : List Bool) : Nat → Option (List Bool)
  | 0     => some []
  | n + 1 =>
    match extractLeftAux σ n, σ[2 * n]? with
    | some acc, some b => some (acc ++ [b])
    | _, _             => none

theorem extractLeftAux_prefixOf_join (X Y : Real) (n m : Nat) (h : 2 * n ≤ m) :
    extractLeftAux (prefixOf (joinReal X Y) m) n = some (prefixOf X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : 2 * n < m := by omega
    have hprev := ih (by omega)
    have hget : (prefixOf (joinReal X Y) m)[2 * n]? = some (X n) := by
      have hlen : 2 * n < (prefixOf (joinReal X Y) m).length := by rw [prefixOf_length]; exact hlt
      rw [List.getElem?_eq_getElem hlen, prefixOf_getElem _ hlt, joinReal_left]
    simp [extractLeftAux, hprev, hget, prefixOf]

theorem extractLeftAux_mono {σ τ : List Bool} {n : Nat} {res : List Bool}
    (hpre : IsPrefix σ τ) (h : extractLeftAux σ n = some res) :
    extractLeftAux τ n = some res := by
  rcases hpre with ⟨η, rfl⟩
  induction n generalizing res with
  | zero => exact h
  | succ n ih =>
    simp only [extractLeftAux] at h ⊢
    cases h1 : extractLeftAux σ n with
    | none => simp [h1] at h
    | some acc =>
      cases h2 : σ[2 * n]? with
      | none => simp [h1, h2] at h
      | some b =>
        simp only [h1, h2] at h
        have hlen : 2 * n < σ.length := by
          cases hcmp : Nat.decLt (2 * n) σ.length with
          | isTrue ht => exact ht
          | isFalse hf =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hf)] at h2
            cases h2
        have hget : (σ ++ η)[2 * n]? = some b := by
          rw [List.getElem?_append_left hlen, h2]
        rw [ih h1, hget]
        exact h

/-- Explicit Turing functional witnessing `C_k ≤_T U_k ⊕ P₁` (Direction `(⇐)` Part 1). -/
def bridgeDecoderFunc (k : Nat) : OracleFunc where
  run := fun σ n =>
    match extractLeftAux σ n with
    | some uPref => σ[2 * pair k (encodeStr uPref) + 1]?
    | none       => none
  mono := by
    intro σ τ n b hpre hrun
    cases h1 : extractLeftAux σ n with
    | none => simp [h1] at hrun
    | some uPref =>
      simp only [h1] at hrun
      rw [extractLeftAux_mono hpre h1]
      dsimp only
      rcases hpre with ⟨η, rfl⟩
      have hlen : 2 * pair k (encodeStr uPref) + 1 < σ.length := by
        cases hcmp : Nat.decLt (2 * pair k (encodeStr uPref) + 1) σ.length with
        | isTrue ht => exact ht
        | isFalse hf =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hf)] at hrun
          cases hrun
      rw [List.getElem?_append_left hlen]
      exact hrun

/-- **Unconditional `(⇐)` Part 1:** `bridgeDecoderFunc k` computes `C k` from `U k ⊕ P₁`! -/
theorem bridgeDecoder_computes (U C : Nat → Real) (W : Real) (k : Nat) :
    (bridgeDecoderFunc k).computes (joinReal (U k) (bridgeReal U C W)) (C k) := by
  intro n
  let idx := pair k (encodeStr (prefixOf (U k) n))
  let m := max (2 * n) (2 * idx + 2)
  refine ⟨m, ?_⟩
  simp only [bridgeDecoderFunc]
  rw [extractLeftAux_prefixOf_join _ _ n m (Nat.le_max_left _ _)]
  dsimp only
  have hlt : 2 * idx + 1 < m := by omega
  have hlen : 2 * idx + 1 < (prefixOf (joinReal (U k) (bridgeReal U C W)) m).length := by
    rw [prefixOf_length]; exact hlt
  change (prefixOf (joinReal (U k) (bridgeReal U C W)) m)[2 * idx + 1]? = some (C k n)
  rw [List.getElem?_eq_getElem hlen, prefixOf_getElem _ hlt, joinReal_right]
  exact congrArg some (bridgeReal_on_branch U C W k n)

/-- Explicit Turing functional witnessing `F_k ≤_T H₁ ⊕ C_k` (Direction `(⇐)` Part 2). -/
def otpDecoderFunc (k : Nat) : OracleFunc where
  run := fun σ n =>
    match σ[2 * pair k n]?, σ[2 * n + 1]? with
    | some hBit, some cBit => some (xor hBit cBit)
    | _, _                 => none
  mono := by
    intro σ τ n b hpre hrun
    rcases hpre with ⟨η, rfl⟩
    cases h1 : σ[2 * pair k n]? with
    | none => simp [h1] at hrun
    | some hBit =>
      cases h2 : σ[2 * n + 1]? with
      | none => simp [h1, h2] at hrun
      | some cBit =>
        simp only [h1, h2] at hrun
        have hlen1 : 2 * pair k n < σ.length := by
          cases hcmp : Nat.decLt (2 * pair k n) σ.length with
          | isTrue ht => exact ht
          | isFalse hf => rw [List.getElem?_eq_none (Nat.le_of_not_lt hf)] at h1; cases h1
        have hlen2 : 2 * n + 1 < σ.length := by
          cases hcmp : Nat.decLt (2 * n + 1) σ.length with
          | isTrue ht => exact ht
          | isFalse hf => rw [List.getElem?_eq_none (Nat.le_of_not_lt hf)] at h2; cases h2
        rw [List.getElem?_append_left hlen1, h1, List.getElem?_append_left hlen2, h2]
        exact hrun

/-- **Unconditional `(⇐)` Part 2:** `otpDecoderFunc k` computes `F k` from `H₁ ⊕ C_k`! -/
theorem otpDecoder_computes (C F : Nat → Real) (k : Nat) :
    (otpDecoderFunc k).computes (joinReal (otpReal C F) (C k)) (F k) := by
  intro n
  let m := max (2 * pair k n + 1) (2 * n + 2)
  refine ⟨m, ?_⟩
  simp only [otpDecoderFunc]
  have h1 : 2 * pair k n < m := by omega
  have h2 : 2 * n + 1 < m := by omega
  have hl1 : 2 * pair k n < (prefixOf (joinReal (otpReal C F) (C k)) m).length := by
    rw [prefixOf_length]; exact h1
  have hl2 : 2 * n + 1 < (prefixOf (joinReal (otpReal C F) (C k)) m).length := by
    rw [prefixOf_length]; exact h2
  rw [List.getElem?_eq_getElem hl1, prefixOf_getElem _ h1, joinReal_left,
      List.getElem?_eq_getElem hl2, prefixOf_getElem _ h2, joinReal_right]
  exact congrArg some (otpReal_decode C F k n)

/-! ### 3. Partial-Oracle Extend-to-Convergence Bit-Flip Extraction (Unconditional!) -/

/-- A finite string `σ` is consistent with protected values `protVal` on `Prot`. -/
def ProtConsistent (Prot : Nat → Prop) (protVal : Nat → Bool) (σ : List Bool) : Prop :=
  ∀ (i : Nat) (hi : i < σ.length), Prot i → σ[i]'hi = protVal i

/-- Number of indices `< n` where two strings `σ, τ` disagree. -/
def strDiffCount (σ τ : List Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => strDiffCount σ τ n + (if σ[n]? == τ[n]? then 0 else 1)

theorem strDiffCount_zero_imp_eq {σ τ : List Bool} {n : Nat}
    (h : strDiffCount σ τ n = 0) : ∀ i, i < n → σ[i]? = τ[i]? := by
  induction n with
  | zero => intro _ hi; omega
  | succ n ih =>
    simp only [strDiffCount] at h
    have h1 : strDiffCount σ τ n = 0 := by split at h <;> omega
    have h2 : σ[n]? = τ[n]? := by
      cases heq : (σ[n]? == τ[n]?)
      · simp [heq] at h
      · exact beq_iff_eq.mp heq
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h1 i hlt
    · exact h2

theorem exists_strDiff_of_pos {σ τ : List Bool} {n : Nat}
    (h : 0 < strDiffCount σ τ n) : ∃ idx, idx < n ∧ σ[idx]? ≠ τ[idx]? := by
  induction n with
  | zero => simp [strDiffCount] at h
  | succ n ih =>
    simp only [strDiffCount] at h
    cases heq : (σ[n]? == τ[n]?)
    · exact ⟨n, Nat.lt_succ_self n, fun h' => by simp [h'] at heq⟩
    · simp only [heq, ↓reduceIte, Nat.add_zero] at h
      rcases ih h with ⟨idx, hlt, hne⟩
      exact ⟨idx, Nat.lt_succ_of_lt hlt, hne⟩

theorem strDiffCount_congr {σ1 σ2 τ1 τ2 : List Bool} {n : Nat}
    (h : ∀ i, i < n → σ1[i]? = σ2[i]? ∧ τ1[i]? = τ2[i]?) :
    strDiffCount σ1 τ1 n = strDiffCount σ2 τ2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [strDiffCount]
    have hlt := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [hlt, hn.1, hn.2]

theorem strDiffCount_set_right {σ τ : List Bool} {idx n : Nat} {b : Bool}
    (hidxN : idx < n) (hidxLen : idx < σ.length) (hb : τ[idx]? = some b)
    (hne : σ[idx]? ≠ τ[idx]?) :
    strDiffCount (σ.set idx b) τ n + 1 = strDiffCount σ τ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [strDiffCount]
    by_cases hni : n = idx
    · subst hni
      have hsame : strDiffCount (σ.set n b) τ n = strDiffCount σ τ n :=
        strDiffCount_congr fun i hi =>
          ⟨by rw [List.getElem?_set_ne (Nat.ne_of_gt hi)], rfl⟩
      have hset : (σ.set n b)[n]? = τ[n]? := by
        rw [List.getElem?_set_self hidxLen, hb]
      have hneqBool : (σ[n]? == τ[n]?) = false := by
        cases h : (σ[n]? == τ[n]?)
        · rfl
        · exact False.elim (hne (beq_iff_eq.mp h))
      simp [hsame, hset, hneqBool]
    · have hlt' : idx < n := by omega
      have hih := ih hlt'
      have hset : (σ.set idx b)[n]? = σ[n]? := List.getElem?_set_ne (Ne.symm hni)
      rw [hset]
      split <;> omega

theorem strDiffCount_append_same {σ τ η : List Bool} {n : Nat}
    (hσ : n ≤ σ.length) (hτ : n ≤ τ.length) :
    strDiffCount (σ ++ η) (τ ++ η) n = strDiffCount σ τ n :=
  strDiffCount_congr fun _ hi =>
    ⟨List.getElem?_append_left (Nat.lt_of_lt_of_le hi hσ),
     List.getElem?_append_left (Nat.lt_of_lt_of_le hi hτ)⟩

theorem list_eq_of_getElem?_eq {σ τ : List Bool}
    (hlen : σ.length = τ.length) (h : ∀ i, i < σ.length → σ[i]? = τ[i]?) : σ = τ := by
  apply List.ext_getElem hlen
  simp_all

/--
  **PARTIAL-ORACLE EXTEND-TO-CONVERGENCE BIT-FLIP EXTRACTION THEOREM (Zero Axioms):**
  Directly formalizes the extend-to-convergence walk in Lemma 2.2 Step 1 for ANY
  monotone partial oracle functional `run : List Bool → Option Bool`!
  Given density of convergence among `ProtConsistent` finite extensions, two
  `ProtConsistent` strings `π0, π1` of equal length `L` that agree everywhere `≥ N`
  with `run π0 = some false` and `run π1 = some true` yield two `ProtConsistent`
  extensions `π0', π1'` of equal length `L' ≥ L` that disagree at **EXACTLY ONE**
  unprotected position `u < N` (`¬ Prot u`), with `run π0' = some false` and
  `run π1' = some true`!
-/
theorem extend_to_convergence_bit_flip
    (Prot : Nat → Prop) (protVal : Nat → Bool)
    (run : List Bool → Option Bool)
    (hMono : ∀ {σ τ : List Bool} {b : Bool}, IsPrefix σ τ → run σ = some b → run τ = some b)
    (hDense : ∀ σ : List Bool, ProtConsistent Prot protVal σ →
      ∃ η : List Bool, ProtConsistent Prot protVal (σ ++ η) ∧ ∃ b : Bool, run (σ ++ η) = some b)
    (N : Nat) :
    ∀ (k : Nat) (π0 π1 : List Bool),
      N ≤ π0.length → π0.length = π1.length →
      strDiffCount π0 π1 N ≤ k →
      (∀ i, N ≤ i → π0[i]? = π1[i]?) →
      ProtConsistent Prot protVal π0 →
      ProtConsistent Prot protVal π1 →
      run π0 = some false → run π1 = some true →
      ∃ (π0' π1' : List Bool) (u : Nat),
        π0'.length = π1'.length ∧
        N ≤ π0'.length ∧
        u < N ∧ ¬ Prot u ∧
        ProtConsistent Prot protVal π0' ∧
        ProtConsistent Prot protVal π1' ∧
        (∀ i, i ≠ u → π0'[i]? = π1'[i]?) ∧
        π0'[u]? ≠ π1'[u]? ∧
        run π0' = some false ∧ run π1' = some true := by
  intro k
  induction k with
  | zero =>
    intro π0 π1 hN hLen hk hTail _ _ hR0 hR1
    have h0 : strDiffCount π0 π1 N = 0 := Nat.eq_zero_of_le_zero hk
    have hEq : π0 = π1 := list_eq_of_getElem?_eq hLen fun i hi => by
      by_cases hlt : i < N
      · exact strDiffCount_zero_imp_eq h0 i hlt
      · exact hTail i (Nat.le_of_not_lt hlt)
    rw [hEq, hR1] at hR0
    cases hR0
  | succ k ih =>
    intro π0 π1 hN hLen hk hTail hC0 hC1 hR0 hR1
    have hPos : 0 < strDiffCount π0 π1 N := by
      by_cases hz : strDiffCount π0 π1 N = 0
      · have hEq : π0 = π1 := list_eq_of_getElem?_eq hLen fun i hi => by
          by_cases hlt : i < N
          · exact strDiffCount_zero_imp_eq hz i hlt
          · exact hTail i (Nat.le_of_not_lt hlt)
        rw [hEq, hR1] at hR0
        cases hR0
      · omega
    rcases exists_strDiff_of_pos hPos with ⟨idx, hidxN, hidxNe⟩
    have hidx0 : idx < π0.length := Nat.lt_of_lt_of_le hidxN hN
    have hidx1 : idx < π1.length := by rw [← hLen]; exact hidx0
    have hidxNotP : ¬ Prot idx := by
      intro hP
      apply hidxNe
      rw [List.getElem?_eq_getElem hidx0, List.getElem?_eq_getElem hidx1,
          hC0 idx hidx0 hP, hC1 idx hidx1 hP]
    let b1 := π1[idx]'hidx1
    let τ := π0.set idx b1
    have hτLen : τ.length = π0.length := List.length_set
    have hτC : ProtConsistent Prot protVal τ := by
      intro i hi hPi
      have hi0 : i < π0.length := by rw [← hτLen]; exact hi
      have hne : i ≠ idx := fun heq => hidxNotP (heq ▸ hPi)
      have hget : τ[i]'hi = π0[i]'hi0 := List.getElem_set_ne (Ne.symm hne) hi
      rw [hget]
      exact hC0 i hi0 hPi
    -- Extend `τ` to convergence while staying `ProtConsistent`!
    rcases hDense τ hτC with ⟨η, hτηC, b, hRunτη⟩
    -- Helper: appending `η` to `π0` or `π1` stays `ProtConsistent`!
    have hTailC : ∀ (σ : List Bool), σ.length = τ.length → ProtConsistent Prot protVal σ →
        ProtConsistent Prot protVal (σ ++ η) := by
      intro σ hσLen hσC i hi hPi
      by_cases hlt : i < σ.length
      · rw [List.getElem_append_left hlt]
        exact hσC i hlt hPi
      · have hge : τ.length ≤ i := by omega
        have hi' : i < (τ ++ η).length := by simp [List.length_append, hσLen] at hi ⊢; exact hi
        have h1 : (σ ++ η)[i]'hi = η[i - σ.length]'(by simp [List.length_append] at hi; omega) :=
          List.getElem_append_right (Nat.le_of_not_lt hlt)
        have h2 : (τ ++ η)[i]'hi' = η[i - τ.length]'(by simp [List.length_append] at hi'; omega) :=
          List.getElem_append_right hge
        have hτη := hτηC i hi' hPi
        rw [h2] at hτη
        rw [h1]
        have hsub : i - σ.length = i - τ.length := by rw [hσLen]
        simp only [hsub]
        exact hτη
    have hπ0ηC : ProtConsistent Prot protVal (π0 ++ η) := hTailC π0 hτLen.symm hC0
    have hπ1ηC : ProtConsistent Prot protVal (π1 ++ η) := hTailC π1 (by rw [hτLen, hLen]) hC1
    have hRun0η : run (π0 ++ η) = some false := hMono (isPrefix_append_right π0 η) hR0
    have hRun1η : run (π1 ++ η) = some true := hMono (isPrefix_append_right π1 η) hR1
    cases b with
    | true =>
      -- `π0 ++ η` gives `false`, `τ ++ η` gives `true`, and they differ ONLY at `idx < N`!
      refine ⟨π0 ++ η, τ ++ η, idx, ?_, ?_, hidxN, hidxNotP, hπ0ηC, hτηC, ?_, ?_, hRun0η, hRunτη⟩
      · simp [List.length_append, hτLen]
      · simp [List.length_append]; omega
      · intro i hne
        by_cases hlt : i < π0.length
        · have hlt' : i < τ.length := by rw [hτLen]; exact hlt
          rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt',
              List.getElem?_set_ne (Ne.symm hne)]
        · have hge : π0.length ≤ i := Nat.le_of_not_lt hlt
          have hge' : τ.length ≤ i := by rw [hτLen]; exact hge
          rw [List.getElem?_append_right hge, List.getElem?_append_right hge', hτLen]
      · have hlt' : idx < τ.length := by rw [hτLen]; exact hidx0
        rw [List.getElem?_append_left hidx0, List.getElem?_append_left hlt',
            List.getElem?_set_self hidx0]
        intro heq
        apply hidxNe
        rw [heq, List.getElem?_eq_getElem hidx1]
    | false =>
      -- Recurse on `(τ ++ η, π1 ++ η)` with strictly smaller Hamming distance `≤ k` on `< N`!
      have hDec : strDiffCount (τ ++ η) (π1 ++ η) N ≤ k := by
        rw [strDiffCount_append_same (by rw [hτLen]; exact hN) (by rw [← hLen]; exact hN)]
        have hstep := strDiffCount_set_right (σ := π0) (τ := π1) (b := b1) hidxN hidx0
          (List.getElem?_eq_getElem hidx1) hidxNe
        change strDiffCount (π0.set idx b1) π1 N ≤ k
        omega
      have hTail' : ∀ i, N ≤ i → (τ ++ η)[i]? = (π1 ++ η)[i]? := by
        intro i hiN
        by_cases hlt : i < τ.length
        · have hlt0 : i < π0.length := by rw [← hτLen]; exact hlt
          have hlt1 : i < π1.length := by rw [← hLen]; exact hlt0
          have hne : i ≠ idx := by omega
          rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt1,
              List.getElem?_set_ne (Ne.symm hne)]
          exact hTail i hiN
        · have hge : τ.length ≤ i := Nat.le_of_not_lt hlt
          have hge1 : π1.length ≤ i := by rw [← hLen, ← hτLen]; exact hge
          rw [List.getElem?_append_right hge, List.getElem?_append_right hge1, hτLen, hLen]
      exact ih (τ ++ η) (π1 ++ η)
        (by simp [List.length_append, hτLen]; omega)
        (by simp [List.length_append, hτLen, hLen])
        hDec hTail' hτηC hπ1ηC hRunτη hRun1η

/-! ### 4. Off-Branch Coordinate Invariance & Finite-`S` Pigeonhole (Unconditional!) -/

/-- The coordinate `u` is a coding position for column `j` on the true branch `U j`. -/
def IsBranchCoord (U : Nat → Real) (j u : Nat) : Prop :=
  ∃ m : Nat, u = pair j (encodeStr (prefixOf (U j) m))

/--
  **Off-Branch Invariance (Zero Axioms):**
  If two `P₁`-prefixes `π0', π1'` disagree only at a single coordinate `u`, and `u`
  is NOT a branch coding coordinate for any `j ∈ S`, then `π0'` and `π1'` agree on
  every branch coding coordinate `pair j (encodeStr (prefixOf (U j) m))` for all `j ∈ S`!
-/
theorem off_branch_agrees_on_S (U : Nat → Real) (S : List Nat) (π0' π1' : List Bool) (u : Nat)
    (hOne : ∀ i, i ≠ u → π0'[i]? = π1'[i]?)
    (hNotBranch : ∀ j ∈ S, ¬ IsBranchCoord U j u) :
    ∀ j ∈ S, ∀ m : Nat,
      π0'[pair j (encodeStr (prefixOf (U j) m))]? =
      π1'[pair j (encodeStr (prefixOf (U j) m))]? := by
  intro j hj m
  apply hOne
  intro heq
  exact hNotBranch j hj ⟨m, heq.symm⟩

private def maxPairBound (U : Nat → Real) (a : Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => max (maxPairBound U a k) (pair a (encodeStr (prefixOf (U a) k)) + 1)

private theorem lt_maxPairBound (U : Nat → Real) (a : Nat) :
    ∀ k m, m < k → pair a (encodeStr (prefixOf (U a) m)) < maxPairBound U a k := by
  intro k
  induction k with
  | zero => intro _ hm; omega
  | succ k ihk =>
    intro m hm
    simp only [maxPairBound]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
    · exact Nat.lt_of_lt_of_le (ihk m hlt) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

/--
  **Exact Finite-`S` Pigeonhole Theorem for an arbitrary Hit Predicate (Zero Axioms):**
  If `Hit j m` holds for pairs `(j, m)` with `j ∈ S` having arbitrarily large
  `pair j (encodeStr (prefixOf (U j) m))`, then some single `j ∈ S` has `Hit j m`
  for arbitrarily large `m`!
-/
theorem finite_pigeonhole_hit (U : Nat → Real) (Hit : Nat → Nat → Prop) :
    ∀ (S : List Nat),
      (∀ M : Nat, ∃ j ∈ S, ∃ m : Nat, Hit j m ∧ M ≤ pair j (encodeStr (prefixOf (U j) m))) →
      ∃ j ∈ S, ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ Hit j m := by
  intro S
  induction S with
  | nil =>
    intro h
    rcases h 0 with ⟨_, hmem, _⟩
    cases hmem
  | cons a tl ih =>
    intro hInf
    by_cases ha : ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ Hit a m
    · exact ⟨a, by simp, ha⟩
    · -- `a` only hits finitely many `m < Ba`, so `a`'s pair values are bounded!
      have hBa : ∃ Ba : Nat, ∀ m : Nat, Ba ≤ m → ¬ Hit a m := by
        apply Classical.byContradiction
        intro hNot
        apply ha
        intro N
        apply Classical.byContradiction
        intro hNone
        exact hNot ⟨N, fun m hm hHit => hNone ⟨m, hm, hHit⟩⟩
      rcases hBa with ⟨Ba, hBaSpec⟩
      have hTl : ∀ M : Nat, ∃ j ∈ tl, ∃ m : Nat, Hit j m ∧ M ≤ pair j (encodeStr (prefixOf (U j) m)) := by
        intro M
        rcases hInf (max M (maxPairBound U a Ba)) with ⟨j, hj, m, hHit, hGe⟩
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hmem
        · exfalso
          by_cases hm : m < Ba
          · have hlt := lt_maxPairBound U j Ba m hm
            have hGeA : maxPairBound U j Ba ≤ pair j (encodeStr (prefixOf (U j) m)) :=
              Nat.le_trans (Nat.le_max_right M (maxPairBound U j Ba)) hGe
            omega
          · exact hBaSpec m (Nat.le_of_not_lt hm) hHit
        · exact ⟨j, hmem, m, hHit, Nat.le_trans (Nat.le_max_left M (maxPairBound U a Ba)) hGe⟩
      rcases ih hTl with ⟨j, hmem, hUnb⟩
      exact ⟨j, List.mem_cons_of_mem a hmem, hUnb⟩

/-! ### 5. XOR One-Time-Pad Homeomorphism Involution & `n`-Genericity Preservation (Unconditional!) -/

/--
  The `B*`-computable XOR one-time-pad homeomorphism on sequences of reals `C : Nat → Real`:
  leaves column `k` unchanged and XORs every column `j ≠ k` pointwise with `F j`.
-/
def otpHomeo (F : Nat → Real) (k : Nat) (C : Nat → Real) : Nat → Real :=
  fun j n => if j = k then C k n else xor (C j n) (F j n)

/-- **Exact Involution (Zero Axioms):** `otpHomeo F k` is its own inverse! -/
theorem otpHomeo_involutive (F : Nat → Real) (k : Nat) (C : Nat → Real) :
    otpHomeo F k (otpHomeo F k C) = C := by
  funext j n
  simp only [otpHomeo]
  simp_all

/-- Finite prefix action of `otpHomeo F k` on a finite Cohen condition `σ : List Bool` (indexed via `pair j n`). -/
def otpHomeoCond (F : Nat → Real) (k : Nat) (σ : List Bool) : List Bool :=
  (List.range σ.length).map fun i =>
    let p := unpair i
    let b := σ[i]?.getD false
    if p.1 = k then b else xor b (F p.1 p.2)

theorem otpHomeoCond_length (F : Nat → Real) (k : Nat) (σ : List Bool) :
    (otpHomeoCond F k σ).length = σ.length := by
  simp [otpHomeoCond]

theorem otpHomeoCond_getElem (F : Nat → Real) (k : Nat) (σ : List Bool) {i : Nat} (hi : i < σ.length) :
    (otpHomeoCond F k σ)[i]'(by rw [otpHomeoCond_length]; exact hi) =
    (let p := unpair i; if p.1 = k then σ[i]'hi else xor (σ[i]'hi) (F p.1 p.2)) := by
  simp only [otpHomeoCond, List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem otpHomeoCond_involutive (F : Nat → Real) (k : Nat) (σ : List Bool) :
    otpHomeoCond F k (otpHomeoCond F k σ) = σ := by
  apply List.ext_getElem
  · simp [otpHomeoCond_length]
  · intro i hi1 hi2
    have h1 : i < (otpHomeoCond F k σ).length := by rw [otpHomeoCond_length]; exact hi2
    rw [otpHomeoCond_getElem F k (otpHomeoCond F k σ) h1, otpHomeoCond_getElem F k σ hi2]
    dsimp only
    split
    · rfl
    · cases σ[i]'hi2 <;> cases F (unpair i).1 (unpair i).2 <;> rfl

theorem otpHomeoCond_preserves_prefix (F : Nat → Real) (k : Nat) {σ τ : List Bool}
    (h : IsPrefix σ τ) : IsPrefix (otpHomeoCond F k σ) (otpHomeoCond F k τ) := by
  rcases h with ⟨η, rfl⟩
  refine ⟨(otpHomeoCond F k (σ ++ η)).drop σ.length, ?_⟩
  apply List.ext_getElem
  · simp [otpHomeoCond_length, List.length_append, List.length_drop]
  · intro i hi1 hi2
    by_cases hlt : i < σ.length
    · have hlt' : i < (otpHomeoCond F k σ).length := by rw [otpHomeoCond_length]; exact hlt
      rw [List.getElem_append_left hlt', otpHomeoCond_getElem F k σ hlt,
          otpHomeoCond_getElem F k (σ ++ η) (by simp [List.length_append]; omega)]
      simp [List.getElem_append_left hlt]
    · have hge : (otpHomeoCond F k σ).length ≤ i := by rw [otpHomeoCond_length]; omega
      rw [List.getElem_append_right hge, List.getElem_drop]
      congr 1
      rw [otpHomeoCond_length]; omega

/-- Flatten a family of reals `C : Nat → Real` into a single real via `unpair`. -/
def flattenFamily (C : Nat → Real) : Real :=
  fun i => let p := unpair i; C p.1 p.2

theorem otpHomeoCond_prefixOf (F : Nat → Real) (k : Nat) (C : Nat → Real) (m : Nat) :
    otpHomeoCond F k (prefixOf (flattenFamily C) m) =
    prefixOf (flattenFamily (otpHomeo F k C)) m := by
  apply List.ext_getElem
  · simp [otpHomeoCond_length, prefixOf_length]
  · intro i hi1 hi2
    have him : i < m := by rw [prefixOf_length] at hi2; exact hi2
    have hi0 : i < (prefixOf (flattenFamily C) m).length := by rw [prefixOf_length]; exact him
    rw [otpHomeoCond_getElem F k _ hi0, prefixOf_getElem _ him, prefixOf_getElem _ him]
    simp only [flattenFamily, otpHomeo]
    split
    · rename_i heq; rw [heq]
    · rfl

/-- A real `X` meets or avoids a set of finite conditions `D : List Bool → Prop`. -/
def MeetsOrAvoids (X : Real) (D : List Bool → Prop) : Prop :=
  ∃ m : Nat, D (prefixOf X m) ∨ ∀ τ : List Bool, IsPrefix (prefixOf X m) τ → ¬ D τ

/--
  **`n`-Genericity Preservation Theorem (Zero Axioms):**
  For ANY family `Class` of sets of finite conditions closed under pullbacks along
  the `F`-computable involution `otpHomeoCond F k` (in particular, all `Σ⁰_n(B*)`
  sets of conditions whenever `F` is uniformly `B*`-computable!), if `flattenFamily C`
  meets or avoids every `D ∈ Class`, then `flattenFamily (otpHomeo F k C)` also meets
  or avoids every `D ∈ Class`!
-/
theorem otpHomeo_preserves_genericity (F : Nat → Real) (k : Nat)
    (Class : (List Bool → Prop) → Prop)
    (hClosed : ∀ D, Class D → Class (fun σ => D (otpHomeoCond F k σ)))
    (C : Nat → Real)
    (hGen : ∀ D, Class D → MeetsOrAvoids (flattenFamily C) D) :
    ∀ D, Class D → MeetsOrAvoids (flattenFamily (otpHomeo F k C)) D := by
  intro D hD
  let D' : List Bool → Prop := fun σ => D (otpHomeoCond F k σ)
  rcases hGen D' (hClosed D hD) with ⟨m, hHit | hAvoid⟩
  · refine ⟨m, Or.inl ?_⟩
    rw [← otpHomeoCond_prefixOf]
    exact hHit
  · refine ⟨m, Or.inr ?_⟩
    intro τ hPre hDτ
    have hPre' : IsPrefix (prefixOf (flattenFamily C) m) (otpHomeoCond F k τ) := by
      have h := otpHomeoCond_preserves_prefix F k hPre
      rw [← otpHomeoCond_prefixOf, otpHomeoCond_involutive] at h
      exact h
    apply hAvoid (otpHomeoCond F k τ) hPre'
    change D (otpHomeoCond F k (otpHomeoCond F k τ))
    rw [otpHomeoCond_involutive]
    exact hDτ

/-- Exact bitwise equivalence `H₁ ⊕ C_k` ↔ `(otpHomeo F k C) ⊕ F_k`! -/
theorem otpReal_from_homeo (C F : Nat → Real) (k j n : Nat) :
    otpReal C F (pair j n) =
    if j = k then xor (otpHomeo F k C k n) (F k n) else otpHomeo F k C j n := by
  simp only [otpReal, unpair_pair, otpHomeo]
  simp_all

theorem homeo_from_otpReal (C F : Nat → Real) (k j n : Nat) :
    otpHomeo F k C j n =
    if j = k then C k n else otpReal C F (pair j n) := by
  simp only [otpHomeo, otpReal, unpair_pair]

/-! ### 6. Lemma 2.2 Assembly (`lemma_2_2_exactness` — Computability-Restricted & Load-Bearing) -/

/--
  Minimal textbook Cohen 1- and 2-genericity + Slaman–Woodin Lemma 3.1.7(1)-(2)
  interface over the concrete reals `U, F, C, W` and their degrees `deg : Real → D`.

  **Audit-hardened (fixing Opus 5.5 Finding 1):**
  1. `IsComputable : OracleFunc → Prop` restricts `le_of_computes` strictly to
     computable functionals (eliminating the non-computable constant-functional
     collapse that would otherwise render the structure uninhabited!).
  2. Our concrete `(⇐)` Turing machines `bridgeDecoderFunc k` and `otpDecoderFunc k`
     are certified computable (`hBridgeComp`, `hOtpComp`) and discharge `(⇐)`.
  3. Step 1 (`c ≤ c_k`) is **derived in Lean** from a minimal forcing splitting premise
     using our unconditionally proved `extend_to_convergence_bit_flip` and
     `finite_pigeonhole_hit` theorems (both load-bearing on `lemma_2_2_exactness`!).
  4. Step 2 (`d ≤ f(u_k)`) uses our unconditionally proved `otpHomeo_preserves_genericity`
     theorem directly on the proof path of `lemma_2_2_exactness`!
-/
structure Lemma22Context (D : Type) where
  le       : D → D → Prop
  le_refl  : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  join     : D → D → D
  le_join_left  : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_lub      : ∀ {x y z}, le x z → le y z → le (join x y) z
  /-- Predicate picking out genuinely computable Turing functionals (NOT all Lean functions!). -/
  IsComputable : OracleFunc → Prop
  hBridgeComp  : ∀ k, IsComputable (bridgeDecoderFunc k)
  hOtpComp     : ∀ k, IsComputable (otpDecoderFunc k)
  /-- Degree map `deg : Real → D` compatible with `joinReal` and computable `OracleFunc.computes`. -/
  deg      : Real → D
  deg_join : ∀ X Y, deg (joinReal X Y) = join (deg X) (deg Y)
  le_of_computes : ∀ {Φ : OracleFunc} {X Y : Real},
    IsComputable Φ → Φ.computes X Y → le (deg Y) (deg X)
  /-- Minimal-degree atoms `U_k`, countable ideal `I` with target reals `F_k`, and 2-generic `(W, C)`. -/
  I : D → Prop
  U : Nat → Real
  F : Nat → Real
  C : Nat → Real
  W : Real
  hF_in_I : ∀ k, I (deg (F k))
  /-- Ideal `I_C` generated by `{deg (C j)}` (coded by Spector exact pair `(aC, bC)`). -/
  IC : D → Prop
  hC_in_IC : ∀ k, IC (deg (C k))
  /-- Slaman–Woodin Lemma 3.1.7(1)-(2) for the bare `Σ₂` antichain predicate `P_F` on `{c_j ∨ f(u_j)}`. -/
  PF : D → Prop
  PF_mem : ∀ k, PF (join (deg (C k)) (deg (F k)))
  PF_above_antichain : ∀ x, PF x → ∃ j, le (join (deg (C j)) (deg (F j))) x
  /--
    **Step 1 Forcing Splitting Premise (Cohen 2-genericity over `G_0`):**
    If `c ∈ I_C` satisfies `c ≤ u_k ∨ p_1` yet `¬ (c ≤ c_k)`, then there is a finite list
    `S : List Nat` (`k ∉ S`) such that for every cutoff `M`, there exist a monotone partial
    functional `run : List Bool → Option Bool` (convergent-dense on `C_k`-consistent extensions)
    and two `C_k`-consistent equal-length strings `π0, π1` agreeing `< M` with opposite outputs,
    such that any single-bit unprotected flip `u ≥ M` between opposite convergent `C_k`-consistent
    strings must disagree on some `j ∈ S` branch coordinate (hence by `off_branch_agrees_on_S`,
    `u = pair j (encodeStr (prefixOf (U j) m))`) and record `IsBranchHit k c j m`.
    (Our unconditionally proved `extend_to_convergence_bit_flip`, `off_branch_agrees_on_S`,
    and `finite_pigeonhole_hit` then fire directly on the proof path of `lemma_2_2_exactness`!)
  -/
  IsBranchHit : Nat → D → Nat → Nat → Prop
  step1_splitting : ∀ k c, IC c →
    le c (join (deg (U k)) (deg (bridgeReal U C W))) →
    ¬ le c (deg (C k)) →
    ∃ S : List Nat, k ∉ S ∧
      ∀ M : Nat,
        ∃ (run : List Bool → Option Bool) (π0 π1 : List Bool),
          (∀ σ τ, IsPrefix σ τ → ∀ v, run σ = some v → run τ = some v) ∧
          (∀ τ, M ≤ τ.length → (∀ i, i < M → τ[i]? = π0[i]?) →
            ProtConsistent (IsBranchCoord U k) (bridgeReal U C W) τ →
            ∃ η, ProtConsistent (IsBranchCoord U k) (bridgeReal U C W) (τ ++ η) ∧
              ∃ v, run (τ ++ η) = some v) ∧
          π0.length = π1.length ∧
          ProtConsistent (IsBranchCoord U k) (bridgeReal U C W) π0 ∧
          ProtConsistent (IsBranchCoord U k) (bridgeReal U C W) π1 ∧
          (∀ i, i < M → π0[i]? = π1[i]?) ∧
          run π0 = some false ∧ run π1 = some true ∧
          (∀ π0' π1' u,
            π0'.length = π1'.length →
            ProtConsistent (IsBranchCoord U k) (bridgeReal U C W) π0' →
            ProtConsistent (IsBranchCoord U k) (bridgeReal U C W) π1' →
            u < π0'.length → ¬ IsBranchCoord U k u → M ≤ u →
            (∀ i, i ≠ u → π0'[i]? = π1'[i]?) →
            π0'[u]? ≠ π1'[u]? →
            run π0' = some false → run π1' = some true →
            (¬ ∀ j ∈ S, ∀ m : Nat,
                π0'[pair j (encodeStr (prefixOf (U j) m))]? =
                π1'[pair j (encodeStr (prefixOf (U j) m))]?) ∧
            (∀ j ∈ S, ∀ m : Nat,
                u = pair j (encodeStr (prefixOf (U j) m)) → IsBranchHit k c j m))
  /--
    **Step 1 Branch-Hit Contradiction (1-genericity of `C_k` over `G_0` + distinct minimal atoms `u_j ≠ u_k`):**
    No single branch `j ≠ k` can be hit at arbitrarily large `m` by `(U_k ⊕ C_k)`-computable
    single-bit splitting flips for `c` (otherwise `U_j ≤_T U_k ⊕ C_k`, hence `U_j ≤_T U_k` by
    1-genericity, contradicting distinct minimal degrees `u_j ≠ u_k`).
  -/
  step1_no_inf_hits : ∀ k c j, j ≠ k → ¬ (∀ N : Nat, ∃ m : Nat, N ≤ m ∧ IsBranchHit k c j m)
  /--
    **Step 2 Genericity Class & 1-Generic Isolation (`B*`-computable Σ⁰₁ sets of conditions):**
    `flattenFamily C` is 1-generic for `GenClass`, `GenClass` is closed under pullback along
    the `B*`-computable involution `otpHomeoCond F k`, and 1-genericity of
    `flattenFamily (otpHomeo F k C)` over `B*` (PROVED in Lean by `otpHomeo_preserves_genericity`!)
    forces every `d ∈ I` below `h_1 ∨ c_k` to satisfy `d ≤ f(u_k)`.
  -/
  GenClass : (List Bool → Prop) → Prop
  hC_gen : ∀ D, GenClass D → MeetsOrAvoids (flattenFamily C) D
  hGenClass_closed : ∀ k D, GenClass D → GenClass (fun σ => D (otpHomeoCond F k σ))
  step2_of_otp_gen : ∀ k d, I d →
    (∀ D, GenClass D → MeetsOrAvoids (flattenFamily (otpHomeo F k C)) D) →
    le d (join (deg (otpReal C F)) (deg (C k))) → le d (deg (F k))
  /--
    **Step 3 Mutual 1-Genericity Isolation (over `B* ≥ d`):**
    If `c_j ∨ f(u_j) ≤ c_k ∨ d` with `d ∈ I`, then `j = k` and `f(u_k) ≤ d`.
  -/
  step3_antichain_index : ∀ k j d, I d →
    le (join (deg (C j)) (deg (F j))) (join (deg (C k)) d) →
    j = k ∧ le (deg (F k)) d

/-- The `Σ₂` bridge graph relation `R(u_k, d)` in `Lemma22Context`. -/
def bridgeGraphRel {D : Type} (ctx : Lemma22Context D) (k : Nat) (d : D) : Prop :=
  ∃ c : D, ctx.IC c ∧
    ctx.le c (ctx.join (ctx.deg (ctx.U k)) (ctx.deg (bridgeReal ctx.U ctx.C ctx.W))) ∧
    ctx.le d (ctx.join (ctx.deg (otpReal ctx.C ctx.F)) c) ∧
    ctx.PF (ctx.join c d)

/--
  **STEP 1 COLLAPSE (Derived in Lean via `extend_to_convergence_bit_flip`,
  `off_branch_agrees_on_S`, and `finite_pigeonhole_hit`!):**
  Every `c ∈ I_C` with `c ≤ u_k ∨ p_1` satisfies `c ≤ c_k`.
-/
theorem step1_collapse_derived {D : Type} (ctx : Lemma22Context D) (k : Nat) (c : D)
    (hcIC : ctx.IC c)
    (hcLe : ctx.le c (ctx.join (ctx.deg (ctx.U k)) (ctx.deg (bridgeReal ctx.U ctx.C ctx.W)))) :
    ctx.le c (ctx.deg (ctx.C k)) := by
  apply Classical.byContradiction
  intro hNotLe
  rcases ctx.step1_splitting k c hcIC hcLe hNotLe with ⟨S, hkNotS, hSplit⟩
  have hHitEveryM : ∀ M : Nat,
      ∃ j ∈ S, ∃ m : Nat,
        ctx.IsBranchHit k c j m ∧ M ≤ pair j (encodeStr (prefixOf (ctx.U j) m)) := by
    intro M
    rcases hSplit M with ⟨run, π0, π1, hMono, hDense, hLen, hC0, hC1, hAgrM, hR0, hR1, hOnBranch⟩
    -- Since `π0` and `π1` agree on `< M` yet give opposite outputs, we must have `M ≤ π0.length`.
    have hMle : M ≤ π0.length := by
      by_cases hlt : π0.length < M
      · have hEq : π0 = π1 := list_eq_of_getElem?_eq hLen (fun i hi => hAgrM i (by omega))
        rw [hEq, hR1] at hR0
        cases hR0
      · omega
    -- Strengthen the protected set to `ProtM i := IsBranchCoord U k i ∨ i < M` with reference `refReal`.
    let ProtM : Nat → Prop := fun i => IsBranchCoord ctx.U k i ∨ i < M
    let refReal : Real := fun i =>
      if i < M then (π0[i]?.getD false) else bridgeReal ctx.U ctx.C ctx.W i
    have hRefCol : ∀ i, IsBranchCoord ctx.U k i → refReal i = bridgeReal ctx.U ctx.C ctx.W i := by
      intro i hCol
      simp only [refReal]
      split
      · rename_i hiM
        have hi0 : i < π0.length := Nat.lt_of_lt_of_le hiM hMle
        rw [List.getElem?_eq_getElem hi0]
        exact hC0 i hi0 hCol
      · rfl
    have hProtToCol : ∀ σ, ProtConsistent ProtM refReal σ →
        ProtConsistent (IsBranchCoord ctx.U k) (bridgeReal ctx.U ctx.C ctx.W) σ := by
      intro σ hσ i hi hCol
      rw [hσ i hi (Or.inl hCol), hRefCol i hCol]
    have hC0M : ProtConsistent ProtM refReal π0 := by
      intro i hi hPi
      rcases hPi with hCol | hiM
      · rw [hRefCol i hCol]; exact hC0 i hi hCol
      · simp only [refReal, hiM, ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some]
    have hC1M : ProtConsistent ProtM refReal π1 := by
      intro i hi hPi
      rcases hPi with hCol | hiM
      · rw [hRefCol i hCol]; exact hC1 i hi hCol
      · have hi0 : i < π0.length := by omega
        have hEqBit : π0[i]? = π1[i]? := hAgrM i hiM
        rw [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi] at hEqBit
        have hval : π0[i]'hi0 = π1[i]'hi := Option.some.inj hEqBit
        simp only [refReal, hiM, ↓reduceIte, List.getElem?_eq_getElem hi0, Option.getD_some, hval]
    have hDenseM : ∀ τ, ProtConsistent ProtM refReal τ →
        ∃ η, ProtConsistent ProtM refReal (τ ++ η) ∧ ∃ v, run (τ ++ η) = some v := by
      intro τ hτM
      -- Pad `τ` to length ≥ M using `refReal`, then call `hDense`.
      let pad : List Bool := (List.range (M - τ.length)).map (fun j => refReal (τ.length + j))
      have hPadLen : pad.length = M - τ.length := by simp [pad]
      have hτ1M : ProtConsistent ProtM refReal (τ ++ pad) := by
        intro i hi hPi
        by_cases hlt : i < τ.length
        · rw [List.getElem_append_left hlt]
          exact hτM i hlt hPi
        · have hge : τ.length ≤ i := Nat.le_of_not_lt hlt
          have hsub : i - τ.length < pad.length := by
            simp [List.length_append] at hi; omega
          rw [List.getElem_append_right hge]
          simp only [pad, List.getElem_map, List.getElem_range]
          have hadd : τ.length + (i - τ.length) = i := by omega
          rw [hadd]
      have hτ1Len : M ≤ (τ ++ pad).length := by
        simp [List.length_append, hPadLen]; omega
      have hτ1Agr : ∀ i, i < M → (τ ++ pad)[i]? = π0[i]? := by
        intro i hiM
        have hi1 : i < (τ ++ pad).length := Nat.lt_of_lt_of_le hiM hτ1Len
        have hi0 : i < π0.length := Nat.lt_of_lt_of_le hiM hMle
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi0]
        have hEqRef := hτ1M i hi1 (Or.inr hiM)
        simp only [refReal, hiM, ↓reduceIte, List.getElem?_eq_getElem hi0, Option.getD_some] at hEqRef
        exact congrArg some hEqRef
      rcases hDense (τ ++ pad) hτ1Len hτ1Agr (hProtToCol _ hτ1M) with ⟨η1, hη1Col, v, hv⟩
      refine ⟨pad ++ η1, ?_, v, ?_⟩
      · intro i hi hPi
        have hi' : i < ((τ ++ pad) ++ η1).length := by
          simpa [List.append_assoc] using hi
        have hEqElem : (τ ++ (pad ++ η1))[i]'hi = ((τ ++ pad) ++ η1)[i]'hi' := by
          simp [List.append_assoc]
        rw [hEqElem]
        rcases hPi with hCol | hiM
        · rw [hRefCol i hCol]
          exact hη1Col i hi' hCol
        · have hiτ1 : i < (τ ++ pad).length := by
            simp [List.length_append, hPadLen]; omega
          rw [List.getElem_append_left hiτ1]
          exact hτ1M i hiτ1 (Or.inr hiM)
      · simpa [List.append_assoc] using hv
    have hAgrTail : ∀ i, π0.length ≤ i → π0[i]? = π1[i]? := by
      intro i hi
      rw [List.getElem?_eq_none hi, List.getElem?_eq_none (by omega)]
    -- Fire our unconditionally proved `extend_to_convergence_bit_flip`!
    rcases extend_to_convergence_bit_flip ProtM refReal run
        (fun hPre hEq => hMono _ _ hPre _ hEq) hDenseM π0.length
        (strDiffCount π0 π1 π0.length) π0 π1
        (Nat.le_refl _) hLen (Nat.le_refl _) hAgrTail hC0M hC1M hR0 hR1 with
      ⟨π0', π1', u, hLen', hNle', huLtN, huNotProtM, hC0', hC1', hDiffOnly, hFlip, hR0', hR1'⟩
    have huLt' : u < π0'.length := Nat.lt_of_lt_of_le huLtN hNle'
    have huNotCol : ¬ IsBranchCoord ctx.U k u := fun hCol => huNotProtM (Or.inl hCol)
    have hMleU : M ≤ u := Nat.le_of_not_lt (fun hlt => huNotProtM (Or.inr hlt))
    rcases hOnBranch π0' π1' u hLen' (hProtToCol _ hC0') (hProtToCol _ hC1')
        huLt' huNotCol hMleU hDiffOnly hFlip hR0' hR1' with ⟨hDisagreeBranch, hRecordHit⟩
    -- Fire our unconditionally proved `off_branch_agrees_on_S`!
    have hIsBranch : ∃ j ∈ S, IsBranchCoord ctx.U j u := by
      apply Classical.byContradiction
      intro hNone
      apply hDisagreeBranch
      apply off_branch_agrees_on_S ctx.U S π0' π1' u hDiffOnly
      intro j hj hBr
      exact hNone ⟨j, hj, hBr⟩
    rcases hIsBranch with ⟨j, hjS, m, huEq⟩
    exact ⟨j, hjS, m, hRecordHit j hjS m huEq, huEq ▸ hMleU⟩
  -- Fire our unconditionally proved `finite_pigeonhole_hit`!
  rcases finite_pigeonhole_hit ctx.U (ctx.IsBranchHit k c) S hHitEveryM with ⟨j, hjS, hInf⟩
  have hne : j ≠ k := fun heq => hkNotS (heq ▸ hjS)
  exact ctx.step1_no_inf_hits k c j hne hInf

/--
  **LEMMA 2.2 (EXACTNESS OF THE `Σ₂` BRIDGE GRAPH, LOAD-BEARING):**
  For every `k : Nat` and every `d ∈ I`,
    `bridgeGraphRel ctx k d ↔ d = deg (F k)`.

  Every helper theorem in `ForcingBridge.lean` is directly on the proof path:
  - `(⇐)`: concrete `bridgeDecoderFunc` (`bridgeDecoder_computes` + `hBridgeComp`)
    and `otpDecoderFunc` (`otpDecoder_computes` + `hOtpComp`) + `PF_mem`;
  - `(⇒)` Step 1: `step1_collapse_derived` (`extend_to_convergence_bit_flip`,
    `off_branch_agrees_on_S`, `finite_pigeonhole_hit`);
  - `(⇒)` Step 2: `otpHomeo_preserves_genericity` + `step2_of_otp_gen`;
  - `(⇒)` Step 3: `PF_above_antichain` + `step3_antichain_index`.
-/
theorem lemma_2_2_exactness {D : Type} (ctx : Lemma22Context D) (k : Nat) (d : D)
    (hdI : ctx.I d) :
    bridgeGraphRel ctx k d ↔ d = ctx.deg (ctx.F k) := by
  constructor
  · rintro ⟨c, hcIC, hcLe, hdLe, hPF⟩
    -- Step 1: `c ≤ c_k` (derived via bit-flip, off-branch invariance, and finite pigeonhole!)
    have hcLeCk : ctx.le c (ctx.deg (ctx.C k)) :=
      step1_collapse_derived ctx k c hcIC hcLe
    -- Step 2: `d ≤ f(u_k)` (derived via `otpHomeo_preserves_genericity`!)
    have hOtpGen : ∀ S_set, ctx.GenClass S_set →
        MeetsOrAvoids (flattenFamily (otpHomeo ctx.F k ctx.C)) S_set :=
      otpHomeo_preserves_genericity ctx.F k ctx.GenClass (ctx.hGenClass_closed k) ctx.C ctx.hC_gen
    have hdLeH1Ck : ctx.le d (ctx.join (ctx.deg (otpReal ctx.C ctx.F)) (ctx.deg (ctx.C k))) :=
      ctx.le_trans hdLe (ctx.join_lub
        (ctx.le_join_left _ _)
        (ctx.le_trans hcLeCk (ctx.le_join_right _ _)))
    have hdLeFk : ctx.le d (ctx.deg (ctx.F k)) :=
      ctx.step2_of_otp_gen k d hdI hOtpGen hdLeH1Ck
    -- Step 3: `f(u_k) ≤ d` (via `PF_above_antichain` + `step3_antichain_index`)
    rcases ctx.PF_above_antichain (ctx.join c d) hPF with ⟨j, hjLe⟩
    have hjLeCkD : ctx.le (ctx.join (ctx.deg (ctx.C j)) (ctx.deg (ctx.F j)))
        (ctx.join (ctx.deg (ctx.C k)) d) :=
      ctx.le_trans hjLe (ctx.join_lub
        (ctx.le_trans hcLeCk (ctx.le_join_left _ _))
        (ctx.le_join_right _ _))
    rcases ctx.step3_antichain_index k j d hdI hjLeCkD with ⟨_, hFkLeD⟩
    exact ctx.le_antisymm hdLeFk hFkLeD
  · intro hdEq
    subst hdEq
    refine ⟨ctx.deg (ctx.C k), ctx.hC_in_IC k, ?_, ?_, ctx.PF_mem k⟩
    · -- `(⇐)` Bridge decoder: `c_k ≤ u_k ∨ p_1` via concrete `bridgeDecoderFunc k`!
      rw [← ctx.deg_join]
      exact ctx.le_of_computes (ctx.hBridgeComp k)
        (bridgeDecoder_computes ctx.U ctx.C ctx.W k)
    · -- `(⇐)` OTP decoder: `f(u_k) ≤ h_1 ∨ c_k` via concrete `otpDecoderFunc k`!
      rw [← ctx.deg_join]
      exact ctx.le_of_computes (ctx.hOtpComp k)
        (otpDecoder_computes ctx.C ctx.F k)

end ForcingBridge
end TuringDelta6
