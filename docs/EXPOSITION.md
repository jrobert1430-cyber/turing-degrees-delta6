# Uniform $\Delta_6$-Definability of Every Arithmetic Turing Degree in $(\mathcal{D}, \le_T)$

**Context.** Following OpenAI's unrefereed proof of the rigidity of the Turing degrees (*Rigidity of the Turing degrees*, dated Sept. 24, 2026; released Oct. 6, 2026, commit `adc7f12`; expository notes by Andrew Marks, *Rigidity of the Turing Degrees (after OpenAI)*, Oct. 7, 2026), Slaman and Woodin's equivalence (2005, Theorem 7.5.3) immediately yields parameter-free biinterpretability of $(\mathcal{D}, \le_T)$ with full second-order arithmetic, making every arithmetic Turing degree—in particular degrees not $\ge \mathbf{0}''$, since degrees $\ge \mathbf{0}''$ were already parameter-free definable by Slaman–Woodin Cor. 7.3.4 / Shore 2007 Thm. 1.2—first-order definable in the pure partial-order language $\mathcal{L} = \{\le\}$. On December 6, 2026, Bjørn Kjos-Hanssen noted that reading the count off the Slaman–Woodin translation places degrees $\mathbf{0} \le \mathbf{d} \le \mathbf{0}'$ at $\Pi_{20}$ (tightened in subsequent discussion to $\Pi_{11}$), while independently Hart-Hodgson, Huang, and Ng (Nov. 15, 2026, Mathathon T00003, unrefereed) gave a $\Pi_6$ definition of $w = x'$ and $\mathbf{0}'$ conditional on an assumption `(T)`.

This note establishes a **uniform $\Delta_6$ (both $\Sigma_6$ and $\Pi_6$) upper bound** in pure $\mathcal{L} = \{\le\}$ — not only for $\mathbf{0} \le \mathbf{d} \le \mathbf{0}'$, but **uniformly for every arithmetic Turing degree $\mathbf{d}$** (including $\mathbf{0}'$ itself) — alongside an elementary **$\Sigma_2$ lower bound** showing no degree $\mathbf{d} > \mathbf{0}$ is $\Sigma_2$-definable, together with a standalone Lean 4.36 formalization verifying the closed literal AST prenex ranks, free-variable uniqueness, and algebraic/persistence reductions with zero `sorry`s and zero custom axioms.

---

## 1. Main Theorems

**Theorem 1 (Uniform $\Delta_6$-Definability of Arithmetic Turing Degrees).**
*In the pure partial-order language $\mathcal{L} = \{\le\}$ of the Turing degrees $(\mathcal{D}, \le_T)$, for every arithmetic Turing degree $\mathbf{d}$ (in particular every $\mathbf{0} \le \mathbf{d} \le \mathbf{0}'$, and $\mathbf{0}'$ itself), there exist a literal prenex $\Sigma_6$ formula $\Phi^{\Sigma_6}_{\mathbf{d}}(x)$ and a literal prenex $\Pi_6$ formula $\Phi^{\Pi_6}_{\mathbf{d}}(x)$ such that for all $x \in \mathcal{D}$:*
$$(\mathcal{D}, \le_T) \models \Phi^{\Sigma_6}_{\mathbf{d}}(x) \;\Longleftrightarrow\; (\mathcal{D}, \le_T) \models \Phi^{\Pi_6}_{\mathbf{d}}(x) \;\Longleftrightarrow\; x = \mathbf{d}.$$

**Theorem 2 ($\Sigma_2$ Lower Bound).**
*In $(\mathcal{D}, \le_T)$ with pure $\mathcal{L} = \{\le\}$, no non-zero Turing degree $\mathbf{d} > \mathbf{0}$ is $\Sigma_2$-definable. Indeed, every non-empty $\Sigma_2$-definable subset of $\mathcal{D} \setminus \{\mathbf{0}\}$ has cardinality $2^{\aleph_0}$.*

**Corollary 3 (Uniform $\Delta_6$-Definability of the Iterated Turing Jump Relation).**
*In pure $\mathcal{L} = \{\le\}$, for every $n \in \mathbb{N}$ (in particular $n = 1$, the Turing jump relation $w = x'$), there exist literal prenex $\Sigma_6$ and $\Pi_6$ formulas $\mathrm{Jump}^{\Sigma_6}_n(x, w)$ and $\mathrm{Jump}^{\Pi_6}_n(x, w)$ defining $w = x^{(n)}$ globally across all of $(\mathcal{D}, \le_T)$.*
*(Comparison with Shore 2007: Shore's direct degree-theoretic definition yields $\Pi_9$ for $w = x'$ in pure $\{\le\}$ and is direct, local—working inside every jump ideal containing $\mathbf{0}^{(\omega)}$—and rigidity-free; our $\Delta_6$ definition saves three quantifier alternations globally by relying on rigidity together with Lemmas 2.1–2.3.)*

**Theorem 4 / Theorem 3.A ($\Delta_5$ Frontier Obstruction for $\Sigma_1$ Bridge Graphs).**
*If a quantifier-free conjunction of $\{\le\}$-literals (with existential witnesses, i.e., a $\Sigma_1$ formula $G(u, d)$ with parameters) holds at $d = e$ and at no $d < e$, then every witness tuple must contain degrees strictly below $e$ whose join $j$ satisfies either $j = e$ or $j' \not\le e$. In particular, no $\Sigma_1$ bridge graph whose witnesses lie outside the strict lower cone $(< e)$ can pin any $e \ge \mathbf{0}'$ from below; flattening our $\Sigma_2$ bridge graph directly to $\Sigma_1$ is provably impossible.*

Thus, in pure $\mathcal{L} = \{\le\}$, the exact quantifier-alternation complexity of uniformly defining all degrees $\mathbf{0} \le \mathbf{d} \le \mathbf{0}'$ (or all arithmetic degrees) sits between **$\Pi_2 / \Sigma_3$** and **$\Delta_6$** (whether $\Pi_2, \Sigma_3, \dots, \Pi_5, \Sigma_5$ suffice remains open).

*(Note on prior benchmarks: Before autumn 2026, every arithmetic degree $\mathbf{d} \ge \mathbf{0}''$ was already parameter-free definable by Slaman–Woodin Cor. 7.3.4 / Shore 2007 Thm. 1.2, whereas no intermediate degree $\mathbf{0} < \mathbf{d} < \mathbf{0}'$ was known to be definable at any quantifier level. For the jump itself, Shore's direct degree-theoretic definitions (J. Math. Logic 7(2), 2007) yield $w = x''$ at $\Sigma_6 \land \Pi_6$ and $w = x'$ at $\Pi_8$ in $\{\le, \vee, \wedge\}$, rising by one level in pure $\{\le\}$ to $\Sigma_7 \land \Pi_7$ for $w = x''$ and $\Pi_9$ for $w = x'$ (and hence $\Pi_9$ for $\mathbf{0}'$ in pure $\{\le\}$, or $\Pi_8$ in $\{\le, \vee, \wedge\}$).)*

---

## 2. Proof Architecture (Four Ingredients)

In pure $\mathcal{L} = \{\le\}$, observe that:
- $x = y$, $x < y$, and $d \in I(a, b) :\equiv (d \le a \land d \le b)$ are quantifier-free ($\Delta_0$).
- $z \le a \vee b \iff \forall w\,((a \le w \land b \le w) \to z \le w)$ and $z \le a \vee b \vee c$ are $\Pi_1$.
- $x$ is minimal $\iff (\exists w_1\, x \not\le w_1) \land \forall y\, (y < x \to \forall w_2\, y \le w_2)$ is $\Sigma_1 \land \Pi_1 \subset \Delta_2$.

### Ingredient 1: 1-Round Persistence Elimination (Collapsing 7 Outer Blocks to 3)

Slaman–Woodin's Theorem 7.3.3 + Definition 7.2.3 uses **three** nested extension rounds (`∃A₀ ∀z₁ ∃A₁ ∀z₂ ∃A₂ ∀z₃ ∃A₃`) over countable $\omega$-models of a fragment $T$ of $\mathrm{ZFC}$ to guarantee $\mathbf{0}' \in I_1$, $D^{M_1} = I_1$, and $D^{M_2} = I_2$. We eliminate:
1. the set-theoretic fragment $T$ (replacing it with a countable $\omega$-model of $\mathrm{ACA}_0$, i.e., a countable jump ideal $M \subseteq 2^\omega$, since the Slaman–Woodin Theorem 7.2.4 argument uses only arithmetic closure),
2. the assumption $\mathbf{0}' \in I_1$,
3. both the first round ($\forall z_1 \exists A_1$) and the third round ($\forall z_3 \exists A_3$).

**Lemma 2.1 (1-Round Persistence Elimination).**
*Let $A_1 = (M_1, f_1, I_1)$ consist of a countable jump ideal $D^{M_1}$ (from an $\omega$-model $M_1$ of $\mathrm{ACA}_0$), a countable ideal $I_1 \subseteq \mathcal{D}$, and an order isomorphism $f_1 : D^{M_1} \xrightarrow{\sim} I_1$. Assume only:*
$$\forall z_2 \in \mathcal{D}\; \exists A_2 = (M_2, f_2, I_2)\; \big[\,\text{Assign}(A_2) \;\land\; \text{Extends}(A_2, A_1) \;\land\; z_2 \in I_2\,\big].$$
*Then $f_1(x) = x$ for all $x \in D^{M_1}$.*

*Proof.*
Let $J_0$ be the smallest jump ideal of $\mathcal{D}$ containing $D^{M_1} \cup I_1 \cup \{\mathbf{0}'\}$, and let $\mathbf{J}_0 \in 2^\omega$ compute a presentation of $J_0$ (with degree $p_{J_0} = [\mathbf{J}_0]_T$). For any $y \in \mathcal{D}$, let $J_y$ be the smallest jump ideal containing $J_0 \cup \{p_{J_0}, y\}$. Since $J_y$ is countable, it has an upper bound $b_y \in \mathcal{D}$. Instantiating $z_2 := b_y$ yields $A_2 = (M_2, f_2, I_2)$ extending $A_1$ with $J_y \subseteq I_2$.

We derive locality for any jump ideal $K \subseteq I_2$ containing $f_2(\mathbf{0}')$ (taking $K = J_0$ and $K = J_y$) in four steps from Slaman–Woodin (2005, Theorems 3.2.3 & 3.2.4 and the proofs of Theorems 4.1.4 & 7.2.4):
1. Since $\mathbf{0}' \in J_0 \subseteq J_y \subseteq I_2$, the coding/decoding argument of Theorems 3.2.3 & 3.2.4 (as in the proof of Theorem 7.2.4) yields $I_2 \subseteq D^{M_2}$ (so $K \subseteq D^{M_2}$).
2. Because $f_2(\mathbf{0}') = f_1(\mathbf{0}') \in I_1 \subseteq J_0 \subseteq K$, decoding inside $K$ shows $f_2^{-1}[K] \subseteq K$.
3. Since $\mathbf{0}' \in K$, step (2) yields $f_2^{-1}(\mathbf{0}') \in K$.
4. Applying the same coding/decoding argument to $f_2^{-1}(\mathbf{0}') \in K$ (as in the proof of Theorem 4.1.4) yields $f_2[K] \subseteq K$.

Hence $\rho_y := f_2 \upharpoonright J_y$ is an automorphism of $J_y$ extending $f_1$ whose restriction $\rho_y \upharpoonright J_0$ is an automorphism of $J_0$.

Because $p_{J_0} \in J_y$, Theorem 4.1.7 (whose proof uses that $J_y$ contains the presentation degree $p_{J_0}$) implies that $\rho_y \upharpoonright J_0$ has a presentation arithmetic in $\mathbf{J}_0$. Let $\{\tau_e\}_{e \in \omega}$ enumerate all automorphisms of $J_0$ arithmetic in $\mathbf{J}_0$ that extend $f_1$. If none of the $\tau_e$ were persistent (Definition 4.1.1), each $\tau_e$ would admit a blocking degree $y_e \in \mathcal{D}$ to which it cannot extend; taking an upper bound $y^*$ on $\{y_e\}_{e \in \omega}$ and forming $\rho_{y^*}$ yields an automorphism of $J_{y^*} \ni y_e$ restricting to some $\tau_e$ on $J_0$, a contradiction (Theorem 4.1.10-style diagonalization).

Thus some $\tau_e : J_0 \xrightarrow{\sim} J_0$ extending $f_1$ is persistent on $J_0 \ni \mathbf{0}'$. By Theorem 4.4.3, $\tau_e$ extends to a global automorphism $\pi \in \mathrm{Aut}(\mathcal{D})$. By OpenAI's Oct. 6, 2026 Rigidity Theorem, $\pi = \mathrm{id}_{\mathcal{D}}$, so $f_1 = \pi \upharpoonright D^{M_1} = \mathrm{id}_{D^{M_1}}$. $\square$

Since $\mathrm{Aut}(\mathcal{D}) = \{\mathrm{id}\}$ and every arithmetic degree $\mathbf{d}$ belongs to $D^{M_1}$ for every $\omega$-model $M_1$ of $\mathrm{ACA}_0$ (with an honest witness $I_1 = D^{M_1}, f_1 = \mathrm{id}$ built from Lachlan–Lebeuf 1976 + Spector 1956 + Lemma 2.2), we obtain **both** dual characterizations:
- $\Phi^{\Sigma_6}_{\mathbf{d}}(x) :\equiv \exists A_1\, \big[\text{Assign}(A_1) \land \text{Pin}_{\mathbf{d}}(A_1) \land \forall z_2 \exists A_2\,(\text{Assign}(A_2) \land \text{Extends}(A_2, A_1) \land z_2 \in I_2) \land x = f_1(z_{\mathbf{d}})\big]$,
- $\Phi^{\Pi_6}_{\mathbf{d}}(x) :\equiv \forall A_1\, \big[(\text{Assign}(A_1) \land \text{Pin}_{\mathbf{d}}(A_1) \land \forall z_2 \exists A_2\,(\text{Assign}(A_2) \land \text{Extends}(A_2, A_1) \land z_2 \in I_2)) \to x = f_1(z_{\mathbf{d}})\big]$.

Once $\text{Assign}$ and $\text{Extends}$ are in $\Pi_3$, $\text{Pin}_{\mathbf{d}}$ is in $\Pi_2$, and $x = f_1(z_{\mathbf{d}})$ is in $\Sigma_2$, the inner clause $\forall z_2 \exists A_2\,[\Pi_3]$ is $\Pi_5$, making $\Phi^{\Sigma_6}_{\mathbf{d}} \in \Sigma_6$ and $\Phi^{\Pi_6}_{\mathbf{d}} \in \Pi_6$.

---

### Ingredient 2: Lerman/Lachlan–Lebeuf $\Delta_1$-Closure Coding, Skolemized $\mathrm{ACA}_0$, and Anti-Cheat Standardness ($\Pi_3$)

Every countable ideal $I \subseteq \mathcal{D}$ is coded by a Spector exact pair $(a_I, b_I)$ (Spector 1956: $d \in I \iff d \le a_I \land d \le b_I$, $\Delta_0$, zero ideal axioms needed).

To code a countable structure $\mathcal{S} = (N, M; \text{arity-}\le 3\text{ relations})$ in $\Pi_3$:
1. **Closure-operator upper semilattice $L_M$:** On atoms $A_0 \sqcup A_1 \sqcup A_2 \sqcup \{c_R, \bar{c}_R\}_R$ (three copies of $N \cup M$ plus complementary tag atoms for each `(0,1)` binary relation, `(0,2)` binary relation such as $p_{02}$, and `(0,1,2)` ternary relation $R$), define $\mathrm{cl}(F)$ to add $c_R$ (resp. $\bar{c}_R$) whenever $a^{(0)}, b^{(1)} \in F$ (for `(0,1)` binary $R$), $a^{(0)}, b^{(2)} \in F$ (for `(0,2)` binary $R$, including $p_{02}$), or $a^{(0)}, b^{(1)}, c^{(2)} \in F$ (for ternary $R$) and $R$ holds (resp. fails). Since $\mathrm{cl}$ never adds copy-atoms, $\mathrm{cl}(\mathrm{cl}(F)) = \mathrm{cl}(F)$, every singleton is closed, every subset of $A_0$ is closed, and every binary or ternary relation is coded simultaneously by positive and negative tags. Embed the resulting countable upper semilattice of finite closed sets as an initial segment $I(a_L, b_L) \hookrightarrow \mathcal{D}$ by **Lachlan–Lebeuf (1976)** (*Countable initial segments of the degrees of unsolvability*, J. Symbolic Logic 41(2), 289–300; generalizing Lerman 1971 from finite lattices to countable upper semilattices).
2. **Linked triples & $M$-extensionality:** Representing each element of $N \cup M$ as a triple $(v_0, v_1, v_2)$ of minimal atoms linked by copy bijections $p_{01}, p_{02}$ puts element membership at $\Sigma_1 \land \Pi_1$ and every coded relation at **$\Delta_1$** ($c_R \le a_0 \vee b_1 [\vee c_2]$ is $\Pi_1$; $\bar{c}_R \not\le a_0 \vee b_1 [\vee c_2]$ is $\Sigma_1$), with complementarity verified in $\Pi_2$ for every tag pair. We additionally include **extensionality of $M$** (`axMExt`, $\Pi_3$): $\forall X, Y \in M\, [(\forall n \in N\,(n \in X \leftrightarrow n \in Y)) \to X = Y]$, ensuring `Comp`/`Red` are complete (not merely sound) for $\le_T$ so that $f$ is genuinely well-defined on $D^M$ (and honest witnesses use one code per set in $M$).
3. **Skolemized $\mathrm{ACA}_0$ & MRDP:** Pre-code $\mathrm{Succ}, \mathrm{Add}, \mathrm{Mul}, \mathrm{Pair}, <_N, \mathrm{Mem}, \mathrm{Bit}, \mathrm{Len}, \mathrm{Kleene}_0, \mathrm{Kleene}_1, \mathrm{Init}, \mathrm{Val}_0, \mathrm{Val}_1, J, \mathrm{Join}, \mathrm{Tot}, \mathrm{Comp}, \mathrm{Red}$ as $\Delta_1$ relations. Cantor pairing is pinned directly by the exact polynomial $2z = (x+y)(x+y+1) + 2y$. By Matiyasevich–Robinson–Davis–Putnam (MRDP, 1970), each primitive recursive predicate ($\mathrm{Bit}, \mathrm{Len}, \mathrm{Kleene}_0, \mathrm{Kleene}_1$) and its complement is Diophantine over $(N, +, \times)$, so soundness and completeness are both $\Pi_3$ (with every Diophantine equation compiled explicitly into `InSigma 2` via `fDiophEq`). Using 0/1-valued $\mathrm{Val}_0, \mathrm{Val}_1$ keeps $\mathrm{Tot}(X, e) \leftrightarrow \forall n\,(\mathrm{Val}_0(X, \langle e, n \rangle) \lor \mathrm{Val}_1(X, \langle e, n \rangle))$ in $\Pi_3$; all remaining $\mathrm{ACA}_0$ axioms sit in $\Pi_3$.
4. **Anti-cheat standardness of $\mathcal{N}$ ($\Pi_3$):** Second-order induction over all Spector exact pairs $(u, v)$ on $N^{(0)}$ is $\Pi_3$. To prevent a non-standard model whose atoms are not independent from hiding $\omega$ from exact pairs, we include a Skolemized $\Sigma_2$ relation $U(n_0, w)$ (coded by Ingredient 3 below, intended as $w = 0_0 \vee 1_0 \vee \dots \vee (n-1)_0$) satisfying totality ($\Pi_3$), monotonicity $k <_N n \land U(k_0, w_1) \land U(n_0, w_2) \to k_0 \le w_2$ ($\Pi_2$), and non-containment $U(n_0, w) \to n_0 \not\le w$ ($\Pi_2$). In $Q^+$, every standard $k$ satisfies $k <_N n^*$ for every non-standard $n^*$, forcing $n^*_0 \notin I(\omega)$, so a Spector exact pair for $I(\omega)$ cuts out $\omega$ and contradicts induction.
5. **Extension preservation (`Extends`, $\Pi_3$):** Requiring $\iota$ to be total and single-valued on both $N_1$ and $M_1$, preserve $0_N$ ($\Sigma_2$) and $\mathrm{Succ}$ on $N_1$ ($\Pi_2$), preserve $\mathrm{Mem}$ ($\Pi_2$), and satisfy $f_2 \circ \iota = f_1$ ($\Pi_2$) forces $\iota \upharpoonright N_1 = \mathrm{id}_\omega$ (by standardness of $N_1, N_2$), hence $\iota(X) = X$ as subsets of $\omega$, guaranteeing $D^{M_1} \subseteq D^{M_2}$ and $f_2 \upharpoonright D^{M_1} = f_1$.
6. **Pinning any arithmetic degree $\mathbf{d} = [\Phi_e^{J^n(\emptyset)}]_T$ for good $(n, e)$ in $\Pi_2$:** Anchor the jump chain at $A_1.z_0 = \emptyset$ and the numeral chain at $A_1.n_0 = 0_N$, linking $z_0 \xrightarrow{J} z_1 \xrightarrow{J} \dots \xrightarrow{J} z_n$ and $0_N \xrightarrow{\mathrm{Succ}} \dots \xrightarrow{\mathrm{Succ}} \bar{e}$, with $\mathrm{Tot}(z_n, \bar{e}) \land \mathrm{Comp}(z_n, \bar{e}, z_{\mathbf{d}})$ — strictly $\Pi_2$, completely independent of $n$ and $e$ (where $J(X) \equiv_1 X'$ is the $0/1$-valued Turing jump under MRDP Contract C1–C5, `ACA0Decode.MrdpCorrect`, and $(n, e)$ is *good* when $\Phi_e^{J^n(\emptyset)}$ is total and $\{0, 1\}$-valued).

---

### Ingredient 3: The Tree-Indexed $\Pi_1$ Bridge + One-Time Pad (Coding $f$, $\iota$, and $U$ in Pure $\Sigma_2$)

Standard Slaman–Woodin coding puts the graph of $f : D^M \xrightarrow{\sim} I$ at $\Sigma_3$ (making surjectivity $\forall d \in I\,\exists X \in M\,(f(X)=d)$ hit $\Pi_4$, which would inflate the final bound to $\Pi_7 / \Pi_8$). We drop the graph of **any** function $f : U \to I$ from a countable set of pairwise distinct minimal-degree atoms $U = \{u_k\}_{k \in \omega}$ (with an injective enumeration $k \mapsto u_k$ and chosen representatives $U_k \in u_k$) into any countable ideal $I = I(a_I, b_I)$ (with uniform presentation $B^*$ and uniformly $B^*$-computable representatives $F_k \in f(u_k)$) to **pure $\Sigma_2$**:

Choose $(W, C_0, C_1, \dots)$ **2-generic over the uniform ground real $G_0 := B^* \oplus \bigoplus_{j \in \omega} U_j$** (so the coding map $(W, (C_j)) \mapsto P_1$ is uniformly computable in $G_0$), let $c_k = [C_k]_T$, and let $(a_C, b_C)$ be a Spector exact pair for the ideal $I_C$ generated by $\{c_k\}_{k \in \omega}$. Define:
- **Tree-Indexed Bridge $P_1$:** $P_1(\langle j, \sigma \rangle) := C_j(|\sigma|)$ if $\sigma \subset U_j$, and $P_1(\langle j, \sigma \rangle) := W(\langle j, \sigma \rangle)$ otherwise ($p_1 = [P_1]_T$).
- **One-Time Pad $H_1$:** $H_1(\langle j, n \rangle) := C_j(n) \veebar F_j(n)$ (bitwise XOR $\veebar$, distinct from Turing join $\oplus$; $h_1 = [H_1]_T$).
- **Bare Antichain Predicate $P_F$:** Let $(g_0, g_1, b_F)$ be the Slaman–Woodin antichain parameters (2005, Lemma 3.1.7) for the countable antichain $F = \{c_j \vee f(u_j) : j \in \omega\}$ bounded by $b_F := b_C \vee [B^*]_T$, defining the bare $\Sigma_2$ predicate (dropping the $\Pi_3$ minimality clause):
  $$P_F(c \vee d) :\equiv c \le b_F \land d \le b_F \land \exists z\,(z \le g_0 \vee c \vee d \land z \le g_1 \vee c \vee d \land z \not\le c \vee d).$$

Define the **pure $\Sigma_2$** formula:
$$R(u, d) :\equiv \exists c \le a_C, b_C\; \big[\, c \le u \vee p_1 \;\land\; d \le h_1 \vee c \;\land\; P_F(c \vee d) \,\big].$$

**Lemma 2.2 (Tree-Indexed Bridge + One-Time Pad Exactness).**
*For every atom $u_k \in U$ and every $d \in I$: $R(u_k, d) \iff d = f(u_k)$.*

*Proof.*
($\Leftarrow$) Take $c = c_k \in I_C$: $C_k(n) = P_1(\langle k, U_k \upharpoonright n \rangle)$ gives $c_k \le u_k \vee p_1$; $F_k(n) = H_1(\langle k, n \rangle) \veebar C_k(n)$ gives $f(u_k) \le h_1 \vee c_k$; and $c_k \vee f(u_k) \in F$ gives $P_F(c_k \vee f(u_k))$ by Slaman–Woodin (2005, Lemma 3.1.7(1)).

($\Rightarrow$) Suppose $c \in I_C$ witnesses $R(u_k, d)$, so $c \le c_k \vee \bigvee_{j \in S} c_j$ for some finite $S \not\ni k$.
1. **$c \le c_k$:** Write $C_S := \bigoplus_{j \in S} C_j$. Suppose for contradiction that $Z = \Phi_{e_1}(C_k \oplus C_S) = \Phi_{e_2}(U_k \oplus P_1) \in 2^\omega$ satisfies $Z \not\le_T C_k$ (cutting any output $> 1$ of $\Phi_{e_2}$ to $1$ so $\Phi_{e_2}$ is $\{0, 1\}$-valued when it halts). By van Lambalgen's theorem for Cohen genericity (Yu 2006, Prop. 2.2), $C_S$ is 1-generic over $G_0 \oplus C_k \ge_T U_k \oplus C_k$, so also $Z \not\le_T U_k \oplus C_k$.

   *Root & string-to-condition map:* Fix a finite Cohen condition $q \subset (W, (C_i))$ forcing totality of $\Phi_{e_1}(C_k \oplus C_S)$ and $\Phi_{e_2}(U_k \oplus P_1)$ and $\Phi_{e_1} = \Phi_{e_2}$. Let $q_{P_1} := P_1 \upharpoonright L$, where $L$ is larger than every $P_1$-position whose coordinate $q$ constrains. For any finite string $\pi \supseteq q_{P_1}$, set $r_\pi := q \cup \{(\text{coordinate carried by } x) \mapsto \pi(x) : x < |\pi|\}$ (where $\langle j, \sigma \rangle$ carries $C_j(|\sigma|)$ if $\sigma \subset U_j$ and $W(\langle j, \sigma \rangle)$ otherwise). Since pairing and string coding are bijections, $r_\pi$ is a Cohen condition extending $q$ with $P_1$-trace $\pi$.

   *Density:* Call $\pi \supseteq q_{P_1}$ *$C_k$-consistent* if $\pi(\langle k, U_k \upharpoonright m \rangle) = C_k(m)$ whenever $\langle k, U_k \upharpoonright m \rangle < |\pi|$. Every $\tau \supseteq q_{P_1}$ is the trace of $r_\tau \supseteq q$, hence has a convergent extension on input $n$. Let $E_{\pi, n} := \{\alpha \in 2^{<\omega} : \exists \pi' \supseteq \pi\,[\forall m\,(\langle k, U_k \upharpoonright m \rangle < |\pi'| \to m < |\alpha| \land \pi'(\langle k, U_k \upharpoonright m \rangle) = \alpha(m)) \land \Phi_{e_2}(U_k \oplus \pi')(n)\downarrow]\}$, a $\Sigma^0_1(U_k)$ set. Any prefix $\alpha_0 \subset C_k$ can be extended into $E_{\pi, n}$ by extending $\pi$ $C_k$-consistently past the first $|\alpha_0|$ column-$k$ branch positions and taking a convergent extension; since $C_k$ is 1-generic over $U_k$ (Yu 2006, Prop. 2.2), $C_k$ meets $E_{\pi, n}$, giving a $C_k$-consistent convergent extension of $\pi$.

   *Uniform search & extend-to-convergence walk:* For every $M \ge L$, because $Z \not\le_T U_k \oplus C_k$, there exist $n$ and $C_k$-consistent strings $\pi_0, \pi_1 \supseteq q_{P_1}$ of common length $N > M$ agreeing on all positions $< M$ (witnessed above $P_1 \upharpoonright M$) with $\Phi_{e_2}(U_k \oplus \pi_0)(n)\downarrow = 0 \ne 1 = \Phi_{e_2}(U_k \oplus \pi_1)(n)\downarrow$. Crucially, $U_k \oplus C_k$ finds such a tuple uniformly in $M$ using only the fixed parameter $q_{P_1}$. Using Density and the **Partial-Oracle Extend-to-Convergence Bit-Flip Extraction** (`ForcingBridge.extend_to_convergence_bit_flip`), $U_k \oplus C_k$ effectively walks from $\pi_0$ to $\pi_1$ to produce $C_k$-consistent $\pi'_0, \pi'_1 \supseteq q_{P_1}$ of equal length differing at **strictly one** unprotected bit $u_M = \langle j_M, \sigma_M \rangle \in [M, N)$ with opposite outputs $0$ and $1$.

   *Off-branch exclusion via explicit splicing:* If $u_M \ne \langle j, U_j \upharpoonright m \rangle$ for all $j \in S$, then $r_{\pi'_0}$ and $r_{\pi'_1}$ agree identically on all $(C_k, C_S)$-coordinates (`off_branch_agrees_on_S`). Take $r \supseteq r_{\pi'_0}$ deciding $\Phi_{e_1}(C_k \oplus C_S)(n) = v \in \{0, 1\}$. If $v = 1$, $r$ already contradicts $q \Vdash \Phi_{e_1} = \Phi_{e_2}$; if $v = 0$, the spliced condition $r^* := r_{\pi'_1} \cup (r \upharpoonright (C_k, C_S)\text{-coordinates})$ extends $q$ and forces $\Phi_{e_1}(n) = 0 \ne 1 = \Phi_{e_2}(n)$, again contradicting $q \Vdash \Phi_{e_1} = \Phi_{e_2}$.

   *Pigeonhole & cancellation:* Hence $j_M \in S$ and $\sigma_M \subset U_{j_M}$ for every $M \ge L$. Since $S$ is finite and $u_M \ge M \to \infty$, pigeonhole (`finite_pigeonhole_hit`) gives a single $j \in S$ with arbitrarily long prefixes $\sigma_M \subset U_j$, so $U_j \le_T U_k \oplus C_k$. Since $C_k$ is 1-generic over $G_0 \ge_T U_k \oplus U_j$, cancellation gives $U_j \le_T U_k$, contradicting injectivity of $k \mapsto u_k$ onto distinct minimal atoms.
2. **$d \le f(u_k)$:** From $c \le c_k$ we get $d \le h_1 \vee c_k$. Note $H_1 \oplus C_k \equiv_T R_{\text{otp}} \oplus F_k$ where $R_{\text{otp}} = (C_k, (C_j \veebar F_j)_{j \ne k})$ is the image of $(C_j)_{j \in \omega}$ under a $B^*$-computable homeomorphism (since the representatives $F_j$ are uniformly $B^*$-computable), hence 1-generic over $B^*$. Since $d, f(u_k) \le B^*$, $d \le R_{\text{otp}} \oplus F_k \implies d \le F_k$.
3. **$f(u_k) \le d$:** By **Slaman–Woodin (2005, Lemma 3.1.7(2))**, any degree below $b_F$ satisfying the bare $\Sigma_2$ predicate $P_F$ lies above at least one element of the antichain $F$. Thus $P_F(c \vee d)$ yields some $j$ with $c_j \vee f(u_j) \le c \vee d \le c_k \vee d$; by mutual 1-genericity of $(C_i)$ over $B^* \ge d$ (Yu 2006, Prop. 2.2), we must have $j = k$ and $f(u_k) \le d$.

Hence $d = f(u_k)$. $\square$

*(See `paper/main.tex`, Lemma 2.3 for the complete 12-conjunct `Assign` + 9-conjunct `Extends` + `PinArith` honest-witness verification for every degree $x \in \mathcal{D}$ and every good pair $(n, e)$.)*

With $R(u, d) \in \Sigma_2$ and $u \in M$ at $\Sigma_1 \land \Pi_1$:
- **Totality** ($\forall u \in M\,\exists d \in I\, R(u, d)$) is $\Pi_3$,
- **Surjectivity** ($\forall d \in I\,\exists u \in M\, R(u, d)$) is $\Pi_3$,
- **Order-biconditional** ($\forall u, v \in M\,\forall d_1, d_2 \in I\,((R(u, d_1) \land R(v, d_2)) \to (\mathrm{Red}(u, v) \leftrightarrow d_1 \le d_2))$) is $\Pi_2$, and forces single-valuedness and well-definedness on $D^M$ automatically.

The exact same $\Sigma_2$ bridge codes the inclusion $\iota : N_1 \cup M_1 \hookrightarrow N_2 \cup M_2$ in `Extends(A_2, A_1)` ($\Pi_3$) and the independence map $U(n_0, w)$ ($\Pi_3$).

---

### Ingredient 4: The $\Sigma_2$ Lower Bound (Lerman–Shore 1988; Lean 4 Mechanization)

**Attribution:** Lerman and Shore (1988, *Trans. AMS* 310(2), 669–692; cited on p. 30 of Shore 2007) proved that **no non-zero Turing degree $\mathbf{d} > \mathbf{0}$ is $\Sigma_2$-definable in $(\mathcal{D}, \le_T)$**. Below we recall the direct initial-segment + Kleene–Post proof (which we mechanize from the logic-free order-theoretic `LermanKPPoset` in `TuringDelta6/BridgeAndPersistence.lean`, together with the $2^{\aleph_0}$ cardinality remark).

Suppose $\varphi(x) \equiv \exists \vec{a}\,\forall \vec{b}\,\theta(x, \vec{a}, \vec{b})$ holds of some $\mathbf{d} > \mathbf{0}$ with witnesses $\vec{a} \in \mathcal{D}^k$. Let $U \subset \mathcal{D}$ be the finite upper semilattice generated by $\{\mathbf{0}, \mathbf{d}, \vec{a}\}$. For any initial-segment embedding $h : U \hookrightarrow \mathcal{D}$ with image $I = h[U]$ and any finite tuple $\vec{b}' \in \mathcal{D}^m$, since $I$ is a finite downward-closed upper semilattice, $I \cup \vec{b}'$ generates a finite **directed end-extension** of $I$ (no element of $U' \setminus I$ lies below $I$, and $\{u \in I : u \le b\}$ has a maximum element in $I$ for every $b \in U'$). Every finite directed end-extension $\widetilde{U}' \supseteq U$ embeds into $\mathcal{D}$ over $U$ (Kleene–Post 1954; Sacks 1961; Jockusch 1980): choose mutually 1-generic reals $\{g_c : c \in \widetilde{U}' \setminus U\}$ over $\bigvee U$ and map each $b \in \widetilde{U}' \setminus U$ to $\bigvee\{u \in U : u \le_{\widetilde{U}'} b\} \vee \bigvee\{g_c : c \in \widetilde{U}' \setminus U,\ c \le_{\widetilde{U}'} b\}$. Hence every universal ($\Pi_1$) formula true of $(\mathbf{d}, \vec{a})$ remains true of $(h(\mathbf{d}), h(\vec{a}))$, so $\varphi(h(\mathbf{d}))$ holds. Embedding $U \times U$ as an initial segment (Lerman 1971) already yields $\mathbf{d}' \ne \mathbf{d}$, and embedding the $\omega_1$-fold direct sum $U^{(\omega_1)}$ via Abraham–Shore (1986) yields $\ge \aleph_1$ distinct degrees in the Borel/analytic set $\varphi(\mathcal{D}) \setminus \{\mathbf{0}\}$, hence $2^{\aleph_0}$ by Suslin's perfect set theorem. $\square$

---

## 3. Uniform $\Delta_6$ Iterated Jump Relation & the Levels 2–5 Structural Landscape

### 3.1 Corollary 3 & Proposition S: Uniform $\Delta_6$ for $w = x^{(n)}$ and the Singleton Ladder

Dropping `PinArith` entirely and replacing `TargetMatch` with the $\Sigma_2$ predicate
$$\mathrm{TargetJumpIter}_n(A_1, x, w) :\equiv \exists X_0, \dots, X_n \in M_1\; \Big[\, x \in I_1 \land w \in I_1 \land R_F(X_0, x) \land R_F(X_n, w) \land \bigwedge_{i < n} \mathrm{Jump}(X_i, X_{i+1}) \,\Big]$$
yields dual closed formulas (`JumpSigma6_c mrdp n` in $\Sigma_6$ and `JumpPi6_c mrdp n` in $\Pi_6$, with exact free variables $\{x = 0, w = 1\}$, 0 binder shadows across 11,514 binders):
- $\mathrm{Jump}^{\Sigma_6}_n(x, w) :\equiv \exists A_1\,\big[\mathrm{Assign}(A_1) \land \mathrm{ExtClause}(A_1) \land \mathrm{TargetJumpIter}_n(A_1, x, w)\big]$,
- $\mathrm{Jump}^{\Pi_6}_n(x, w) :\equiv \forall A_1\,\big[(\mathrm{Assign}(A_1) \land \mathrm{ExtClause}(A_1) \land x \in I_1) \to \mathrm{TargetJumpIter}_n(A_1, x, w)\big]$.

Moreover, **Proposition S** (`Level2And3.sigma_n_singleton_imp_pi_n` and `sigma_n_func_imp_pi_n`, unconditionally verified in Lean 4) observes that for any singleton $\{d\}$ or total function graph $w = F(x)$ and any $n \ge 1$, a $\Sigma_n$ definition $\varphi$ automatically yields a $\Pi_n$ definition $\forall y\,(\varphi(y) \to y = x)$ (hence $\Delta_n$). Thus $\Phi^{\Sigma_6}_{\mathbf{d}}$ alone already yields $\Delta_6$, and `JumpSigma6_c` alone already yields $\Delta_6$ for $w = x^{(n)}$; the explicit dual $\Pi_6$ forms provide independent confirmation.

### 3.2 Theorem 3.A, Theorem R, & Theorem Z: $\Delta_5$ and 0-Round Obstructions (`Sigma1Obstruction.lean`, `Level2And3.lean`)

1. **Theorem 3.A (`theorem_3A_sigma1_bridge_nogo`):** With a collapse tag $q$ and internal prefix-generator sort, every conjunct of `Assign` and `Extends` drops to $\Pi_2$ except the three clauses placing the graph $G(u, d)$ under an existential. **Lemma C** (`lemma_C_shrinking`), **Lemma D** (`lemma_D_growing`), and **Theorem 3.A** prove that no $\Sigma_1$ conjunction of $\{\le\}$-literals can pin $e \ge \mathbf{0}'$ from below without witnessing strictly inside $< e$ with join $j$ satisfying $j = e$ or $j' \not\le e$ (modulo Lemma E: Posner–Robinson 1981 cupping families). **Coordinate-Configuration Shrinkability** (`coordinate_config_shrinkable`) further proves every finite coordinate configuration below an independent column family is simultaneously shrinkable.
2. **Route A Refutation & Theorem R (`theorem_R_principal_and_iso`, `theorem_R_persistence`):** Weakening the bridge graph to an upper-half ideal map $\Theta(u) \subseteq I$ admits two semantic cheats surviving 1-round extension. Adding four genuine $\Pi_2$ axioms (`A7`, `GenJoin`, `PR`, `MinSurj`) kills both cheats and forces an extension-persistent upper-semilattice isomorphism $g : J^* \xrightarrow{\sim} I^*$ on minimal-generated degrees (which by Ellison–Lewis 2010 contains $\{x \ge \mathbf{0}'\}$), reducing $\Delta_5$ soundness to whether rigidity extends to cone isomorphisms $\mathcal{D}(\ge b) \cong \mathcal{D}(\ge c)$ (still open).
3. **Theorem Z (`theorem_Z_direct_sum_zero_round`):** Omitting `ExtClause` (`∀z₂ ∃A₂`) altogether fails for any transport-invariant 0-round ideal-coding formula $\exists A\,(\mathrm{Assign}(A) \land \mathrm{Target}(A, x))$: embedding the $\omega$-fold direct sum $I^{(\omega)}$ (`DirectSumOmega`) via Lachlan–Lebeuf (1976) produces infinitely many pairwise-disjoint degrees $\sigma_k(d)$ ($\sigma_j(d) \wedge \sigma_k(d) = \mathbf{0}$) all satisfying the 0-round formula (zero cone-avoidance needed).

### 3.3 Levels 2–3 Structural Map: Full Theorem A, Shore's Countable $C_\omega$, Theorems W & L, $Q''$, Prop. T, & Prop. E (`Level2And3.lean`, `Level2Confinement.lean`)

- **Full Theorem A (`AmalgamUSL`, `universal_finite_cone_degree_pi2`):** Constructing the countable amalgamated coproduct $W_L = \bigoplus_L V_i$ of all finite USLs extending an **arbitrary** finite USL $L$ via the least-fixed-point coreflection $b^*(x) \in L$, and embedding $W_L^{(\omega)}$ via Lachlan–Lebeuf (1976), yields infinitely many pairwise-disjoint **universal degrees** $d^*_k$ with lower cone $\simeq L$ whose $\Pi_2$ theory is contained in that of **every** degree with lower cone $\simeq L$. Hence no $d^*_k$ is $\Pi_2$-definable.
- **Countable $\Pi_2$ Class $C_\omega$ vs. Uncountable $\Sigma_2$ Classes (`cOmega_inPi2`, `eval_cOmega_iff`, `countable_pi2_class_with_nonzero`):** Unlike $\Sigma_2$ classes in $\mathcal{D} \setminus \{\mathbf{0}\}$ (always size $2^{\aleph_0}$ by Lerman–Shore 1988), Shore's class $C_\omega = \{x \mid \forall z\,(z \vee x\text{ is not a minimal cover of }z)\}$ is literally $\Pi_2$-definable in pure $\{\le\}$, contains every $\mathbf{0}^{(n)}$ (Jockusch–Soare 1970) and every $n$-REA degree (Shore–Slaman 2001), and satisfies $C_\omega \subseteq \mathcal{A}$ (Jockusch–Shore 1984) — hence is **countable**. Level 2 ($\Pi_2$) is genuinely sharper than $\Sigma_2$ and NOT closed.
- **Theorem W (`pi2_witness_confinement`), Theorem L (`bounded_pi2_transfer_iff`), & First Undecided Instance $Q''$ (`fTau`, `tau_false_of_end_extension`):** Any witness $e \neq \mathbf{0}'$ to Conjecture P ($\mathrm{Th}_{\Pi_2}(\mathcal{D}, \mathbf{0}') \subseteq \mathrm{Th}_{\Pi_2}(\mathcal{D}, e)$) must lie in $C_\omega$ (hence be arithmetic), must not be a minimal cover (`fIsMinimalCover`), and must have no strong minimal cover (`fHasSMC`) — excluding all non-arithmetic degrees, $\mathbf{0}^{(\omega)}$ and above, all $n$-generics ($n \ge 2$, Kumabe 1993), and all finite-lower-cone degrees. At $e = \mathbf{0}''$, modulo Lerman–Shore (1988) at $\mathbf{0}'$, bounded-$\Pi_2$ transfer from $\mathbf{0}'$ is **equivalent** to finite-USL end-extension `LSExt` below $\mathbf{0}''$ (**Theorem L**), with the $\Sigma_2$ formula `fTau` isolating the exact first undecided instance **$Q''$** (given $u, v < \mathbf{0}''$ with $u \vee v = \mathbf{0}''$, does there exist $b < \mathbf{0}''$ avoiding $\le u$, $\le v$, and cupping neither $u$ nor $v$ to $\mathbf{0}''$?).
- **Proposition T (`fMinimalNoSMC_inPi2`), Proposition E, & Proposition B (`sigma5_budget`):** Global $\Pi_2$ non-definability for all $\mathbf{d} > \mathbf{0}$ sits directly adjacent to **Yates' (1970) open question**; no $\Sigma_2$ class containing a nonzero degree has a nonzero least or greatest element (Proposition E); and `sigma5_budget` + `totality_inPi2_of_sigma1_graph` prove that bridge-free coding does not bypass Theorem 3.A / cone-rigidity (Theorem R) for $\Delta_5$.

---

## 4. Lean 4.36 Formalization & Honest Verification Boundary

The standalone core Lean 4.36 project has zero external dependencies and compiles cleanly via `lake build` (**22/22 jobs, 9 core modules + root, `13,486` LOC, `80/80` audited headline theorems, `0` errors, `0` warnings, `0` `sorry`, no custom `axiom` declarations** — `#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]`). All standalone Level 2–5 lower bounds and bridge obstructions (`LermanShoreKP`, `Level2And3`, `Level2Confinement`, `Sigma1Obstruction`, plus their `NonVacuity` models) now live in the standalone companion repository `turing-degrees-obstructions` (`6` modules, `7,077` LOC, `60/60` audited theorems). See [VERIFICATION_BOUNDARY.md](VERIFICATION_BOUNDARY.md) for the complete item-by-item separation of unconditionally Lean-checked theorems, parameterized reductions, and remaining paper-level proofs.
