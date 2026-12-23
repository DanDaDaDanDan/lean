# Lean 4 Formalizations (`DanDaDaDanDan/lean`)

A multi-problem repository of complete, unconditional, `sorry`-free Lean 4 formalizations of mathematical theorems and Erdős problems, built on a shared Lean 4 / Mathlib toolchain.

## Formalized Problems

| Problem | JSP ID | Library / Folder | Entry Point | Axioms | Mathematical Source |
| --- | --- | --- | --- | --- | --- |
| **Erdős Problem #338** (Restricted Order of Additive Bases) | `JSP-000280` | [`Erdos338/`](Erdos338/) | [`Erdos338/AuditBridge.lean`](Erdos338/AuditBridge.lean), [`Erdos338/Bounded.lean`](Erdos338/Bounded.lean) | `[propext, Classical.choice, Quot.sound]` | Chen–Yang–Zhao, `arXiv:2611.33191` (2026); HHP (2003); Kneser (1953) |
| **Erdős Problem #998** (Kesten's Bounded Remainder Theorem) | `JSP-000831` | [`Erdos998/`](Erdos998/) | [`Erdos998/Main.lean`](Erdos998/Main.lean) | `[propext, Classical.choice, Quot.sound]` | Hecke (1922); Ostrowski (1927, 1930); Kesten (1966); Furstenberg–Keynes–Shapiro (1973); Petersen (1973) |
| **Erdős Problem #143** (Part (i): Integer Dilation Approximation & GCD Graphs) | `JSP-000145` | [`Erdos143/`](Erdos143/) | [`Erdos143.lean`](Erdos143.lean) | `[propext, Classical.choice, Quot.sound]` | Koukoulopoulos–Lamzouri–Lichtman, `arXiv:2502.09539` (2025) |
| **Erdős Problem #293** (Minimal Excluded Denominator in $k$-Term Unit Fractions) | `JSP-000249` | [`Erdos293/`](Erdos293/) | [`Erdos293/Main.lean`](Erdos293/Main.lean) | `[propext, Classical.choice, Quot.sound]` | OpenAI (Sept 2026); Bloom–van Doorn (`hexagonmath.org/2610.00407v1`, Oct 2026); Erdős (1950); Takenouchi (1921) |
| **Erdős Problem #1040** (Infimal Lemniscate Area & Transfinite Diameter) | `JSP-000863` | [`Jsp0863/`](Jsp0863/) | [`Jsp0863.lean`](Jsp0863.lean) | `[propext, Classical.choice, Quot.sound]` | Tzachristas, `arXiv:2609.06050v1` (Sept 2026); Ghosh–Ramachandran (2026); Erdős–Herzog–Piranian (1958); Fekete (1923); Szegő (1924); Frostman (1935) |
| **Erdős Problem #65** (Reciprocal Sum of Cycle Lengths) | `JSP-000083` | [`Jsp0083/`](Jsp0083/) | [`Jsp0083.lean`](Jsp0083.lean) | `[propext, Classical.choice, Quot.sound]` | Liu–Montgomery, *J. Amer. Math. Soc.* **36** (2023), 1191–1234 (`arXiv:2010.15802`); Komlós–Szemerédi (1994, 1996) |

---

## Building & Reproducing

Toolchain: `leanprover/lean4:v4.33.1` (see [`lean-toolchain`](lean-toolchain)), Mathlib pinned in [`lake-manifest.json`](lake-manifest.json).

```bash
lake exe cache get
lake build
```

To build a single problem library:

```bash
lake build Erdos338
lake build Erdos998
lake build Erdos143
lake build Erdos293
lake build Jsp0863
lake build Jsp0083
```

---

## Problem Details

### `Erdos338` — Erdős Problem #338 (`JSP-000280`)

A complete, unconditional, `sorry`-free Lean 4.33.1 formalization of **Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao** (*"On a Problem of Erdős and Graham Related to Restricted Order"*, `arXiv:2611.33191`, 15 Nov 2026), settling the first question of **Erdős Problem #338** (`JSP-000280`), when the restricted order exists. `Erdos338/Bounded.lean` adds the second question and a criterion for the third. Core definitions (`HasOrder`, `HasRestrictedOrder`, `basisOrder`, `restrictedOrder`) in [`Erdos338/Defs.lean`](Erdos338/Defs.lean) are verbatim from DeepMind's `FormalConjectures/ErdosProblems/338.lean`.

- **Targets (`Erdos338.AuditBridge`)**: `Erdos338.erdos_338`, `Erdos338.erdos_338_main`, `Erdos338.erdos_338.variants.basis_after_finite_removal`, `Erdos338.erdos_338.variants.same_order_after_finite_removal`, `Erdos338.locallyComplete_implies_uniformlyLocallyComplete`, `Erdos338.erdos_338.variants.bateman`.
- **Prerequisites proved from first principles**: Hegyvári–Hennecart–Plagne (2003, Theorem 4) in `Erdos338/HHP.lean`; Kneser's Addition Theorem (1953, Statement IV) in `Erdos338/Kneser.lean`.
- **Second question, bound in terms of the order (`Erdos338.Bounded`, `Erdos338.UniformBound`)**: `Erdos338.erdos_338_bounded` and `Erdos338.erdos_338_restrictedOrder_le` give a function `f` such that every basis of order `h` with a finite restricted order has restricted order at most `f h`. The new step is `Erdos338.uniformlyLocallyComplete_of_order`, a version of Chen–Yang–Zhao's Theorem 3 with a constant depending only on `h`.
- **Third question, equality with the order (`Erdos338.Bounded`)**: `Erdos338.erdos_338_eq_order_iff` shows that a basis `A` of order `h ≥ 2` has restricted order `h` if and only if all but finitely many integers `a + a + s` (`a ∈ A`, `s` a sum of at most `h - 2` elements of `A`) are sums of at most `h` distinct elements of `A`. `Erdos338.erdos_338_eq_order_two_iff` is the case `h = 2`; `Erdos338.erdos_338_eq_order_one` is the case `h = 1`.
- **Written proof**: [`Erdos338/PROOF.md`](Erdos338/PROOF.md) gives the mathematics behind the second and third questions.
- **Scope note**: the third question asks for "necessary and sufficient conditions" without saying what form they should take. The criterion here is a proved equivalence that reduces the question to sums with one repeated term. It is not a condition on residues or density.
- **Priority note**: Rahim Iqbal announced an earlier Lean proof that the restricted order is bounded in terms of the order, and a characterization of equality for `h = 2` (December 2026, `JSP-000280` PR #5900). The proofs here were written without consulting that source code, and no priority over it is claimed.

### `Erdos998` — Erdős Problem #998 (`JSP-000831`)

A complete, unconditional, `sorry`-free clean-room Lean 4.33.1 formalization of **Harry Kesten's Bounded Remainder Theorem (1966)** (*Acta Arith.* 12, 193–212), combining Hecke (1922) / Ostrowski (1927, 1930) sufficiency with the Fourier-analytic / $L^2$-cohomological necessity proof of Furstenberg–Keynes–Shapiro (1973) and Petersen (1973) on `AddCircle (1 : ℝ)`.

- **Targets (`Erdos998.Main`)**:
  - `Erdos998.erdos_998_kesten`: for irrational `α` and `0 ≤ u < v ≤ 1`, `HasBoundedRemainder α u v ↔ ∃ k m : ℤ, v - u = (k : ℝ) * α + (m : ℝ)`.
  - `Erdos998.kesten_bounded_remainder_iff`: alias for `erdos_998_kesten`.
  - `Erdos998.erdos_998_kesten_le`: extension to all `0 ≤ u ≤ v ≤ 1`.
  - `Erdos998.hasBoundedRemainder_iff_eventually` and `Erdos998.countInIco_eq_Icc`: equivalence bridges.

### `Erdos143` — Erdős Problem #143, Part (i) (`JSP-000145`)

A complete, unconditional, `sorry`-free clean-room Lean 4.33.1 formalization of **Dimitris Koukoulopoulos, Youness Lamzouri, and Jared Duker Lichtman** (*"Erdős's integer dilation approximation problem and GCD graphs"*, `arXiv:2502.09539`, Feb 2025), establishing Theorem 1 and Part (i) of Erdős Problem #143. The `WellSeparatedSet` definition and `erdos_143.parts.i` signature match DeepMind's `FormalConjectures/ErdosProblems/143.lean` verbatim.

- **Targets (`Erdos143`)**:
  - `Erdos143.erdos_143_log_sum`: `(∑' α : ↑(A ∩ Set.Icc 1 x), 1 / α) / Real.log x → 0` as `x → ∞` (Theorem 1 of KLL25).
  - `Erdos143.erdos_143.parts.i`: `liminf (fun x => (A ∩ Set.Icc 1 x).ncard / x) atTop = 0`.
- **Module stack (10 modules)**: `Basic`, `AnalyticNT` (Chebyshev, Mertens, Halberstam–Richert), `Bipartite`, `Behrend`, `GCDGraphs`, `GCDStructure` (Koukoulopoulos–Maynard GCD-graph structure theorem), `OverlapBasic` (Weyl equidistribution & Haight's lemma), `OverlapRational` (CRT/Möbius sieve), `RationalProp`, and `Erdos143.lean` (Abel summation & second-moment assembly).
- **Scope note**: Covers Part (i) and Theorem 1 (`arXiv:2502.09539`). Part (ii) (`∑_{x ∈ A} 1 / (x log x) < ∞`) is not claimed here; see Mattia Apicella's independent October 2026 candidate disproof (`10.5281/zenodo.23676536`).

### `Erdos293` — Erdős Problem #293 (`JSP-000249`)

A complete, unconditional, `sorry`-free clean-room Lean 4.33.1 formalization of the doubly-exponential growth bounds $\log\log v(k) \asymp k$ for the minimal excluded denominator $v(k)$ in $k$-term unit-fraction representations of $1$, following the simplified exposition of **Thomas F. Bloom and Wouter van Doorn** (`hexagonmath.org/2610.00407v1`, Oct 2026) of **OpenAI's** September 2026 solution (replacing Vinogradov's 3-primes theorem with Selberg sieve + Schnirelmann addition).

- **Targets (`Erdos293.Main`)**:
  - `Erdos293.erdos_293_upper`, `Erdos293.erdos_293_lower`, `Erdos293.erdos_293` ($\log\log v(k) \asymp k$).
  - `Erdos293.short_egyptian`, `Erdos293.occurs_in_short_rep`, `Erdos293.exists_semipractical_params`.
- **Priority note**: OpenAI's September 25, 2026 release (`openai/math`) contains an earlier Lean formalization of `v(k)` (`EgyptianFractions.lean`); `Erdos293/` is an independent clean-room formalization of the Bloom–van Doorn exposition and does not claim priority over OpenAI's earlier formalization.

### `Jsp0863` — Erdős Problem #1040 (`JSP-000863`)

A complete, unconditional, `sorry`-free clean-room Lean 4.33.1 formalization of **Ioannis Tzachristas** (*"A solution to the Erdős Problem #1040"*, `arXiv:2609.06050v1`, 5 Sept 2026), resolving **Erdős Problem #1040** (Erdős–Herzog–Piranian, 1958) completely without regularity assumptions.

- **Targets (`Jsp0863.Main`, `Jsp0863.Defs`, `Jsp0863.PotentialTheory`)**:
  - `Jsp0863.erdos_1040_vanishing` (Corollary 7.3): For every closed infinite $F \subset \mathbb{C}$ with transfinite diameter $d(F) \ge 1$, the infimal unit-lemniscate area satisfies $\vartheta(F) = 0$.
  - `Jsp0863.infLemniscateArea_eq_zero_of_logCap_eq_one` (Theorem 1.1): $\vartheta(K) = 0$ for every compact $K \subset \mathbb{C}$ with $\operatorname{cap}(K) = 1$.
  - `Jsp0863.infLemniscateArea_eq_zero_of_one_lt_logCap` (Proposition 7.1): $\vartheta(K) = 0$ for every compact $K \subset \mathbb{C}$ with $\operatorname{cap}(K) > 1$.
  - `Jsp0863.infLemniscateArea_eq_zero_of_not_isBounded` (Proposition 7.2): $\vartheta(F) = 0$ for every unbounded $F \subset \mathbb{C}$.
  - `Jsp0863.erdos_1040_not_determined_by_transfiniteDiam`: Explicit compact infinite sets $F_1, F_2 \subset \mathbb{C}$ with $d(F_1) = d(F_2) = 0$ and $\vartheta(F_1) \neq \vartheta(F_2)$, disproving determination by transfinite diameter alone (Question 1).
  - `Jsp0863.transfiniteDiam_eq_logCap`: Fekete–Szegő identity $d(K) = \operatorname{cap}(K)$ for compact nonempty $K \subset \mathbb{C}$.
- **Module stack (11 files, 12,728 lines)**: `Defs`, `EnergyPositivity`, `Discretization`, `Corridor`, `PotentialTheory`, `Frostman`, `Harnack`, `Balayage`, `Realization`, `Main`, and top-level `Jsp0863.lean`.

### `Jsp0083` — Erdős Problem #65 (`JSP-000083`)

A complete, unconditional, `sorry`-free clean-room Lean 4.33.1 formalization of **Hong Liu and Richard Montgomery** (*"A solution to Erdős and Hajnal's odd cycle problem"*, *J. Amer. Math. Soc.* **36** (2023), 1191–1234, `arXiv:2010.15802`, Theorem 2.7 and Corollary 1.2), resolving **Erdős Problem #65** (`JSP-000083`, Part (i) and the sharp asymptotic constant $\frac{1}{2}\log k$). The `cycleLengths` definition and main theorem statements match DeepMind's `FormalConjectures/ErdosProblems/65.lean` verbatim.

- **Targets (`Jsp0083.Main`, `Jsp0083.ExpanderPaths`, `Jsp0083.Defs`)**:
  - `Jsp0083.erdos_65_liu_montgomery` (`erdos_65.variants.liu_montgomery`, Liu–Montgomery 2023 Corollary 1.2): For every $\varepsilon > 0$ and all sufficiently large $k$, every $n$-vertex simple graph $G$ with $kn$ edges satisfies $\sum_{a \in \mathcal{C}(G)} \frac{1}{a} \ge (\frac{1}{2} - \varepsilon)\log k$.
  - `Jsp0083.erdos_65_parts_i` (`erdos_65.parts.i`): There exists $c > 0$ such that for all sufficiently large $k$, every $n$-vertex graph with $kn$ edges satisfies $\sum_{a \in \mathcal{C}(G)} \frac{1}{a} \ge c \log k$.
  - `Jsp0083.liu_montgomery_expander_paths` (Theorem 2.7 / `mainthm`): Full sublinear-expander path-length machinery producing paths of every prescribed length in a wide interval between well-connected vertex sets.
- **Module stack (12 files, 14,499 lines)**: `Defs`, `BipartiteExpander`, `ExpanderCore`, `ExpanderConnect`, `ShortestCycle`, `LargeExpansions`, `FindExpansions`, `TwinPath`, `RobustAdjuster`, `ExpanderPaths`, `Main`, and top-level `Jsp0083.lean`.
- **Scope note**: Covers Part (i) and the sharp asymptotic lower bound $(\frac{1}{2} - o(1))\log k$ matching $K_{a,b}$ (Liu–Montgomery 2023, *JAMS*). The exact extremal question for all finite $k$ remains open for small $k$ (see Milojević–Montgomery–Pokrovskiy–Sudakov, `arXiv:2609.26401`, Sept 2026, for the large-$k$ exact $K_{k,n-k}$ refinement).

---

## Attribution

See [`ATTRIBUTION.md`](ATTRIBUTION.md) for full mathematical and formalization attribution. This repository claims **only** the clean-room Lean 4 formalizations by `@DanDaDaDanDan`; all underlying mathematical proofs are credited to their respective authors.
