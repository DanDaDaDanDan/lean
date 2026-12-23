# Attribution

This repository contains clean-room Lean 4 formalizations authored by **`@DanDaDaDanDan`** (Daniel Vogel). Unless explicitly stated otherwise for a future problem, this repository claims **only the Lean 4 formalizations**, and credits all underlying mathematical proofs to their original authors.

---

## `Erdos338` — Erdős Problem #338 (`JSP-000280`)

### Mathematical Proof
- **Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao**, *"On a Problem of Erdős and Graham Related to Restricted Order"*, `arXiv:2611.33191` (15 November 2026).
- Classical prerequisites formalized: **Norbert Hegyvári, François Hennecart, and Alain Plagne** (*J. Reine Angew. Math.* 560, 2003, 199–220); **Martin Kneser** (*Math. Z.* 58, 1953, 459–484); **Paul T. Bateman**.
- Core definitions and target theorem signatures adapted verbatim from **Google DeepMind's Formal Conjectures** (`FormalConjectures/ErdosProblems/338.lean`, Apache-2.0 License).

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization (`Erdos338/`). No claim is made to the underlying proof of Chen, Yang and Zhao.
- `Erdos338/UniformBound.lean` and `Erdos338/Bounded.lean` (the bound in terms of the order, and the criterion for equality) go beyond the Chen–Yang–Zhao paper. Their proofs were developed for this repository with AI assistance (Claude). **Rahim Iqbal** announced an earlier Lean proof of the bound and of the `h = 2` equality criterion (December 2026); that source code was not consulted, and no priority over it is claimed.

---

## `Erdos998` — Erdős Problem #998 (`JSP-000831`)

### Mathematical Proof
- **Erich Hecke**, *"Über analytische Funktionen und die Verteilung von Zahlen mod. eins"*, *Abh. Math. Sem. Univ. Hamburg* **1** (1922), 54–76 (sufficiency).
- **Alexander Ostrowski**, *"Mathematische Miszellen. IX & XVI"*, *Jber. Deutsch. Math.-Verein.* (1927, 1930) (sufficiency).
- **Harry Kesten**, *"On a conjecture of Erdős and Szüsz related to uniform distribution mod 1"*, *Acta Arith.* **12** (1966/67), 193–212 (necessity / full characterization).
- **Hillel Furstenberg, Harvey B. Keynes, and Leonard Shapiro**, *"Prime flows in topological dynamics"*, *Israel J. Math.* **14** (1973), 26–38; and **Karl Petersen**, *"On a series of cosecants related to a problem in ergodic theory"*, *Compositio Math.* **26** (1973), 313–317 (ergodic / Fourier-analytic proof method formalized here).

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization (`Erdos998/`). Written from scratch against Mathlib without copying any third-party Lean proof. No claim is made to the underlying mathematical proof.

---

## `Erdos143` — Erdős Problem #143, Part (i) (`JSP-000145`)

### Mathematical Proof
- **Dimitris Koukoulopoulos, Youness Lamzouri, and Jared Duker Lichtman**, *"Erdős's integer dilation approximation problem and GCD graphs"*, `arXiv:2502.09539` (February 2025) — Theorem 1 and Part (i) (`erdos_143_log_sum` and `erdos_143.parts.i`), building on the GCD-graph structure method of **Dimitris Koukoulopoulos and James Maynard** (*Ann. of Math.* 2020) and classical theorems of **Felix Behrend** (1935), **Erdős–Sárközy–Szemerédi**, **Hermann Weyl**, and **J. A. Haight**.
- Core definition `WellSeparatedSet` and target theorem signature `erdos_143.parts.i` adapted verbatim from **Google DeepMind's Formal Conjectures** (`FormalConjectures/ErdosProblems/143.lean`, Apache-2.0 License).
- Note on Part (ii): **Mattia Apicella** posted an independent October 2026 candidate disproof and Lean 4 formalization of Part (ii) (`10.5281/zenodo.23676536`). No code from that repository was used or consulted.

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization of KLL25 / Part (i) (`Erdos143.lean`, `Erdos143/`). No claim is made to the underlying mathematical proof.

---

## `Erdos293` — Erdős Problem #293 (`JSP-000249`)

### Mathematical Proof
- **OpenAI**, *"Short Egyptian fractions"* (OpenAI Math Release preprint, September 25, 2026) — original solution and Lean 4 formalization of the doubly-exponential lower bound for $v(k)$ (`openai/math`).
- **Thomas F. Bloom and Wouter van Doorn**, *"Optimal bounds for the length and number of unit fraction representations"*, `hexagonmath.org/2610.00407v1` (October 2026) — simplified human exposition followed in `Erdos293/`.
- Classical results formalized: **Paul Erdős** (1950) / folklore upper bound; **Tanzo Takenouchi** (1921); **Wouter van Doorn and Quanyu Tang** (`arXiv:2512.22083`, monotonicity Lemma 2.1); **Derrick Hart and Alex Iosevich** (sum-product incidence estimate).

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Independent clean-room Lean 4.33.1 formalization of the Bloom–van Doorn exposition (`Erdos293.lean`, `Erdos293/`). Earlier Lean formalization priority for `v(k)` belongs to OpenAI (`openai/math`, September 25, 2026). No claim is made to the underlying mathematical proof or to priority over OpenAI's earlier formalization.

---

## `Jsp0863` — Erdős Problem #1040 (`JSP-000863`)

### Mathematical Proof
- **Ioannis Tzachristas**, *"A solution to the Erdős Problem #1040"*, `arXiv:2609.06050v1` (5 September 2026) — unconditional proof of Theorem 1.1 ($\vartheta(K) = 0$ for arbitrary compact $K \subset \mathbb{C}$ with $\operatorname{cap}(K) = 1$) and Corollary 7.3 (complete vanishing for all closed infinite $F \subset \mathbb{C}$ with transfinite diameter $\ge 1$).
- **Subhajit Ghosh and Koushik Ramachandran** (2026) — capacity-greater-than-one vanishing theorem and non-determination counterexamples at capacities in $(0, 1)$; **Manjunath Krishnapur, Erik Lundberg, and Koushik Ramachandran** (2025) — smooth-boundary capacity-one case; **Feng et al.** (2026) — counterexample to determination by capacity alone.
- Classical foundations formalized from first principles: **Paul Erdős, Fritz Herzog, and George Piranian** (*J. Analyse Math.* **6**, 1958, 125–148, Problem 4); **Michael Fekete** (1923) and **Gábor Szegő** (1924) (transfinite diameter equals logarithmic capacity); **Otto Frostman** (1935) (equilibrium measure and Frostman's theorem); classical Harnack inequality and balayage of exterior harmonic measures.

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization (`Jsp0863.lean`, `Jsp0863/`). Written from scratch against Mathlib without copying any third-party Lean proof. No claim is made to the underlying mathematical proof.

---

## `Jsp0083` — Erdős Problem #65 (`JSP-000083`)

### Mathematical Proof
- **Hong Liu and Richard Montgomery**, *"A solution to Erdős and Hajnal's odd cycle problem"*, *Journal of the American Mathematical Society* **36** (2023), 1191–1234 (`arXiv:2010.15802`, Theorem 2.7 and Corollary 1.2) — proves both Part (i) ($\sum_{a \in \mathcal{C}(G)} 1/a \ge c \log k$) and the asymptotically sharp constant $(\frac{1}{2} - o(1))\log k$ matching complete bipartite graphs $K_{a,b}$.
- Classical foundations formalized from first principles: **János Komlós and Endre Szemerédi** (1994, 1996) sublinear expander subgraph extraction; **Paul Erdős and András Hajnal** (1974) problem formulation.
- Core `cycleLengths` definition and main theorem signatures (`erdos_65_parts_i`, `erdos_65_liu_montgomery`) adapted verbatim from **Google DeepMind's Formal Conjectures** (`FormalConjectures/ErdosProblems/65.lean`, Apache-2.0 License).

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization (`Jsp0083.lean`, `Jsp0083/`). Written from scratch against Mathlib without copying any third-party Lean proof. No claim is made to the underlying mathematical proof.
