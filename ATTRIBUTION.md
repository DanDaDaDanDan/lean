# Attribution

This repository contains clean-room Lean 4 formalizations authored by **`@DanDaDaDanDan`** (Daniel Vogel). Unless explicitly stated otherwise for a future problem, this repository claims **only the Lean 4 formalizations**, and credits all underlying mathematical proofs to their original authors.

---

## `Erdos338` — Erdős Problem #338 (`JSP-000280`)

### Mathematical Proof
- **Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao**, *"On a Problem of Erdős and Graham Related to Restricted Order"*, `arXiv:2611.33191` (15 November 2026).
- Classical prerequisites formalized: **Norbert Hegyvári, François Hennecart, and Alain Plagne** (*J. Reine Angew. Math.* 560, 2003, 199–220); **Martin Kneser** (*Math. Z.* 58, 1953, 459–484); **Paul T. Bateman**.
- Core definitions and target theorem signatures adapted verbatim from **Google DeepMind's Formal Conjectures** (`FormalConjectures/ErdosProblems/338.lean`, Apache-2.0 License).

### Lean 4 Formalization
- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization (`Erdos338/`). No claim is made to the underlying mathematical proof.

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
