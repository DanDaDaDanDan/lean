# Attribution

This repository contains clean-room Lean 4 formalizations authored by **`@DanDaDaDanDan`** (Daniel Vogel). Unless explicitly stated otherwise for a future problem, this repository claims **only the Lean 4 formalizations**, and credits all underlying mathematical proofs to their original authors.

---

## `Erdos338` — Erdős Problem #338 (`JSP-000280`)

### Mathematical Proof

The mathematical solution to Erdős Problem #338 (`JSP-000280`) and the Erdős–Graham problem on restricted order of additive bases is **entirely due to**:

- **Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao**, *"On a Problem of Erdős and Graham Related to Restricted Order"*, `arXiv:2611.33191` (15 November 2026).
  - Theorem 1 (`erdos_338.variants.basis_after_finite_removal`)
  - Theorem 2 (`erdos_338`, `erdos_338_local_to_global`)
  - Theorem 3 (`locallyComplete_implies_uniformlyLocallyComplete`)
  - Lemmas 3 & 4 (`lemma3_counting`, `lemma4_exists_ap_sdiff`)

### Classical Prerequisites Formalized in `Erdos338`

- **Norbert Hegyvári, François Hennecart, and Alain Plagne**, *"A proof of two Erdős' conjectures on restricted addition and further results"*, J. Reine Angew. Math. **560** (2003), 199–220 (Theorem 4 / Lemma 2 of Chen–Yang–Zhao, formalized in `Erdos338/HHP.lean`).
- **Martin Kneser**, *"Abschätzung der asymptotischen Dichte von Summenmengen"*, Math. Z. **58** (1953), 459–484 (Statement IV, pp. 468–480, formalized in `Erdos338/Kneser.lean`).
- **Paul T. Bateman** (classical counterexample for `h ≥ 3`, formalized in `Erdos338/AuditBridge.lean`).

### Problem Statement & Core Definitions

- Core definitions (`HasOrder`, `HasRestrictedOrder`, `basisOrder`, `restrictedOrder`) and target theorem signatures are adapted verbatim from **Google DeepMind's Formal Conjectures** (`FormalConjectures/ErdosProblems/338.lean`, Apache-2.0 License, Copyright 2026 The Formal Conjectures Authors).

### Lean 4 Formalization

- **`@DanDaDaDanDan`** — Clean-room Lean 4.33.1 formalization of `Erdos338` (all modules under `Erdos338/`). No claim is made to the underlying mathematical proof.
