# Lean 4 Formalizations (`DanDaDaDanDan/lean`)

A multi-problem repository of complete, unconditional, `sorry`-free Lean 4 formalizations of mathematical theorems and Erdős problems, built on a shared Lean 4 / Mathlib toolchain.

## Formalized Problems

| Problem | JSP ID | Library / Folder | Entry / Bridge | Axioms | Mathematical Source |
| --- | --- | --- | --- | --- | --- |
| **Erdős Problem #338** (Restricted Order of Additive Bases) | `JSP-000280` | [`Erdos338/`](Erdos338/) | [`Erdos338/AuditBridge.lean`](Erdos338/AuditBridge.lean) | `[propext, Classical.choice, Quot.sound]` | Chen–Yang–Zhao, `arXiv:2611.33191` (2026); HHP (2003); Kneser (1953) |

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
```

---

## Problem Details

### `Erdos338` — Erdős Problem #338 (`JSP-000280`)

A complete, unconditional, `sorry`-free Lean 4.33.1 formalization of **Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao** (*"On a Problem of Erdős and Graham Related to Restricted Order"*, `arXiv:2611.33191`, 15 Nov 2026), resolving **Erdős Problem #338** (`JSP-000280`) and the Erdős–Graham problem on restricted order of additive bases.

All core definitions (`HasOrder`, `HasRestrictedOrder`, `basisOrder`, `restrictedOrder`) in [`Erdos338/Defs.lean`](Erdos338/Defs.lean) are verbatim from DeepMind's [`FormalConjectures/ErdosProblems/338.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/338.lean).

| Target (`Erdos338.AuditBridge`) | Paper Result | Statement Summary |
| --- | --- | --- |
| `Erdos338.erdos_338` / `Erdos338.erdos_338_main` | Theorem 2 | A basis `A ⊆ ℕ` has finite restricted order iff `A` is locally complete (`IsLocallyComplete A`) |
| `Erdos338.erdos_338.variants.basis_after_finite_removal` | Theorem 1 | If `A \ F` is a basis of finite order for every finite `F`, then `A` has finite restricted order |
| `Erdos338.erdos_338.variants.same_order_after_finite_removal` | Corollary of Theorem 1 | If every `A \ F` (for finite `F`) has the same finite basis order `h`, then `A` has finite restricted order |
| `Erdos338.locallyComplete_implies_uniformlyLocallyComplete` | Theorem 3 | Every locally complete set `A ⊆ ℕ` is uniformly locally complete modulo every `q ≥ 1` |
| `Erdos338.erdos_338.variants.bateman` | Bateman's counterexample | For `h ≥ 3`, `{1} ∪ {x > 0 : h ∣ x}` has exact basis order `h` and no finite restricted order |

#### Classical Prerequisites Proved From First Principles (0 `sorry`, 0 Custom Axioms)

- **`Erdos338/HHP.lean`**: Hegyvári–Hennecart–Plagne (2003, Theorem 4) — if `HasOrder A h`, then `lowerDens (restrictedSumSet A h) > 0` (`hhp_lowerDens_pos`).
- **`Erdos338/Kneser.lean`**: Full elementary formalization of **Martin Kneser's Addition Theorem (1953, Statement IV)** via `e`-transformations (Hilfssatz 3, Statement VII, Statement VIII, Hilfssatz 5, Hilfssatz 4, Statement VI, Compression V, Statement IV) and its supercritical arithmetic-progression corollary (`kneser_supercritical_ap`).

#### Module Structure

- `Erdos338/Defs.lean` — Verbatim Formal Conjectures definitions (`HasOrder`, `HasRestrictedOrder`, `basisOrder`, `restrictedOrder`) and local completeness / lower density helpers.
- `Erdos338/HHP.lean` — Proof of Hegyvári–Hennecart–Plagne (2003) Lemma 2.
- `Erdos338/Kneser.lean` — Proof of Kneser's Addition Theorem (1953, Statement IV) and `kneser_supercritical_ap`.
- `Erdos338/DisjointRep.lean` — Proofs of Lemma 3 (disjoint representation counting) and Lemma 4 (AP in `R_K(A \ F)`).
- `Erdos338/UniformLocal.lean` — Proof of Theorem 3 (`locallyComplete_implies_uniformlyLocallyComplete`).
- `Erdos338/Main.lean` — Proofs of Theorem 2 (`erdos_338_local_to_global`, `erdos_338`), Theorem 1 (`erdos_338_basis_after_finite_removal`), and Corollary (`erdos_338_same_order_after_finite_removal`).
- `Erdos338/AuditBridge.lean` — Verbatim Formal Conjectures theorem exports (`erdos_338.answer`, `erdos_338_main`, `erdos_338.variants.basis_after_finite_removal`, `erdos_338.variants.same_order_after_finite_removal`, `erdos_338.variants.bateman`).

#### Verify Axioms (`Erdos338`)

```bash
lake env lean --stdin <<'EOF'
import Erdos338.Main
import Erdos338.UniformLocal
import Erdos338.AuditBridge

#print axioms Erdos338.erdos_338
#print axioms Erdos338.erdos_338.variants.basis_after_finite_removal
#print axioms Erdos338.erdos_338.variants.same_order_after_finite_removal
#print axioms Erdos338.locallyComplete_implies_uniformlyLocallyComplete
#print axioms Erdos338.erdos_338.variants.bateman
EOF
```

All theorems depend strictly on the three standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

---

## Attribution

See [`ATTRIBUTION.md`](ATTRIBUTION.md) for full mathematical and formalization attribution. This repository claims **only** the clean-room Lean 4 formalizations by `@DanDaDaDanDan`; all underlying mathematical proofs are credited to their respective authors.
