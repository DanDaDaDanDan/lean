import Jsp0083.Defs
import Jsp0083.BipartiteExpander
import Jsp0083.ExpanderCore
import Jsp0083.ExpanderConnect
import Jsp0083.ShortestCycle
import Jsp0083.LargeExpansions
import Jsp0083.FindExpansions
import Jsp0083.TwinPath
import Jsp0083.RobustAdjuster
import Jsp0083.ExpanderPaths
import Jsp0083.Main

/-!
# JSP-000083: Erdős Problem #65 — Harmonic Sum of Cycle Lengths

Complete, unconditional, `sorry`-free Lean 4 formalization of the Liu–Montgomery (2023)
sublinear-expander cycle-spectrum theory (`arXiv:2010.15802`) and its resolution of
Erdős Problem #65 (`erdos_65.parts.i` and `erdos_65.variants.liu_montgomery`).

## Main Exported Results
- `Jsp0083.erdos_65_liu_montgomery`: `∀ ε > 0, ∀ᶠ k in atTop, ... → ∑ᶠ a ∈ cycleLengths G, 1 / a ≥ (1/2 - ε) * log k`
- `Jsp0083.erdos_65_parts_i`: `∃ c > 0, ∀ᶠ k in atTop, ... → ∑ᶠ a ∈ cycleLengths G, 1 / a ≥ c * log k`
- `Jsp0083.liu_montgomery_expander_paths`: Theorem 2.7 (`mainthm`) of Liu–Montgomery (2023)
- `Jsp0083.exists_sublinear_expander_subgraph` & `Jsp0083.exists_bipartite_expander_subgraph`
- `Jsp0083.finsum_cycleLengths_eq_harmonicCycleSum` & `Jsp0083.mem_cycleLengths_iff`
-/
