import Mathlib

/-!
# Core Definitions for Erdős Problem #338 (JSP-000280)

Matches the definitions of `FormalConjectures.ErdosProblems.338` verbatim
(Apache-2.0) and introduces the notation from Chen–Yang–Zhao
(`arXiv:2611.33191`, November 2026).
-/

namespace Erdos338

open Filter
open scoped BigOperators

/-- `HasOrder A h` means that every sufficiently large natural number is a sum of at most
`h` elements of `A`, with repetition allowed. -/
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

/-- `HasRestrictedOrder A t` means that every sufficiently large natural number is a sum of
at most `t` distinct elements of `A`. -/
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

/-- The ordinary order of `A`. -/
noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

/-- The restricted order of `A`. -/
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

/-- `S_j(A)`: integers expressible as a sum of at most `j` elements of `A` (with repetition). -/
def sumSetAtMost (A : Set ℕ) (j : ℕ) : Set ℕ :=
  {n | ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ j ∧ S.sum = n}

/-- `R_j(A)`: integers expressible as a sum of at most `j` distinct elements of `A`. -/
def restrictedSumSet (A : Set ℕ) (j : ℕ) : Set ℕ :=
  {n | ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ j ∧ ∑ x ∈ S, x = n}

/-- `Σ(A)`: all finite subset sums of `A`. -/
def subsetSums (A : Set ℕ) : Set ℕ :=
  {n | ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ ∑ x ∈ S, x = n}

/-- `A` is complete modulo `q` if every residue class mod `q` is hit by `Σ(A)`. -/
def IsCompleteMod (A : Set ℕ) (q : ℕ) : Prop :=
  ∀ r : ℕ, r < q → ∃ n ∈ subsetSums A, n % q = r

/-- `A` is locally complete if it is complete modulo `q` for every `q ≥ 1`. -/
def IsLocallyComplete (A : Set ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → IsCompleteMod A q

/-- `A` is uniformly locally complete if a single bound `H` works for every modulus `q ≥ 1`. -/
def IsUniformlyLocallyComplete (A : Set ℕ) : Prop :=
  ∃ H : ℕ, ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ, r < q → ∃ n ∈ restrictedSumSet A H, n % q = r

/-- Counting function `|X ∩ [1, N]|`. -/
noncomputable def countPos (X : Set ℕ) (N : ℕ) : ℕ :=
  by classical exact ((Finset.Icc 1 N).filter (· ∈ X)).card

/-- Counting function `|X ∩ [0, N]|`. -/
noncomputable def countZero (X : Set ℕ) (N : ℕ) : ℕ :=
  by classical exact ((Finset.range (N + 1)).filter (· ∈ X)).card

/-- Lower asymptotic density `liminf_{N → ∞} |X ∩ [1, N]| / N` as a real number in `[0, 1]`. -/
noncomputable def lowerDens (X : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ (countPos X N : ℝ) / (N : ℝ)) atTop

end Erdos338
