import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Core Definitions for Erdős Problem #1040 (JSP-000863)

Defines unit polynomial lemniscates, the infimal lemniscate area `ϑ(F)`,
transfinite diameter `transfiniteDiam(F)`, logarithmic potentials and energy,
logarithmic capacity `logCap(K)`, and the polynomial hull `polyHull(K)` /
unbounded exterior domain `extDomain(K)`.

Also proves the basic topological properties of `polyHull(K)` and `extDomain(K)`,
and Proposition 7.2 (the unbounded case `¬ IsBounded F → ϑ(F) = 0`).
-/

open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter

namespace Jsp0863

/-! ## Lemniscates and infimal area -/

/-- The open unit lemniscate of the monic polynomial `∏ j, (z - roots j)`. -/
def lemniscate {n : ℕ} (roots : Fin n → ℂ) : Set ℂ :=
  {w : ℂ | ‖∏ j : Fin n, (w - roots j)‖ < 1}

lemma isOpen_lemniscate {n : ℕ} (roots : Fin n → ℂ) : IsOpen (lemniscate roots) := by
  have hcont : Continuous (fun w : ℂ => ‖∏ j : Fin n, (w - roots j)‖) := by
    fun_prop
  exact isOpen_lt hcont continuous_const

lemma measurableSet_lemniscate {n : ℕ} (roots : Fin n → ℂ) : MeasurableSet (lemniscate roots) :=
  (isOpen_lemniscate roots).measurableSet

/-- The infimum `ϑ(F)` of planar Lebesgue areas of unit lemniscates of monic polynomials
of degree `n ≥ 1` with all zeros in `F` (repetitions allowed). -/
noncomputable def infLemniscateArea (F : Set ℂ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 0 < n) (roots : Fin n → ℂ) (_ : ∀ j, roots j ∈ F), volume (lemniscate roots)

lemma infLemniscateArea_le {F : Set ℂ} {n : ℕ} (hn : 0 < n) (roots : Fin n → ℂ)
    (hroots : ∀ j, roots j ∈ F) :
    infLemniscateArea F ≤ volume (lemniscate roots) := by
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le roots (iInf_le _ hroots)))

lemma infLemniscateArea_mono {F₁ F₂ : Set ℂ} (h : F₁ ⊆ F₂) :
    infLemniscateArea F₂ ≤ infLemniscateArea F₁ := by
  refine le_iInf fun n => le_iInf fun hn => le_iInf fun roots => le_iInf fun hroots => ?_
  exact infLemniscateArea_le hn roots (fun j => h (hroots j))

lemma infLemniscateArea_eq_zero_iff (F : Set ℂ) :
    infLemniscateArea F = 0 ↔
      ∀ a : ℝ, 0 < a →
        ∃ (n : ℕ) (_ : 0 < n) (roots : Fin n → ℂ),
          (∀ j, roots j ∈ F) ∧ volume (lemniscate roots) < ENNReal.ofReal a := by
  constructor
  · intro h0 a ha
    have hlt : infLemniscateArea F < ENNReal.ofReal a := by
      rw [h0]; exact ENNReal.ofReal_pos.mpr ha
    simp only [infLemniscateArea, iInf_lt_iff] at hlt
    rcases hlt with ⟨n, hn, roots, hroots, hvol⟩
    exact ⟨n, hn, roots, hroots, hvol⟩
  · intro h
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    rcases h (ε : ℝ) (NNReal.coe_pos.mpr hε) with ⟨n, hn, roots, hroots, hvol⟩
    refine (infLemniscateArea_le hn roots hroots).trans ?_
    rw [ENNReal.ofReal_coe_nnreal] at hvol
    exact hvol.le

/-! ## Transfinite diameter -/

/-- The pairwise distance product `∏_{i < j} ‖z i - z j‖`. -/
noncomputable def vandermondeProd {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖z i - z j‖

lemma vandermondeProd_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ vandermondeProd z := by
  unfold vandermondeProd
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

/-- The `n`-th diameter `d_n(K)` for `n ≥ 2`. -/
noncomputable def nthDiam (K : Set ℂ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ z : Fin n → ℂ, (∀ j, z j ∈ K) ∧
    r = (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))}

/-- The transfinite diameter of a compact set `K ⊂ ℂ`: `inf_{n ≥ 2} d_n(K)`. -/
noncomputable def compactTransfiniteDiam (K : Set ℂ) : ℝ :=
  ⨅ k : ℕ, nthDiam K (k + 2)

/-- The transfinite diameter of an arbitrary set `F ⊂ ℂ`:
supremum of `compactTransfiniteDiam K` over nonempty compact subsets `K ⊆ F`. -/
noncomputable def transfiniteDiam (F : Set ℂ) : ℝ :=
  sSup {r : ℝ | ∃ K : Set ℂ, K ⊆ F ∧ IsCompact K ∧ K.Nonempty ∧ r = compactTransfiniteDiam K}

lemma nthDiam_nonneg {K : Set ℂ} (hK : K.Nonempty) (n : ℕ) : 0 ≤ nthDiam K n := by
  rcases hK with ⟨z₀, hz₀⟩
  by_cases hbdd : BddAbove {r : ℝ | ∃ z : Fin n → ℂ, (∀ j, z j ∈ K) ∧
      r = (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))}
  · refine le_csSup_of_le hbdd ⟨fun _ => z₀, fun _ => hz₀, rfl⟩ ?_
    exact Real.rpow_nonneg (vandermondeProd_nonneg _) _
  · rw [nthDiam, Real.sSup_of_not_bddAbove hbdd]

lemma nthDiam_bddAbove {K : Set ℂ} (hK : Bornology.IsBounded K) (n : ℕ) :
    BddAbove {r : ℝ | ∃ z : Fin n → ℂ, (∀ j, z j ∈ K) ∧
      r = (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))} := by
  rcases hK.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  let M : ℝ := 2 * max R 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right R (1 : ℝ)]
  refine ⟨M ^ (n * n), ?_⟩
  rintro r ⟨z, hz, rfl⟩
  have hvp : vandermondeProd z ≤ M ^ (n * n) := by
    have h1 : ∀ i j : Fin n, ‖z i - z j‖ ≤ M := by
      intro i j
      have hi : ‖z i‖ ≤ R := by simpa using hR (hz i)
      have hj : ‖z j‖ ≤ R := by simpa using hR (hz j)
      calc ‖z i - z j‖ ≤ ‖z i‖ + ‖z j‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hi hj
        _ ≤ max R 1 + max R 1 := add_le_add (le_max_left _ _) (le_max_left _ _)
        _ = M := by dsimp [M]; ring
    calc vandermondeProd z
        = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖z i - z j‖ := rfl
      _ ≤ ∏ _i : Fin n, ∏ _j ∈ Finset.univ.filter (fun j : Fin n => _i < j), M := by
          refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
          intro i _
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => h1 i j)
      _ ≤ ∏ _i : Fin n, M ^ n := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
          rw [Finset.prod_const]
          have hcard : (Finset.univ.filter (fun j : Fin n => i < j)).card ≤ n := by
            calc (Finset.univ.filter (fun j : Fin n => i < j)).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Fintype.card_fin n
          exact pow_le_pow_right₀ hM1 hcard
      _ = M ^ (n * n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hexp_le : (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    by_cases hn : n ≤ 1
    · interval_cases n <;> norm_num
    · push Not at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      rw [div_le_one (by linarith)]
      exact hden
  have hexp_nn : 0 ≤ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    by_cases hn : n ≤ 1
    · interval_cases n <;> norm_num
    · push Not at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      exact div_nonneg (by norm_num) hden.le
  calc (vandermondeProd z) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
      ≤ (M ^ (n * n)) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
        Real.rpow_le_rpow (vandermondeProd_nonneg z) hvp hexp_nn
    _ ≤ (M ^ (n * n)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hM1) hexp_le
    _ = M ^ (n * n) := Real.rpow_one _

lemma nthDiam_mono {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : Bornology.IsBounded K₂) (n : ℕ) :
    nthDiam K₁ n ≤ nthDiam K₂ n := by
  refine csSup_le ?_ ?_
  · rcases hK₁ with ⟨z₀, hz₀⟩
    exact ⟨_, fun _ => z₀, fun _ => hz₀, rfl⟩
  · rintro r ⟨z, hz, rfl⟩
    exact le_csSup (nthDiam_bddAbove hK₂ n) ⟨z, fun j => h (hz j), rfl⟩

lemma compactTransfiniteDiam_nonneg {K : Set ℂ} (hK : K.Nonempty) :
    0 ≤ compactTransfiniteDiam K := by
  unfold compactTransfiniteDiam
  exact Real.iInf_nonneg fun k => nthDiam_nonneg hK (k + 2)

lemma compactTransfiniteDiam_le_nthDiam {K : Set ℂ} (hK : K.Nonempty) {n : ℕ} (hn : 2 ≤ n) :
    compactTransfiniteDiam K ≤ nthDiam K n := by
  unfold compactTransfiniteDiam
  have hbdd : BddBelow (Set.range fun k : ℕ => nthDiam K (k + 2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact nthDiam_nonneg hK (k + 2)
  have hidx : (n - 2) + 2 = n := by omega
  have h := ciInf_le hbdd (n - 2)
  rwa [hidx] at h

lemma compactTransfiniteDiam_mono {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : Bornology.IsBounded K₂) :
    compactTransfiniteDiam K₁ ≤ compactTransfiniteDiam K₂ := by
  unfold compactTransfiniteDiam
  refine le_ciInf fun k => ?_
  exact le_trans (compactTransfiniteDiam_le_nthDiam hK₁ (by omega : 2 ≤ k + 2))
    (nthDiam_mono h hK₁ hK₂ (k + 2))

lemma transfiniteDiam_eq_compactTransfiniteDiam {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    transfiniteDiam K = compactTransfiniteDiam K := by
  unfold transfiniteDiam
  apply le_antisymm
  · refine csSup_le ⟨compactTransfiniteDiam K, K, Subset.rfl, hK, hne, rfl⟩ ?_
    rintro r ⟨K', hK'K, _, hK'ne, rfl⟩
    exact compactTransfiniteDiam_mono hK'K hK'ne hK.isBounded
  · refine le_csSup ?_ ⟨K, Subset.rfl, hK, hne, rfl⟩
    refine ⟨compactTransfiniteDiam K, ?_⟩
    rintro r ⟨K', hK'K, _, hK'ne, rfl⟩
    exact compactTransfiniteDiam_mono hK'K hK'ne hK.isBounded

/-! ## Logarithmic potential, energy, and capacity -/

/-- The positive-log logarithmic potential `U_μ(z) = ∫ log ‖z - t‖ dμ(t)`. -/
noncomputable def logPotential (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ t : ℂ, Real.log ‖z - t‖ ∂μ

/-- Positive part of `-log ‖z - t‖`, equal to `⊤` on the diagonal `z = t`. -/
noncomputable def logInvPosENN (z t : ℂ) : ℝ≥0∞ :=
  if z = t then ⊤ else ENNReal.ofReal (max 0 (-Real.log ‖z - t‖))

/-- Positive part of `log ‖z - t‖`. -/
noncomputable def logPosENN (z t : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (max 0 (Real.log ‖z - t‖))

/-- Shifted nonnegative logarithmic kernel `log D - log ‖z - t‖`, equal to `⊤` at `z = t`. -/
noncomputable def logKernelENN (D : ℝ) (z t : ℂ) : ℝ≥0∞ :=
  if z = t then ⊤ else ENNReal.ofReal (Real.log D - Real.log ‖z - t‖)

/-- Continuous truncated shifted kernel `min (log D - log ‖z - t‖) L`. -/
noncomputable def logKernelTrunc (D L : ℝ) (z t : ℂ) : ℝ :=
  if z = t then L else min (Real.log D - Real.log ‖z - t‖) L

lemma measurable_logInvPosENN : Measurable (fun p : ℂ × ℂ => logInvPosENN p.1 p.2) := by
  unfold logInvPosENN
  refine Measurable.ite (isClosed_diagonal.measurableSet) measurable_const ?_
  fun_prop

lemma measurable_logPosENN : Measurable (fun p : ℂ × ℂ => logPosENN p.1 p.2) := by
  unfold logPosENN
  fun_prop

lemma measurable_logKernelENN (D : ℝ) : Measurable (fun p : ℂ × ℂ => logKernelENN D p.1 p.2) := by
  unfold logKernelENN
  refine Measurable.ite (isClosed_diagonal.measurableSet) measurable_const ?_
  fun_prop

lemma continuous_logKernelTrunc (D L : ℝ) (hD : 0 < D) :
    Continuous (fun p : ℂ × ℂ => logKernelTrunc D L p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, t₀⟩
  by_cases hzt : z₀ = t₀
  · subst hzt
    have hδ : 0 < D * Real.exp (-L) := by positivity
    have hball : ∀ p : ℂ × ℂ, ‖p.1 - p.2‖ < D * Real.exp (-L) →
        logKernelTrunc D L p.1 p.2 = L := by
      intro p hp
      unfold logKernelTrunc
      split_ifs with heq
      · rfl
      · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have hlog : Real.log ‖p.1 - p.2‖ < Real.log D - L := by
          have := Real.log_lt_log hpos hp
          rwa [Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
        exact min_eq_right (by linarith)
    have hmem : {p : ℂ × ℂ | ‖p.1 - p.2‖ < D * Real.exp (-L)} ∈ 𝓝 (z₀, z₀) := by
      refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
      simpa using hδ
    exact continuousAt_const.congr (Filter.eventually_of_mem hmem fun p hp => (hball p hp).symm)
  · have hmem : {p : ℂ × ℂ | p.1 ≠ p.2} ∈ 𝓝 (z₀, t₀) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzt
    have hcont : ContinuousAt (fun p : ℂ × ℂ => min (Real.log D - Real.log ‖p.1 - p.2‖) L)
        (z₀, t₀) := by
      have hne : ‖z₀ - t₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzt)
      have hnorm : ContinuousAt (fun p : ℂ × ℂ => ‖p.1 - p.2‖) (z₀, t₀) := by fun_prop
      have h1 : ContinuousAt (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (z₀, t₀) :=
        ContinuousAt.comp (g := Real.log) (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖)
          (Real.continuousAt_log hne) hnorm
      exact (continuousAt_const.sub h1).min continuousAt_const
    refine hcont.congr (Filter.eventually_of_mem hmem fun p hp => ?_)
    have hp' : p.1 ≠ p.2 := hp
    simp [logKernelTrunc, hp']

/-- Logarithmic energy `I(μ) = ∬ (-log ‖z - t‖) dμ(z) dμ(t)` in `EReal`. -/
noncomputable def logEnergy (μ : Measure ℂ) : EReal :=
  ((∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ.prod μ) : ℝ≥0∞) : EReal) -
    ((∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μ.prod μ) : ℝ≥0∞) : EReal)

/-- Mutual logarithmic energy `I(μ, ν) = ∬ (-log ‖z - t‖) dμ(z) dν(t)` in `EReal`. -/
noncomputable def mutualLogEnergy (μ ν : Measure ℂ) : EReal :=
  ((∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ.prod ν) : ℝ≥0∞) : EReal) -
    ((∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μ.prod ν) : ℝ≥0∞) : EReal)

/-- Pushforward of a `ProbabilityMeasure K` to `ℂ`. -/
noncomputable def toComplexMeasure {K : Set ℂ} (μ : ProbabilityMeasure K) : Measure ℂ :=
  μ.toMeasure.map ((↑) : K → ℂ)

instance isProbabilityMeasure_toComplexMeasure {K : Set ℂ} (μ : ProbabilityMeasure K) :
    IsProbabilityMeasure (toComplexMeasure μ) := by
  unfold toComplexMeasure
  exact Measure.isProbabilityMeasure_map continuous_subtype_val.aemeasurable

/-- Robin's constant `V(K) = inf_{μ ∈ P(K)} I(μ)`. -/
noncomputable def robinConst (K : Set ℂ) : EReal :=
  ⨅ (μ : ProbabilityMeasure K), logEnergy (toComplexMeasure μ)

/-- Logarithmic capacity `cap(K) = exp (-V(K))`, or `0` if `K` is empty or polar. -/
noncomputable def logCap (K : Set ℂ) : ℝ :=
  if K.Nonempty ∧ robinConst K ≠ ⊤ ∧ robinConst K ≠ ⊥ then
    Real.exp (-(robinConst K).toReal)
  else 0

lemma logCap_nonneg (K : Set ℂ) : 0 ≤ logCap K := by
  unfold logCap
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-! ## Polynomial hull and exterior domain -/

/-- The unbounded exterior domain `Ω(K)`: the union of all unbounded connected components of `Kᶜ`.
For bounded `K`, this is the unique unbounded connected component of `Kᶜ`. -/
def extDomain (K : Set ℂ) : Set ℂ :=
  {z ∈ Kᶜ | ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)}

/-- The polynomial hull `H = K̂ = ℂ \ Ω(K)`. -/
def polyHull (K : Set ℂ) : Set ℂ :=
  (extDomain K)ᶜ

lemma subset_polyHull (K : Set ℂ) : K ⊆ polyHull K := by
  intro z hz hmem
  exact hmem.1 hz

private lemma norm_ofReal_add_one {x : ℝ} (hx : 0 ≤ x) : ‖((x + 1 : ℝ) : ℂ)‖ = x + 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

lemma isConnected_compl_closedBall (R : ℝ) :
    IsConnected {z : ℂ | R < ‖z‖} := by
  by_cases hR : R < 0
  · have : {z : ℂ | R < ‖z‖} = Set.univ := by
      ext z; simp [lt_of_lt_of_le hR (norm_nonneg z)]
    rw [this]; exact isConnected_univ
  · push Not at hR
    have hR1 : R < ‖((R + 1 : ℝ) : ℂ)‖ := by rw [norm_ofReal_add_one hR]; linarith
    have hne : ({z : ℂ | R < ‖z‖}).Nonempty := ⟨((R + 1 : ℝ) : ℂ), hR1⟩
    refine ⟨hne, ?_⟩
    have hpath : IsPathConnected {z : ℂ | R < ‖z‖} := by
      refine ⟨((R + 1 : ℝ) : ℂ), hR1, fun z hz => ?_⟩
      set M := max (R + 1) ‖z‖
      have hM : R < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hM0 : 0 < M := lt_of_le_of_lt hR hM
      have h1 : JoinedIn {w : ℂ | R < ‖w‖} ((R + 1 : ℝ) : ℂ) (M : ℂ) := by
        refine ⟨{
          toFun := fun t => (((1 - (t : ℝ)) * (R + 1) + (t : ℝ) * M : ℝ) : ℂ)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => ?_⟩
        change R < ‖(((1 - (t : ℝ)) * (R + 1) + (t : ℝ) * M : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_eq_abs]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hval : R < (1 - (t : ℝ)) * (R + 1) + (t : ℝ) * M := by
          have : R + 1 ≤ M := le_max_left _ _
          nlinarith
        rw [abs_of_pos (lt_of_le_of_lt hR hval)]
        exact hval
      have h2 : JoinedIn {w : ℂ | R < ‖w‖} (M : ℂ) (M * Complex.exp (Complex.arg z * Complex.I)) := by
        refine ⟨{
          toFun := fun t => (M : ℂ) * Complex.exp (((t : ℝ) * Complex.arg z : ℝ) * Complex.I)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => ?_⟩
        change R < ‖(M : ℂ) * Complex.exp (((t : ℝ) * Complex.arg z : ℝ) * Complex.I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hM
      have h3 : JoinedIn {w : ℂ | R < ‖w‖} (M * Complex.exp (Complex.arg z * Complex.I)) z := by
        have hz_polar : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
          Complex.norm_mul_exp_arg_mul_I z
        refine ⟨{
          toFun := fun t => (((1 - (t : ℝ)) * M + (t : ℝ) * ‖z‖ : ℝ) : ℂ) *
            Complex.exp (Complex.arg z * Complex.I)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp [hz_polar]
        }, fun t => ?_⟩
        change R < ‖(((1 - (t : ℝ)) * M + (t : ℝ) * ‖z‖ : ℝ) : ℂ) *
          Complex.exp (Complex.arg z * Complex.I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hval : R < (1 - (t : ℝ)) * M + (t : ℝ) * ‖z‖ := by
          have hMz : ‖z‖ ≤ M := le_max_right _ _
          have hz_gt : R < ‖z‖ := hz
          nlinarith
        rw [abs_of_pos (lt_of_le_of_lt hR hval)]
        exact hval
      exact (h1.trans h2).trans h3
    exact hpath.isConnected.isPreconnected

lemma extDomain_eq_connectedComponentIn {K : Set ℂ} {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R)
    {w₀ : ℂ} (hw₀ : R < ‖w₀‖) :
    extDomain K = connectedComponentIn Kᶜ w₀ := by
  have hsub : {z : ℂ | R < ‖z‖} ⊆ Kᶜ := by
    intro z hz hK
    have hle : ‖z‖ ≤ R := by simpa using hKR hK
    have hgt : R < ‖z‖ := hz
    linarith
  have hw₀_mem : w₀ ∈ Kᶜ := hsub hw₀
  have hcomp_sub : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn Kᶜ w₀ :=
    (isConnected_compl_closedBall R).isPreconnected.subset_connectedComponentIn hw₀ hsub
  have hunbdd_w₀ : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ w₀) := by
    intro hbdd
    rcases hbdd.subset_closedBall (0 : ℂ) with ⟨M, hM⟩
    set S := max (max R M) 0
    have hS0 : 0 ≤ S := le_max_right _ _
    have hSR : R ≤ S := le_trans (le_max_left R M) (le_max_left _ _)
    have hSM : M ≤ S := le_trans (le_max_right R M) (le_max_left _ _)
    have hpt : ((S + 1 : ℝ) : ℂ) ∈ {z : ℂ | R < ‖z‖} := by
      change R < ‖((S + 1 : ℝ) : ℂ)‖
      rw [norm_ofReal_add_one hS0]
      linarith
    have hle : ‖((S + 1 : ℝ) : ℂ)‖ ≤ M := by simpa using hM (hcomp_sub hpt)
    rw [norm_ofReal_add_one hS0] at hle
    linarith
  ext z
  constructor
  · rintro ⟨hzK, hunbdd⟩
    have hnot : ¬ connectedComponentIn Kᶜ z ⊆ closedBall (0 : ℂ) R := fun h =>
      hunbdd (isBounded_closedBall.subset h)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨u, hu_comp, hu_not⟩
    have hu_gt : R < ‖u‖ := by
      simp only [mem_closedBall_zero_iff, not_le] at hu_not
      exact hu_not
    have hu_in_w₀ : u ∈ connectedComponentIn Kᶜ w₀ := hcomp_sub hu_gt
    have heq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w₀ :=
      (connectedComponentIn_eq hu_comp).trans (connectedComponentIn_eq hu_in_w₀).symm
    rw [← heq]
    exact mem_connectedComponentIn hzK
  · intro hz
    have hzK : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ w₀ hz
    have heq : connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ w₀ :=
      (connectedComponentIn_eq hz).symm
    exact ⟨hzK, heq ▸ hunbdd_w₀⟩

lemma isOpen_extDomain {K : Set ℂ} (hK : IsCompact K) : IsOpen (extDomain K) := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  have hR0 : R < ‖(((max R 0) + 1 : ℝ) : ℂ)‖ := by
    rw [norm_ofReal_add_one (le_max_right R 0)]
    linarith [le_max_left R 0]
  rw [extDomain_eq_connectedComponentIn hR hR0]
  exact hK.isClosed.isOpen_compl.connectedComponentIn

lemma isConnected_extDomain {K : Set ℂ} (hK : Bornology.IsBounded K) :
    IsConnected (extDomain K) := by
  rcases hK.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  have hR0 : R < ‖(((max R 0) + 1 : ℝ) : ℂ)‖ := by
    rw [norm_ofReal_add_one (le_max_right R 0)]
    linarith [le_max_left R 0]
  rw [extDomain_eq_connectedComponentIn hR hR0]
  have hw₀ : (((max R 0) + 1 : ℝ) : ℂ) ∈ Kᶜ := by
    intro hmem
    have hle : ‖(((max R 0) + 1 : ℝ) : ℂ)‖ ≤ R := by simpa using hR hmem
    linarith
  exact ⟨⟨_, mem_connectedComponentIn hw₀⟩, isPreconnected_connectedComponentIn⟩

lemma polyHull_subset_closedBall {K : Set ℂ} {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R) :
    polyHull K ⊆ closedBall (0 : ℂ) R := by
  intro z hz
  by_contra hnot
  simp only [mem_closedBall_zero_iff, not_le] at hnot
  apply hz
  rw [extDomain_eq_connectedComponentIn hKR hnot]
  refine mem_connectedComponentIn fun hK => ?_
  have hle : ‖z‖ ≤ R := by simpa using hKR hK
  linarith

lemma isCompact_polyHull {K : Set ℂ} (hK : IsCompact K) : IsCompact (polyHull K) := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    (isOpen_extDomain hK).isClosed_compl (polyHull_subset_closedBall hR)

lemma frontier_polyHull_subset {K : Set ℂ} (hK : IsCompact K) :
    frontier (polyHull K) ⊆ K := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  set w₀ : ℂ := (((max R 0) + 1 : ℝ) : ℂ)
  have hR0 : R < ‖w₀‖ := by
    rw [norm_ofReal_add_one (le_max_right R 0)]
    linarith [le_max_left R 0]
  have hΩ : extDomain K = connectedComponentIn Kᶜ w₀ :=
    extDomain_eq_connectedComponentIn hR hR0
  intro z hz
  change z ∈ frontier (extDomain K)ᶜ at hz
  rw [frontier_compl] at hz
  have hz_cl : z ∈ closure (extDomain K) := hz.1
  have hz_not : z ∉ extDomain K := by
    intro hmem
    have h2 : z ∉ interior (extDomain K) := hz.2
    rw [(isOpen_extDomain hK).interior_eq] at h2
    exact h2 hmem
  by_contra hzK
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen z hzK with ⟨ε, hε, hball⟩
  rcases Metric.mem_closure_iff.mp hz_cl ε hε with ⟨y, hyΩ, hyz⟩
  have hy_ball : y ∈ ball z ε := by simpa [dist_comm] using hyz
  have hball_sub : ball z ε ⊆ connectedComponentIn Kᶜ y :=
    (convex_ball z ε).isPreconnected.subset_connectedComponentIn hy_ball hball
  have hy_in : y ∈ connectedComponentIn Kᶜ w₀ := hΩ ▸ hyΩ
  have heq : connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ w₀ :=
    (connectedComponentIn_eq hy_in).symm
  have hz_in : z ∈ extDomain K := by
    rw [hΩ, ← heq]
    exact hball_sub (mem_ball_self hε)
  exact hz_not hz_in

/-! ## Proposition 7.2: Unbounded sets have `ϑ(F) = 0` -/

lemma volume_ball_complex (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    volume (ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul (le_of_lt Real.pi_pos), ENNReal.ofReal_pow hr,
    mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

/-- Proposition 7.2 of Tzachristas (2026): Every unbounded set `F ⊂ ℂ` satisfies `ϑ(F) = 0`. -/
theorem infLemniscateArea_eq_zero_of_not_isBounded {F : Set ℂ} (hF : ¬ Bornology.IsBounded F) :
    infLemniscateArea F = 0 := by
  rw [infLemniscateArea_eq_zero_iff]
  intro a ha
  have hne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hF (h ▸ Bornology.isBounded_empty)
  rcases hne with ⟨p, hp⟩
  set D₀ : ℝ := max 3 (1 + Real.sqrt (2 * Real.pi / a) + 1)
  have hD₀_gt : 2 < D₀ := by
    have : (3 : ℝ) ≤ D₀ := le_max_left _ _
    linarith
  have hnot : ¬ F ⊆ closedBall p D₀ := fun h => hF (isBounded_closedBall.subset h)
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨q, hq, hqp⟩
  simp only [mem_closedBall, not_le] at hqp
  set D : ℝ := dist q p
  have hD_gt : 2 < D := lt_trans hD₀_gt hqp
  have hD1_pos : 0 < D - 1 := by linarith
  let roots : Fin 2 → ℂ := ![p, q]
  refine ⟨2, by omega, roots, fun j => by fin_cases j <;> assumption, ?_⟩
  have hsub : lemniscate roots ⊆ ball p (D - 1)⁻¹ ∪ ball q (D - 1)⁻¹ := by
    intro z hz
    simp only [lemniscate, Set.mem_ofPred_eq, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, roots] at hz
    have htri : D ≤ ‖z - p‖ + ‖z - q‖ := by
      have : D = ‖q - p‖ := dist_eq_norm q p
      rw [this]
      calc ‖q - p‖ = ‖(z - p) - (z - q)‖ := by ring_nf
        _ ≤ ‖z - p‖ + ‖z - q‖ := norm_sub_le _ _
    by_cases hle : ‖z - p‖ ≤ ‖z - q‖
    · left
      have hzp1 : ‖z - p‖ < 1 := by
        by_contra h1
        push Not at h1
        have hzq1 : 1 ≤ ‖z - q‖ := le_trans h1 hle
        nlinarith [norm_nonneg (z - p), norm_nonneg (z - q)]
      have hzq_gt : D - 1 < ‖z - q‖ := by linarith
      rw [mem_ball, dist_eq_norm]
      have hzq_pos : 0 < ‖z - q‖ := lt_trans hD1_pos hzq_gt
      calc ‖z - p‖ < 1 / ‖z - q‖ := (lt_div_iff₀ hzq_pos).mpr hz
        _ < 1 / (D - 1) := one_div_lt_one_div_of_lt hD1_pos hzq_gt
        _ = (D - 1)⁻¹ := one_div _
    · right
      push Not at hle
      have hzq1 : ‖z - q‖ < 1 := by
        by_contra h1
        push Not at h1
        have hzp1 : 1 ≤ ‖z - p‖ := le_trans h1 hle.le
        nlinarith [norm_nonneg (z - p), norm_nonneg (z - q)]
      have hzp_gt : D - 1 < ‖z - p‖ := by linarith
      rw [mem_ball, dist_eq_norm]
      have hzp_pos : 0 < ‖z - p‖ := lt_trans hD1_pos hzp_gt
      calc ‖z - q‖ < 1 / ‖z - p‖ := (lt_div_iff₀ hzp_pos).mpr (by rwa [mul_comm])
        _ < 1 / (D - 1) := one_div_lt_one_div_of_lt hD1_pos hzp_gt
        _ = (D - 1)⁻¹ := one_div _
  have hvol_le : volume (lemniscate roots) ≤
      ENNReal.ofReal (2 * Real.pi * ((D - 1)⁻¹) ^ 2) := by
    calc volume (lemniscate roots)
        ≤ volume (ball p (D - 1)⁻¹ ∪ ball q (D - 1)⁻¹) := measure_mono hsub
      _ ≤ volume (ball p (D - 1)⁻¹) + volume (ball q (D - 1)⁻¹) := measure_union_le _ _
      _ = ENNReal.ofReal (Real.pi * ((D - 1)⁻¹) ^ 2) +
            ENNReal.ofReal (Real.pi * ((D - 1)⁻¹) ^ 2) := by
          rw [volume_ball_complex p _ (inv_nonneg.mpr hD1_pos.le),
              volume_ball_complex q _ (inv_nonneg.mpr hD1_pos.le)]
      _ = ENNReal.ofReal (2 * Real.pi * ((D - 1)⁻¹) ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine lt_of_le_of_lt hvol_le (ENNReal.ofReal_lt_ofReal_iff ha |>.mpr ?_)
  have hD1_gt : Real.sqrt (2 * Real.pi / a) < D - 1 := by
    have : 1 + Real.sqrt (2 * Real.pi / a) + 1 ≤ D₀ := le_max_right _ _
    linarith
  have hsq : 2 * Real.pi / a < (D - 1) ^ 2 := by
    have hnn : 0 ≤ 2 * Real.pi / a := by positivity
    calc 2 * Real.pi / a = (Real.sqrt (2 * Real.pi / a)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < (D - 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * Real.pi / a)]
  have hinv : 2 * Real.pi / (D - 1) ^ 2 < a := by
    rw [div_lt_iff₀ (sq_pos_of_pos hD1_pos)]
    have := (div_lt_iff₀ ha).mp hsq
    linarith
  simpa [div_eq_mul_inv, inv_pow] using hinv

end Jsp0863
