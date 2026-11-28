import Jsp0863.Defs
import Jsp0863.EnergyPositivity
import Jsp0863.PotentialTheory
import Jsp0863.Frostman
import Jsp0863.Balayage
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Realizing Harmonic Polynomials via Balayage Perturbations (Section 4 of Tzachristas 2026)

Proves **Lemma 4.1** (`exists_realizing_perturbation`):
Given a compact set `K ⊂ ℂ` with `0 < logCap K`, `H = polyHull K`, `μ = equilibMeasure H`,
and a complex polynomial `P` with `∫ P dμ = 1`, there exist `C ≥ 0` and for every small `t > 0`
a probability measure `ρ` supported on `K` such that:
- `logPotential (toComplexMeasure ρ) z = logPotential (toComplexMeasure μ) z + t * (1 - P.eval z).re`
  for `volume`-a.e. `z ∈ H`, and
- `|logPotential (toComplexMeasure ρ) w - logPotential (toComplexMeasure μ) w| ≤ t * (2 * C) * ∫ s, |Real.log ‖w - s‖| dμ`
  for every `w ∈ Hᶜ`.
-/

open scoped ENNReal NNReal Topology CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Section 1: Measure domination from integrals of nonnegative continuous functions -/

/-- If `ν` and `μ` are finite Borel measures on a compact metric space `E` and `∫ f dν ≤ ∫ f dμ`
for every nonnegative continuous function `f : C(E, ℝ)`, then `ν ≤ μ`. -/
lemma measure_le_of_integral_le_continuous {E : Type*} [MetricSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ν μ : Measure E) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hle : ∀ f : C(E, ℝ), (∀ x : E, 0 ≤ f x) → ∫ x : E, f x ∂ν ≤ ∫ x : E, f x ∂μ) :
    ν ≤ μ := by
  -- Step 1: ν F ≤ μ F for every closed set F ⊆ E via f_n(x) = max 0 (1 - n * infDist x F)
  have hclosed : ∀ F : Set E, IsClosed F → ν F ≤ μ F := by
    intro F hF
    by_cases hFne : F.Nonempty
    · let f : ℕ → C(E, ℝ) := fun n =>
        ⟨fun x => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F),
          continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))⟩
      have hf_nn : ∀ n x, 0 ≤ f n x := fun n x => le_max_left _ _
      have hf_le1 : ∀ n x, f n x ≤ 1 := fun n x => max_le zero_le_one (by
        have : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x F := mul_nonneg (by positivity) Metric.infDist_nonneg
        linarith)
      have hf_lim : ∀ x : E, Tendsto (fun n : ℕ => f n x) atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) x)) := by
        intro x
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx]
          have h0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hx
          have heq : (fun n : ℕ => f n x) = fun _ => (1 : ℝ) := by
            ext n; simp [f, h0]
          rw [heq]; exact tendsto_const_nhds
        · rw [Set.indicator_of_notMem hx]
          have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x F)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          dsimp [f]
          refine max_eq_left ?_
          have h1 : (Metric.infDist x F)⁻¹ < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have h2 : 1 < ((n : ℝ) + 1) * Metric.infDist x F := by
            rw [inv_lt_iff_one_lt_mul₀' hpos] at h1
            linarith [mul_comm (Metric.infDist x F) ((n : ℝ) + 1)]
          linarith
      have hint_lim : ∀ (m : Measure E) [IsFiniteMeasure m],
          Tendsto (fun n : ℕ => ∫ x : E, f n x ∂m) atTop (𝓝 (m F).toReal) := by
        intro m _
        have h1 : Tendsto (fun n : ℕ => ∫ x : E, f n x ∂m) atTop
            (𝓝 (∫ x : E, F.indicator (fun _ => (1 : ℝ)) x ∂m)) :=
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const 1)
            (fun n => Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le1 n x)
            (Filter.Eventually.of_forall hf_lim)
        have h2 : ∫ x : E, F.indicator (fun _ => (1 : ℝ)) x ∂m = (m F).toReal := by
          rw [integral_indicator hF.measurableSet, setIntegral_const, Measure.real, smul_eq_mul, mul_one]
        rwa [h2] at h1
      have hle_toReal : (ν F).toReal ≤ (μ F).toReal :=
        le_of_tendsto_of_tendsto (hint_lim ν) (hint_lim μ)
          (Filter.Eventually.of_forall fun n => hle (f n) (hf_nn n))
      exact (ENNReal.toReal_le_toReal (measure_ne_top ν F) (measure_ne_top μ F)).mp hle_toReal
    · rw [Set.not_nonempty_iff_eq_empty.mp hFne]; simp
  -- Step 2: By inner regularity of finite Borel measures on metric spaces, ν s ≤ μ s for all measurable s!
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [hs.measure_eq_iSup_isCompact (μ := ν)]
  refine iSup₂_le fun K hKs => iSup_le fun hKc => ?_
  exact (hclosed K hKc.isClosed).trans (measure_mono hKs)

/-! ## Section 2: Fourier kernel identity for `log ‖z - R e^{iθ}‖` -/

/-- Mercator power series for `Real.log ‖1 - ζ‖` on the open unit disk `‖ζ‖ < 1`, proved via
elementary finite-sum FTC with zero branch-cut subtleties. -/
private lemma hasSum_log_norm_one_sub {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun n : ℕ => -((ζ ^ (n + 1) / ((n : ℂ) + 1)).re)) (Real.log ‖1 - ζ‖) := by
  have h1 : Summable (fun n : ℕ => ζ ^ (n + 1) / ((n : ℂ) + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖ζ‖ ^ (n + 1)) ?_ fun n => ?_
    · exact (summable_geometric_of_lt_one (norm_nonneg ζ) hζ).comp_injective Nat.succ_injective
    · rw [norm_div, norm_pow]
      have hden : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
        have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      exact div_le_self (pow_nonneg (norm_nonneg ζ) _) hden
  set S : ℂ := ∑' n : ℕ, ζ ^ (n + 1) / ((n : ℂ) + 1)
  -- Show (1 - ζ) * Complex.exp S = 1 using finite-sum FTC on [0, 1]!
  let S_N : ℕ → ℝ → ℂ := fun N t => ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1)
  have hderiv : ∀ (N : ℕ) (t : ℝ),
      HasDerivAt (fun s : ℝ => (1 - (s : ℂ) * ζ) * Complex.exp (S_N N s))
        (-ζ * ((t : ℂ) * ζ) ^ N * Complex.exp (S_N N t)) t := by
    intro N t
    have hS_deriv : HasDerivAt (S_N N) (ζ * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n) t := by
      have hterm : ∀ n ∈ Finset.range N,
          HasDerivAt (fun s : ℝ => ((s : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1))
            (ζ * ((t : ℂ) * ζ) ^ n) t := fun n _ => by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
        have hpow := hlin.pow (n + 1)
        have hdiv : HasDerivAt (fun s : ℝ => ((s : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1))
            ((((n + 1 : ℕ) : ℂ) * ((t : ℂ) * ζ) ^ (n + 1 - 1) * ζ) / ((n : ℂ) + 1)) t :=
          hpow.div_const ((n : ℂ) + 1)
        have hne : ((n : ℂ) + 1) ≠ 0 := by
          have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
        have heq_d : (((n + 1 : ℕ) : ℂ) * ((t : ℂ) * ζ) ^ (n + 1 - 1) * ζ) / ((n : ℂ) + 1) =
            ζ * ((t : ℂ) * ζ) ^ n := by
          rw [Nat.add_sub_cancel]; push_cast
          field_simp [hne]
        exact hdiv.congr_deriv heq_d
      have hsum := HasDerivAt.fun_sum hterm
      simpa [S_N, Finset.mul_sum] using hsum
    have h1_deriv : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * ζ) (-ζ) t := by
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ) ζ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
      have hsub := (hasDerivAt_const t (1 : ℂ)).fun_sub hlin
      simpa using hsub
    have hexp_deriv : HasDerivAt (fun s : ℝ => Complex.exp (S_N N s))
        (Complex.exp (S_N N t) * (ζ * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n)) t :=
      hS_deriv.cexp
    have hprod := h1_deriv.fun_mul hexp_deriv
    have hgeom : (1 - (t : ℂ) * ζ) * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n = 1 - ((t : ℂ) * ζ) ^ N := by
      have := geom_sum_mul ((t : ℂ) * ζ) N
      linear_combination -this
    have heq_p : (-ζ) * Complex.exp (S_N N t) +
        (1 - (t : ℂ) * ζ) * (Complex.exp (S_N N t) * (ζ * ∑ n ∈ Finset.range N, ((t : ℂ) * ζ) ^ n)) =
        -ζ * ((t : ℂ) * ζ) ^ N * Complex.exp (S_N N t) := by
      linear_combination Complex.exp (S_N N t) * ζ * hgeom
    exact hprod.congr_deriv heq_p
  have hS_bd : ∀ (N : ℕ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 → ‖S_N N t‖ ≤ (1 - ‖ζ‖)⁻¹ := by
    intro N t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    calc ‖S_N N t‖
        ≤ ∑ n ∈ Finset.range N, ‖((t : ℂ) * ζ) ^ (n + 1) / ((n : ℂ) + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖ζ‖ ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_div, norm_pow, norm_mul]
          have hden : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
            have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            linarith
          have hmul : ‖(t : ℂ)‖ * ‖ζ‖ ≤ ‖ζ‖ := mul_le_of_le_one_left (norm_nonneg ζ) ht_norm
          have hpow1 : (‖(t : ℂ)‖ * ‖ζ‖) ^ (n + 1) ≤ ‖ζ‖ ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) hmul _
          have hpow2 : ‖ζ‖ ^ (n + 1) ≤ ‖ζ‖ ^ n := by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg ζ) _) hζ.le
          exact (div_le_self (by positivity) hden).trans (hpow1.trans hpow2)
      _ ≤ ∑' n : ℕ, ‖ζ‖ ^ n :=
          (summable_geometric_of_lt_one (norm_nonneg ζ) hζ).sum_le_tsum _ (fun _ _ => pow_nonneg (norm_nonneg ζ) _)
      _ = (1 - ‖ζ‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg ζ) hζ
  have hdiff_bd : ∀ N : ℕ, ‖(1 - ζ) * Complex.exp (S_N N 1) - 1‖ ≤
      ‖ζ‖ ^ (N + 1) * Real.exp (1 - ‖ζ‖)⁻¹ := by
    intro N
    have hcont : Continuous (fun s : ℝ => -ζ * ((s : ℂ) * ζ) ^ N * Complex.exp (S_N N s)) := by
      have hS_cont : Continuous (S_N N) :=
        continuous_finsetSum _ fun n _ =>
          ((Complex.continuous_ofReal.mul continuous_const).pow _).div_const _
      exact ((continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow N)).mul
        (Complex.continuous_exp.comp hS_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv N t) (hcont.intervalIntegrable 0 1)
    have h0 : (1 - ((0 : ℝ) : ℂ) * ζ) * Complex.exp (S_N N 0) = 1 := by
      have hS0 : S_N N 0 = 0 := by simp [S_N]
      simp [hS0]
    have h1_val : (1 - ((1 : ℝ) : ℂ) * ζ) * Complex.exp (S_N N 1) = (1 - ζ) * Complex.exp (S_N N 1) := by simp
    rw [h0, h1_val] at hftc
    rw [← hftc]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => -ζ * ((s : ℂ) * ζ) ^ N * Complex.exp (S_N N s))
      (C := ‖ζ‖ ^ (N + 1) * Real.exp (1 - ‖ζ‖)⁻¹) fun t ht => by
        have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le zero_le_one]
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Set.uIcc_of_le zero_le_one] at ht'
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; exact ht'.2
        rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, Complex.norm_exp]
        have h1' : ‖ζ‖ * (‖(t : ℂ)‖ * ‖ζ‖) ^ N ≤ ‖ζ‖ ^ (N + 1) := by
          rw [pow_succ']
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ζ)
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg ζ) ht_norm) _
        have h2' : Real.exp (S_N N t).re ≤ Real.exp (1 - ‖ζ‖)⁻¹ :=
          Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hS_bd N t ht'))
        exact mul_le_mul h1' h2' (Real.exp_pos _).le (pow_nonneg (norm_nonneg ζ) _)
    simpa using hbd_int
  have hlim_prod : Tendsto (fun N : ℕ => (1 - ζ) * Complex.exp (S_N N 1)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow0 : Tendsto (fun N : ℕ => ‖ζ‖ ^ (N + 1) * Real.exp (1 - ‖ζ‖)⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ζ) hζ).comp
        (tendsto_add_atTop_nat 1)).mul_const (Real.exp (1 - ‖ζ‖)⁻¹)
    filter_upwards [Metric.tendsto_nhds.mp hpow0 ε hε] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hdiff_bd N) hN
  have hlim_exp : Tendsto (fun N : ℕ => (1 - ζ) * Complex.exp (S_N N 1)) atTop
      (𝓝 ((1 - ζ) * Complex.exp S)) := by
    have hS1 : ∀ N : ℕ, S_N N 1 = ∑ n ∈ Finset.range N, ζ ^ (n + 1) / ((n : ℂ) + 1) := fun N => by
      simp [S_N]
    simp_rw [hS1]
    exact tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp h1.hasSum.tendsto_sum_nat)
  have heq1 : (1 - ζ) * Complex.exp S = 1 := tendsto_nhds_unique hlim_exp hlim_prod
  have hnorm_eq : ‖1 - ζ‖ * Real.exp S.re = 1 := by
    have := congr_arg norm heq1
    rwa [norm_mul, Complex.norm_exp, norm_one] at this
  have h1mζ_pos : 0 < ‖1 - ζ‖ := by
    have : ‖1 - ζ‖ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hnorm_eq; exact zero_ne_one hnorm_eq
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm this)
  have hlog_eq : Real.log ‖1 - ζ‖ = -S.re := by
    have := congr_arg Real.log hnorm_eq
    rw [Real.log_mul h1mζ_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at this
    linarith
  rw [hlog_eq]
  exact (Complex.reCLM.hasSum h1.hasSum).neg

/-- Orthogonality of complex exponentials on `[0, 2π]`. -/
private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ : ℝ, HasDerivAt
        (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ => by
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        simpa using (h0.const_mul (m : ℂ)).mul_const Complex.I
      have h2 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      have heq_d : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I) / ((m : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := mul_div_cancel_right₀ _ hmI
      simpa only [heq_d] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
    have hexp : Complex.exp ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hexp]; simp

/-- Key Fourier orthogonality integral: for `k ≥ 1`, `m ≥ 1`, and any `c, d : ℂ`,
`(2π)⁻¹ * ∫_0^{2π} (c * e^{ikθ}).re * (d * e^{-imθ}).re dθ = if k = m then (c * d).re / 2 else 0`. -/
private lemma integral_re_mul_re_exp {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (c d : ℂ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re *
          (d * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      if k = m then (c * d).re / 2 else 0 := by
  have hpt : ∀ θ : ℝ,
      (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re *
        (d * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      (1 / 2 : ℝ) *
        ((c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
         (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    intro θ
    set A := c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
    set B := d * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
    have hre_id : A.re * B.re = (1 / 2 : ℝ) * (A * B + A * starRingEnd ℂ B).re := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [hre_id]
    congr 1; congr 1
    have hAB : A * B = (c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp [A, B]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hconjB : starRingEnd ℂ B = starRingEnd ℂ d * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp [B]
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hAB' : A * starRingEnd ℂ B =
        (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hconjB]; dsimp [A]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hAB, hAB']
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hci1 : IntervalIntegrable (fun θ : ℝ =>
      (c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  have hci2 : IntervalIntegrable (fun θ : ℝ =>
      (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
  have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
       (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((c * d) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
         (c * starRingEnd ℂ d) * Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hci1.add hci2))
  rw [hre_int, intervalIntegral.integral_add hci1 hci2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I ((k : ℤ) - (m : ℤ)), integral_exp_int_mul_I ((k : ℤ) + (m : ℤ))]
  have hkp : ((k : ℤ) + (m : ℤ)) ≠ 0 := by omega
  rw [if_neg hkp, mul_zero, add_zero]
  by_cases hkm : k = m
  · have h0 : ((k : ℤ) - (m : ℤ)) = 0 := by omega
    rw [if_pos hkm, if_pos h0]
    have hre2 : ((c * d) * (2 * (Real.pi : ℂ))).re = (c * d).re * (2 * Real.pi) := by
      have : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre2]
    field_simp [Real.pi_pos.ne']
  · have hne : ((k : ℤ) - (m : ℤ)) ≠ 0 := by omega
    rw [if_neg hkm, if_neg hne, mul_zero, Complex.zero_re, mul_zero, mul_zero]

/-- Single-harmonic evaluation of the logarithmic kernel against `cos/sin` mode `k ≥ 1`:
for `‖z‖ < R_c` (`R_c > 0`), `k ≥ 1`, and `c : ℂ`:
`(2π)⁻¹ * ∫_0^{2π} (-2 * k * R_c^k * (c * e^{ikθ}).re) * log ‖z - circleMap 0 R_c θ‖ dθ = (c * z^k).re`. -/
private lemma integral_mode_log_norm_sub {R_c : ℝ} (hR : 0 < R_c) {z : ℂ} (hz : ‖z‖ < R_c)
    {k : ℕ} (hk : 1 ≤ k) (c : ℂ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-2 * (k : ℝ) * R_c ^ k * (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
          Real.log ‖z - circleMap 0 R_c θ‖ =
      (c * z ^ k).re := by
  have hsplit : ∀ θ : ℝ, Real.log ‖z - circleMap 0 R_c θ‖ =
      Real.log R_c + Real.log ‖1 - z / circleMap 0 R_c θ‖ := fun θ => by
    have hcm_ne : circleMap 0 R_c θ ≠ 0 := by
      rw [circleMap_zero]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hcm_norm : ‖circleMap 0 R_c θ‖ = R_c := by
      rw [norm_circleMap_zero, abs_of_pos hR]
    have hfact : z - circleMap 0 R_c θ = -(circleMap 0 R_c θ) * (1 - z / circleMap 0 R_c θ) := by
      field_simp [hcm_ne]; ring
    have h1m_ne : 1 - z / circleMap 0 R_c θ ≠ 0 := by
      intro h0
      have hdiv : z / circleMap 0 R_c θ = 1 := sub_eq_zero.mp h0 |>.symm
      have : ‖z‖ / R_c = 1 := by
        have := congr_arg norm hdiv
        rwa [norm_div, hcm_norm, norm_one] at this
      have : ‖z‖ = R_c := by rwa [div_eq_one_iff_eq hR.ne'] at this
      linarith
    rw [hfact, norm_mul, norm_neg, hcm_norm, Real.log_mul hR.ne' (norm_ne_zero_iff.mpr h1m_ne)]
  -- Expand log ‖1 - z / circleMap 0 R_c θ‖ using hasSum_log_norm_one_sub!
  have hseries : ∀ θ : ℝ,
      HasSum (fun n : ℕ =>
        -(((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
          (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re))
        (Real.log ‖1 - z / circleMap 0 R_c θ‖) := fun θ => by
    have hcm_norm : ‖circleMap 0 R_c θ‖ = R_c := by
      rw [norm_circleMap_zero, abs_of_pos hR]
    have hlt1 : ‖z / circleMap 0 R_c θ‖ < 1 := by
      rw [norm_div, hcm_norm, div_lt_one hR]; exact hz
    have hs := hasSum_log_norm_one_sub hlt1
    refine hs.congr_fun fun n => ?_
    congr 1
    have hpow : (z / circleMap 0 R_c θ) ^ (n + 1) / ((n : ℂ) + 1) =
        (((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ : ℝ) •
          (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))) := by
      rw [Complex.real_smul, circleMap_zero, div_pow, mul_pow, ← Complex.exp_nat_mul]
      have hexp_inv : (Complex.exp (((n + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)))⁻¹ =
          Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_neg]; congr 1; ring
      have hcast1 : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = ((n : ℂ) + 1)⁻¹ := by
        rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
      have hcast2 : (((R_c ^ (n + 1))⁻¹ : ℝ) : ℂ) = ((R_c : ℂ) ^ (n + 1))⁻¹ := by
        rw [Complex.ofReal_inv, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hcast1, hcast2, div_eq_mul_inv, div_eq_mul_inv, mul_inv, hexp_inv]
      ring
    rw [hpow, Complex.smul_re, smul_eq_mul]
  -- Multiply by the mode and integrate term-by-term via dominated convergence!
  let mode : ℝ → ℝ := fun θ => -2 * (k : ℝ) * R_c ^ k * (c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re
  have hmode_cont : Continuous mode :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))
  have hmode_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ = 0 := by
    dsimp [mode]
    rw [intervalIntegral.integral_const_mul]
    have hci : IntervalIntegrable (fun θ : ℝ => c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
    have hre_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), (c * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re =
        (∫ x in (0 : ℝ)..(2 * Real.pi), c * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hre_eq, intervalIntegral.integral_const_mul]
    have hcast : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp ((((k : ℤ) : ℂ)) * (θ : ℂ) * Complex.I) := by
      ext θ; simp
    rw [hcast, integral_exp_int_mul_I (k : ℤ), if_neg (by omega : (k : ℤ) ≠ 0), mul_zero,
      Complex.zero_re, mul_zero]
  have hconst_part : ∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ * Real.log R_c = 0 := by
    rw [intervalIntegral.integral_mul_const, hmode_int0, zero_mul]
  -- Define partial sums of the series times mode θ
  let term : ℕ → ℝ → ℝ := fun n θ =>
    mode θ * (-(((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
      (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re))
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n =>
    hmode_cont.mul ((continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))))).neg)
  have hterm_bd : ∀ (n : ℕ) (θ : ℝ), |term n θ| ≤
      (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1) := fun n θ => by
    dsimp [term, mode]
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos (pow_pos hR k), abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹),
      abs_of_pos (inv_pos.mpr (pow_pos hR (n + 1)))]
    have hre1 : |(c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re| ≤ ‖c‖ := by
      calc |(c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re|
          ≤ ‖c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
        _ = ‖c‖ := by
            rw [norm_mul, show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre2 : |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re| ≤ ‖z‖ ^ (n + 1) := by
      calc |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re|
          ≤ ‖z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ ^ (n + 1) := by
            rw [norm_mul, norm_pow,
              show -(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) = ((-(((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpow_eq : (R_c ^ (n + 1))⁻¹ * ‖z‖ ^ (n + 1) = (‖z‖ / R_c) ^ (n + 1) := by
      rw [div_pow, div_eq_inv_mul]
    have h1 : 2 * (k : ℝ) * R_c ^ k * |(c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re| ≤
        2 * (k : ℝ) * R_c ^ k * ‖c‖ := mul_le_mul_of_nonneg_left hre1 (by positivity)
    have h2 : ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
        |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re| ≤
        (‖z‖ / R_c) ^ (n + 1) := by
      calc ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ *
            |(z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re|
          ≤ 1 * (R_c ^ (n + 1))⁻¹ * ‖z‖ ^ (n + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (pow_nonneg hR.le _))) hre2 (abs_nonneg _) (by positivity)
        _ = (‖z‖ / R_c) ^ (n + 1) := by rw [one_mul, hpow_eq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hratio_lt1 : ‖z‖ / R_c < 1 := (div_lt_one hR).mpr hz
  have hsum_bd : Summable (fun n : ℕ => (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (by positivity) hratio_lt1).comp_injective Nat.succ_injective).mul_left _
  set B_tot := ∑' n : ℕ, (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1)
  have hlim_int : Tendsto (fun N : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range N, term n θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖)) := by
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine tendsto_integral_of_dominated_convergence (fun _ => B_tot)
      (fun N => (continuous_finsetSum _ fun n _ => hterm_cont n).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun N => Filter.Eventually.of_forall fun θ => ?_)
      (Filter.Eventually.of_forall fun θ => ?_)
    · rw [Real.norm_eq_abs]
      calc |∑ n ∈ Finset.range N, term n θ|
          ≤ ∑ n ∈ Finset.range N, |term n θ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, (2 * (k : ℝ) * R_c ^ k * ‖c‖) * (‖z‖ / R_c) ^ (n + 1) :=
            Finset.sum_le_sum fun n _ => hterm_bd n θ
        _ ≤ B_tot := hsum_bd.sum_le_tsum _ (fun _ _ => by positivity)
    · exact ((hseries θ).mul_left (mode θ)).tendsto_sum_nat
  -- Evaluate each term's integral using integral_re_mul_re_exp!
  have hterm_int : ∀ n : ℕ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), term n θ =
        if k = n + 1 then (c * z ^ k).re else 0 := fun n => by
    have hfact : ∀ θ : ℝ, term n θ =
        (2 * (k : ℝ) * R_c ^ k * ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹) *
          ((c * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re *
            (z ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))).re) := fun θ => by
      dsimp [term, mode]; ring
    simp_rw [hfact]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
      integral_re_mul_re_exp hk (Nat.succ_le_succ (Nat.zero_le n)) c (z ^ (n + 1))]
    split_ifs with hkn
    · subst hkn
      have hpow_cancel : R_c ^ (n + 1) * (R_c ^ (n + 1))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ hR.ne')
      have hcast_n : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast_n]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc 2 * ((n : ℝ) + 1) * R_c ^ (n + 1) * ((n : ℝ) + 1)⁻¹ * (R_c ^ (n + 1))⁻¹ * ((c * z ^ (n + 1)).re / 2)
          = (R_c ^ (n + 1) * (R_c ^ (n + 1))⁻¹) * (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * (c * z ^ (n + 1)).re := by ring
        _ = (c * z ^ (n + 1)).re := by rw [hpow_cancel, mul_inv_cancel₀ hne, one_mul, one_mul]
    · simp
  have hsum_eval : ∀ N : ℕ, k ≤ N →
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ n ∈ Finset.range N, term n θ =
        (c * z ^ k).re := fun N hN => by
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hterm_cont n).intervalIntegrable _ _),
      Finset.mul_sum]
    simp_rw [hterm_int]
    have hmem : k - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hne; rw [if_neg (by omega)]
    · intro hnot; exact absurd hmem hnot
  have hlim_const : Tendsto (fun N : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ n ∈ Finset.range N, term n θ) atTop (𝓝 ((c * z ^ k).re)) :=
    tendsto_atTop_of_eventually_const (i₀ := k) hsum_eval
  have hval_1m : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖ = (c * z ^ k).re :=
    tendsto_nhds_unique (hlim_int.const_mul (2 * Real.pi)⁻¹) hlim_const
  -- Combine with hsplit and hconst_part!
  have hrew : (fun θ : ℝ => mode θ * Real.log ‖z - circleMap 0 R_c θ‖) =
      fun θ : ℝ => mode θ * Real.log R_c + mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖ := by
    ext θ; rw [hsplit θ, mul_add]
  have hci_1 : IntervalIntegrable (fun θ : ℝ => mode θ * Real.log R_c) volume 0 (2 * Real.pi) :=
    (hmode_cont.mul continuous_const).intervalIntegrable _ _
  have hci_2 : IntervalIntegrable (fun θ : ℝ => mode θ * Real.log ‖1 - z / circleMap 0 R_c θ‖) volume 0 (2 * Real.pi) := by
    refine (hmode_cont.mul ?_).intervalIntegrable _ _
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have hcm_ne : circleMap 0 R_c θ ≠ 0 := by
      rw [circleMap_zero]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hcm_norm : ‖circleMap 0 R_c θ‖ = R_c := by rw [norm_circleMap_zero, abs_of_pos hR]
    have h1m_ne : ‖1 - z / circleMap 0 R_c θ‖ ≠ 0 := by
      intro h0
      have hdiv : z / circleMap 0 R_c θ = 1 := sub_eq_zero.mp (norm_eq_zero.mp h0) |>.symm
      have : ‖z‖ / R_c = 1 := by
        have := congr_arg norm hdiv; rwa [norm_div, hcm_norm, norm_one] at this
      have : ‖z‖ = R_c := by rwa [div_eq_one_iff_eq hR.ne'] at this
      linarith
    have hnorm_c : ContinuousAt (fun x : ℝ => ‖1 - z / circleMap 0 R_c x‖) θ :=
      (continuousAt_const.sub (continuousAt_const.div (continuous_circleMap 0 R_c).continuousAt hcm_ne)).norm
    exact ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => ‖1 - z / circleMap 0 R_c x‖)
      (Real.continuousAt_log h1m_ne) hnorm_c
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), mode θ * Real.log ‖z - circleMap 0 R_c θ‖ = _
  rw [hrew, intervalIntegral.integral_add hci_1 hci_2, hconst_part, zero_add]
  exact hval_1m

/-! ## Section 3: Main realization theorem (Lemma 4.1) -/

/-- **Lemma 4.1 (Realization of Harmonic Polynomial Perturbations)**:
For any compact `K ⊂ ℂ` with `0 < logCap K`, `H = polyHull K`, `μ = equilibMeasure H`, and
any complex polynomial `P` with `∫ z, P.eval z ∂(toComplexMeasure μ) = 1`, there exists `C ≥ 0`
such that for every `t > 0` with `t * (C + 1) < 1`, there is a probability measure `ρ` supported
on `K` whose logarithmic potential satisfies:
- `logPotential (toComplexMeasure ρ) z = logPotential (toComplexMeasure μ) z + t * (1 - P.eval z).re`
  for `volume`-a.e. `z ∈ H`, and
- `|logPotential (toComplexMeasure ρ) w - logPotential (toComplexMeasure μ) w| ≤ t * (2 * C) * ∫ s, |Real.log ‖w - s‖| ∂(toComplexMeasure μ)`
  for every `w ∈ Hᶜ`. -/
theorem exists_realizing_perturbation {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    (P : Polynomial ℂ)
    (hP_int : ∫ z : ℂ, P.eval z ∂(toComplexMeasure
      (equilibMeasure (isCompact_polyHull hK)
        (((logCap_pos_iff hK).mp hcap).1.mono (subset_polyHull K)))) = 1) :
    let H := polyHull K
    let hH := isCompact_polyHull hK
    let hHne := ((logCap_pos_iff hK).mp hcap).1.mono (subset_polyHull K)
    let μC := toComplexMeasure (equilibMeasure hH hHne)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t * (C + 1) < 1 →
      ∃ ρ : ProbabilityMeasure K,
        (∀ᵐ z ∂(volume.restrict H),
          logPotential (toComplexMeasure ρ) z = logPotential μC z + t * (1 - P.eval z).re) ∧
        (∀ w ∈ Hᶜ,
          |logPotential (toComplexMeasure ρ) w - logPotential μC w| ≤
            t * (2 * C) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC) := by
  intro H hH hHne μC
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hpoly := equilibMeasure_polyHull_eq hK hcap
  have hcapH : 0 < logCap H := by rw [hpoly.2.2.2.1]; exact hcap
  let μ := equilibMeasure hH hHne
  -- Choose r > 0 with H ⊆ ball 0 r, and R_c = r + 1
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set r := max R 0 + 1
  have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_right R (0 : ℝ)]
  have hHr : H ⊆ ball (0 : ℂ) r := fun z hz => by
    have hzR : ‖z‖ ≤ R := by simpa using hHR hz
    rw [mem_ball_zero_iff]; dsimp [r]; linarith [le_max_left R (0 : ℝ)]
  set R_c := r + 1
  have hRc_pos : 0 < R_c := by dsimp [R_c]; linarith
  have hRc_gt : r < R_c := by dsimp [R_c]; linarith
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 R_c θ‖ = R_c := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hRc_pos]
  have hcm_compl : ∀ θ : ℝ, circleMap 0 R_c θ ∈ Hᶜ := fun θ hzH => by
    have : ‖circleMap 0 R_c θ‖ < r := by simpa using hHr hzH
    rw [hcm_norm] at this; linarith
  -- Define Q := 1 - P and the trigonometric density b(θ)
  let Q : Polynomial ℂ := 1 - P
  let b : ℝ → ℝ := fun θ =>
    ∑ k ∈ Finset.Icc 1 Q.natDegree,
      (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re)
  have hb_cont : Continuous b :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))
  -- ∫_0^{2π} b(θ) dθ = 0
  have hb_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ = 0 := by
    dsimp [b]
    have hci_k : ∀ k ∈ Finset.Icc 1 Q.natDegree, IntervalIntegrable
        (fun θ : ℝ => -2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re)
        volume 0 (2 * Real.pi) := fun k _ =>
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hci_k]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul]
    have hci : IntervalIntegrable (fun θ : ℝ => Q.coeff k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _
    have hre_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), (Q.coeff k * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re =
        (∫ x in (0 : ℝ)..(2 * Real.pi), Q.coeff k * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hre_eq, intervalIntegral.integral_const_mul]
    have hcast : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp ((((k : ℤ) : ℂ)) * (θ : ℂ) * Complex.I) := by ext θ; simp
    rw [hcast, integral_exp_int_mul_I (k : ℤ), if_neg (by omega : (k : ℤ) ≠ 0), mul_zero,
      Complex.zero_re, mul_zero]
  -- Key kernel integral identity for every z ∈ H:
  have hcont_log_z : ∀ z ∈ H, Continuous (fun θ : ℝ => Real.log ‖z - circleMap 0 R_c θ‖) := fun z hz =>
    continuous_iff_continuousAt.mpr fun θ => by
      have hne : ‖z - circleMap 0 R_c θ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
        hcm_compl θ (h ▸ hz))
      have hnorm : ContinuousAt (fun x : ℝ => ‖z - circleMap 0 R_c x‖) θ :=
        (continuousAt_const.sub (continuous_circleMap 0 R_c).continuousAt).norm
      exact ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => ‖z - circleMap 0 R_c x‖)
        (Real.continuousAt_log hne) hnorm
  have hlog_eval : ∀ z ∈ H,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ * Real.log ‖z - circleMap 0 R_c θ‖ =
        (Q.eval z - Q.coeff 0).re := by
    intro z hz
    have hz_lt : ‖z‖ < R_c := lt_trans (by simpa using hHr hz) hRc_gt
    have hrew : (fun θ : ℝ => b θ * Real.log ‖z - circleMap 0 R_c θ‖) =
        fun θ : ℝ => ∑ k ∈ Finset.Icc 1 Q.natDegree,
          (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
            Real.log ‖z - circleMap 0 R_c θ‖ := by
      ext θ; dsimp [b]; rw [Finset.sum_mul]
    have hcont_log := hcont_log_z z hz
    have hci_k : ∀ k ∈ Finset.Icc 1 Q.natDegree, IntervalIntegrable
        (fun θ : ℝ => (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
          Real.log ‖z - circleMap 0 R_c θ‖) volume 0 (2 * Real.pi) := fun k _ =>
      ((continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))))).mul
        hcont_log).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_finsetSum hci_k, Finset.mul_sum]
    have hsum_k : ∑ k ∈ Finset.Icc 1 Q.natDegree,
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (-2 * (k : ℝ) * R_c ^ k * ((Q.coeff k) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re) *
            Real.log ‖z - circleMap 0 R_c θ‖ =
        ∑ k ∈ Finset.Icc 1 Q.natDegree, (Q.coeff k * z ^ k).re := by
      refine Finset.sum_congr rfl fun k hk =>
        integral_mode_log_norm_sub hRc_pos hz_lt (Finset.mem_Icc.mp hk).1 (Q.coeff k)
    rw [hsum_k]
    have hpoly_eq : Q.eval z - Q.coeff 0 = ∑ k ∈ Finset.Icc 1 Q.natDegree, Q.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, add_sub_cancel_right]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; refine ⟨j - 1, Finset.mem_range.mpr ?_, by have := (Finset.mem_Icc.mp hj).1; omega⟩
        have := Finset.mem_Icc.mp hj; omega
      · intro i _; rfl
    rw [hpoly_eq, Complex.re_sum]
  have hgreen_eval : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      b θ * greenFunc hH hcapH (circleMap 0 R_c θ) = -(Q.coeff 0).re := by
    have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
        unfold greenFunc
        exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
      exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
    have hrew : (fun θ : ℝ => b θ * greenFunc hH hcapH (circleMap 0 R_c θ)) =
        fun θ : ℝ => b θ * logPotential μC (circleMap 0 R_c θ) - b θ * Real.log (logCap H) := by
      ext θ; unfold greenFunc; ring
    have hcont_U : Continuous (fun θ : ℝ => logPotential μC (circleMap 0 R_c θ)) :=
      (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).comp_continuous
        (continuous_circleMap 0 R_c) hcm_compl
    have hci_U : IntervalIntegrable (fun θ : ℝ => b θ * logPotential μC (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) :=
      (hb_cont.mul hcont_U).intervalIntegrable _ _
    have hci_c : IntervalIntegrable (fun θ : ℝ => b θ * Real.log (logCap H)) volume 0 (2 * Real.pi) :=
      (hb_cont.mul continuous_const).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hci_U hci_c,
      intervalIntegral.integral_mul_const, hb_int0, zero_mul, sub_zero]
    -- Apply Fubini to ∫_0^{2π} b(θ) * U_μ(circleMap 0 R_c θ) dθ!
    have hprod_int : Integrable (fun p : ℝ × ℂ => b p.1 * Real.log ‖p.2 - circleMap 0 R_c p.1‖)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μC) := by
      have hcont_log2 : ContinuousOn (fun p : ℝ × ℂ => b p.1 * Real.log ‖p.2 - circleMap 0 R_c p.1‖)
          (Set.Icc 0 (2 * Real.pi) ×ˢ H) := by
        intro ⟨θ, t⟩ ⟨_, ht⟩
        have hne : ‖t - circleMap 0 R_c θ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
          hcm_compl θ (h ▸ ht))
        have hnorm_p : ContinuousAt (fun p : ℝ × ℂ => ‖p.2 - circleMap 0 R_c p.1‖) (θ, t) :=
          (continuousAt_snd.sub ((continuous_circleMap 0 R_c).continuousAt.comp continuousAt_fst)).norm
        have hlog_p : ContinuousAt (fun p : ℝ × ℂ => Real.log ‖p.2 - circleMap 0 R_c p.1‖) (θ, t) :=
          ContinuousAt.comp (g := Real.log) (f := fun p : ℝ × ℂ => ‖p.2 - circleMap 0 R_c p.1‖)
            (Real.continuousAt_log hne) hnorm_p
        exact ((hb_cont.continuousAt.comp continuousAt_fst).mul hlog_p).continuousWithinAt
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod hH).exists_bound_of_continuousOn hcont_log2
      have hmem_p : ∀ᵐ p : ℝ × ℂ ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μC),
          p ∈ Set.Icc 0 (2 * Real.pi) ×ˢ H := by
        have h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), θ ∈ Set.Icc 0 (2 * Real.pi) :=
          (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le, h.2⟩
        have h2 : ∀ᵐ t ∂μC, t ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed μ
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
      refine Integrable.mono' (integrable_const M)
        ((hb_cont.measurable.comp measurable_fst).mul
          (Real.measurable_log.comp (measurable_snd.sub ((continuous_circleMap 0 R_c).measurable.comp measurable_fst)).norm)).aestronglyMeasurable
        (hmem_p.mono fun p hp => hM p hp)
    have hswap : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ * logPotential μC (circleMap 0 R_c θ) =
        ∫ t : ℂ, ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), b θ * Real.log ‖t - circleMap 0 R_c θ‖) ∂μC := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      have h1 : ∫ θ in Set.Ioc 0 (2 * Real.pi), b θ * logPotential μC (circleMap 0 R_c θ) ∂volume =
          ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ t : ℂ, b θ * Real.log ‖t - circleMap 0 R_c θ‖ ∂μC ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        unfold logPotential
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_sub_rev]
      rw [h1, integral_integral_swap hprod_int, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le (by positivity)]
    rw [hswap]
    have hmem_μ : ∀ᵐ t ∂μC, t ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed μ
    rw [integral_congr_ae (hmem_μ.mono fun t ht => hlog_eval t ht)]
    have hQ_int : Integrable (fun t : ℂ => Q.eval t) μC := by
      obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn Q.continuous.continuousOn
      exact Integrable.mono' (integrable_const M) Q.continuous.aestronglyMeasurable (hmem_μ.mono fun t ht => hM t ht)
    have hQ_zero : ∫ t : ℂ, Q.eval t ∂μC = 0 := by
      have hP_i : Integrable (fun t : ℂ => P.eval t) μC := by
        obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn P.continuous.continuousOn
        exact Integrable.mono' (integrable_const M) P.continuous.aestronglyMeasurable (hmem_μ.mono fun t ht => hM t ht)
      have heq : (fun t : ℂ => Q.eval t) = fun t : ℂ => (1 : ℂ) - P.eval t := by ext t; simp [Q]
      rw [heq, integral_sub (integrable_const 1) hP_i, integral_const, probReal_univ, one_smul, hP_int, sub_self]
    have hsub_eq : (fun t : ℂ => (Q.eval t - Q.coeff 0).re) =
        fun t : ℂ => (Q.eval t).re - (Q.coeff 0).re := by ext t; simp
    have hQ_re_int : Integrable (fun t : ℂ => (Q.eval t).re) μC := Complex.reCLM.integrable_comp hQ_int
    have hre_comm : ∫ t : ℂ, (Q.eval t).re ∂μC = (∫ t : ℂ, Q.eval t ∂μC).re :=
      Complex.reCLM.integral_comp_comm hQ_int
    rw [hsub_eq, integral_sub hQ_re_int (integrable_const _),
      integral_const, probReal_univ, one_smul, hre_comm, hQ_zero, Complex.zero_re, zero_sub]
  have hfull_eval : ∀ z ∈ H,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) =
      (1 - P.eval z).re := by
    intro z hz
    have hcont_log := hcont_log_z z hz
    have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
        unfold greenFunc
        exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
      exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
    have hrew : (fun θ : ℝ => b θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) =
        fun θ : ℝ => b θ * Real.log ‖z - circleMap 0 R_c θ‖ - b θ * greenFunc hH hcapH (circleMap 0 R_c θ) := by
      ext θ; ring
    have hci_l : IntervalIntegrable (fun θ : ℝ => b θ * Real.log ‖z - circleMap 0 R_c θ‖) volume 0 (2 * Real.pi) :=
      (hb_cont.mul hcont_log).intervalIntegrable _ _
    have hci_g : IntervalIntegrable (fun θ : ℝ => b θ * greenFunc hH hcapH (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) :=
      (hb_cont.mul hcont_g).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hci_l hci_g, mul_sub, hlog_eval z hz, hgreen_eval]
    simp [Q]
  -- Split b = b_pos - b_neg and construct positive measures σp, σm on H via Riesz-Markov-Kakutani!
  let b_pos : ℝ → ℝ := fun θ => max (b θ) 0
  let b_neg : ℝ → ℝ := fun θ => max (-b θ) 0
  have hb_pos_cont : Continuous b_pos := hb_cont.max continuous_const
  have hb_neg_cont : Continuous b_neg := hb_cont.neg.max continuous_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb_cont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (b 0)) (hB 0 ⟨le_rfl, by positivity⟩)
  have hb_pos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), b_pos θ ≤ B := fun θ hθ =>
    max_le ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB θ hθ)) hB_nn
  have hb_neg_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), b_neg θ ≤ B := fun θ hθ =>
    max_le ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hB θ hθ)) hB_nn
  have hb_split : ∀ θ : ℝ, b θ = b_pos θ - b_neg θ := fun θ => by
    dsimp [b_pos, b_neg]
    rcases le_total 0 (b θ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  -- Helper to construct a positive linear functional and measure from a nonnegative continuous weight w_fn
  let mkFunc : (w_fn : ℝ → ℝ) → Continuous w_fn → (∀ θ, 0 ≤ w_fn θ) → (C_c(H, ℝ) →ₚ[ℝ] ℝ) :=
    fun w_fn hw_cont hw_nn =>
      { toFun := fun f => (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f.toContinuousMap (circleMap 0 R_c θ)
        map_add' := fun f₁ f₂ => by
          have hci : ∀ g : C(H, ℝ), IntervalIntegrable
              (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH g (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) := fun g =>
            (hw_cont.mul ((continuousOn_balayageIntegral hH hcapH g).comp_continuous
              (continuous_circleMap 0 R_c) hcm_compl)).intervalIntegrable _ _
          rw [← mul_add, ← intervalIntegral.integral_add (hci f₁.toContinuousMap) (hci f₂.toContinuousMap)]
          congr 1
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
          dsimp only [balayageIntegral]
          rw [dif_pos hwc, dif_pos hwc, dif_pos hwc]
          have hi1 : Integrable (fun x : H => f₁ x) (balayageMeasure hH hcapH hwc) :=
            f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun x : H => f₂ x) (balayageMeasure hH hcapH hwc) :=
            f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hadd : ∫ x : H, (f₁ + f₂).toContinuousMap x ∂(balayageMeasure hH hcapH hwc) =
              (∫ x : H, f₁.toContinuousMap x ∂(balayageMeasure hH hcapH hwc)) +
              (∫ x : H, f₂.toContinuousMap x ∂(balayageMeasure hH hcapH hwc)) := integral_add hi1 hi2
          rw [hadd, mul_add]
        map_smul' := fun a f => by
          simp only [RingHom.id_apply, smul_eq_mul]
          have hrew : (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH (a • f).toContinuousMap (circleMap 0 R_c θ)) =
              fun θ : ℝ => a * (w_fn θ * balayageIntegral hH hcapH f.toContinuousMap (circleMap 0 R_c θ)) := by
            ext θ
            have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
            dsimp only [balayageIntegral]
            rw [dif_pos hwc, dif_pos hwc]
            have : ∫ x : H, (a • f).toContinuousMap x ∂(balayageMeasure hH hcapH hwc) =
                a * ∫ x : H, f.toContinuousMap x ∂(balayageMeasure hH hcapH hwc) := by
              change ∫ x : H, a * f x ∂(balayageMeasure hH hcapH hwc) = _
              exact integral_const_mul a _
            rw [this]; ring
          rw [hrew, intervalIntegral.integral_const_mul]; ring
        monotone' := fun f₁ f₂ hle => by
          have hci : ∀ g : C(H, ℝ), IntervalIntegrable
              (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH g (circleMap 0 R_c θ)) volume 0 (2 * Real.pi) := fun g =>
            (hw_cont.mul ((continuousOn_balayageIntegral hH hcapH g).comp_continuous
              (continuous_circleMap 0 R_c) hcm_compl)).intervalIntegrable _ _
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on (by positivity) (hci f₁.toContinuousMap)
              (hci f₂.toContinuousMap) fun θ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (hw_nn θ)
          have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
          dsimp only [balayageIntegral]
          rw [dif_pos hwc, dif_pos hwc]
          have hi1 : Integrable (fun x : H => f₁ x) (balayageMeasure hH hcapH hwc) :=
            f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun x : H => f₂ x) (balayageMeasure hH hcapH hwc) :=
            f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          exact integral_mono hi1 hi2 (fun x => hle x) }
  let Λp := mkFunc b_pos hb_pos_cont (fun θ => le_max_right _ _)
  let Λm := mkFunc b_neg hb_neg_cont (fun θ => le_max_right _ _)
  let σp : Measure H := RealRMK.rieszMeasure Λp
  let σm : Measure H := RealRMK.rieszMeasure Λm
  have hfin_σp : IsFiniteMeasure σp := by
    constructor
    let oneC : C_c(H, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    exact lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λp (f := oneC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top
  have hfin_σm : IsFiniteMeasure σm := by
    constructor
    let oneC : C_c(H, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    exact lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λm (f := oneC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)) ENNReal.ofReal_lt_top
  have hσp_int : ∀ f : C(H, ℝ), ∫ x : H, f x ∂σp =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b_pos θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ) := fun f =>
    RealRMK.integral_rieszMeasure Λp ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hσm_int : ∀ f : C(H, ℝ), ∫ x : H, f x ∂σm =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        b_neg θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ) := fun f =>
    RealRMK.integral_rieszMeasure Λm ⟨f, HasCompactSupport.of_compactSpace f⟩
  -- Apply Harnack domination (Lemma 2.1): σ± ≤ C_H • μ.toMeasure!
  set C_H := ((R_c + r) / (R_c - r)) * B
  have hCH_nn : 0 ≤ C_H := mul_nonneg (div_nonneg (by positivity) (by linarith)) hB_nn
  have hdom : ∀ (σ : Measure H) [IsFiniteMeasure σ] (w_fn : ℝ → ℝ), Continuous w_fn →
      (∀ θ, 0 ≤ w_fn θ) → (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), w_fn θ ≤ B) →
      (∀ f : C(H, ℝ), ∫ x : H, f x ∂σ = (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)) →
      σ ≤ ENNReal.ofReal C_H • μ.toMeasure := by
    intro σ _ w_fn hw_cont hw_nn hw_le hσ_int
    have : IsFiniteMeasure (ENNReal.ofReal C_H • μ.toMeasure) :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    refine measure_le_of_integral_le_continuous σ (ENNReal.ofReal C_H • μ.toMeasure) fun f hf => ?_
    rw [hσ_int f, integral_smul_measure, ENNReal.toReal_ofReal hCH_nn, smul_eq_mul]
    have hci : IntervalIntegrable (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ))
        volume 0 (2 * Real.pi) :=
      (hw_cont.mul ((continuousOn_balayageIntegral hH hcapH f).comp_continuous
        (continuous_circleMap 0 R_c) hcm_compl)).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hci
      intervalIntegrable_const (g := fun _ => C_H * ∫ x : H, f x ∂μ) fun θ hθ => ?_
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (C_H * ∫ x : H, f x ∂μ)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = C_H * ∫ x : H, f x ∂μ := by field_simp [Real.pi_pos.ne']
    · have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
      have hgt : r < ‖circleMap 0 R_c θ‖ := by rw [hcm_norm]; exact hRc_gt
      have hhar : ∫ x : H, f x ∂(balayageMeasure hH hcapH hwc) ≤
          ((R_c + r) / (R_c - r)) * ∫ x : H, f x ∂μ :=
        (harnack_balayage hH hcapH hr_pos hHr hgt hf).trans_eq (by rw [hcm_norm])
      dsimp only [balayageIntegral]
      rw [dif_pos hwc]
      have h1 : 0 ≤ ∫ x : H, f x ∂(balayageMeasure hH hcapH hwc) := integral_nonneg hf
      calc w_fn θ * ∫ x : H, f x ∂(balayageMeasure hH hcapH hwc)
          ≤ B * (((R_c + r) / (R_c - r)) * ∫ x : H, f x ∂μ) :=
            mul_le_mul (hw_le θ hθ) hhar h1 hB_nn
        _ = C_H * ∫ x : H, f x ∂μ := by dsimp [C_H]; ring
  have hσp_le : σp ≤ ENNReal.ofReal C_H • μ.toMeasure :=
    hdom σp b_pos hb_pos_cont (fun _ => le_max_right _ _) hb_pos_le hσp_int
  have hσm_le : σm ≤ ENNReal.ofReal C_H • μ.toMeasure :=
    hdom σm b_neg hb_neg_cont (fun _ => le_max_right _ _) hb_neg_le hσm_int
  -- Push forward σp, σm to ℂ!
  let σpC : Measure ℂ := σp.map ((↑) : H → ℂ)
  let σmC : Measure ℂ := σm.map ((↑) : H → ℂ)
  have hfin_σpC : IsFiniteMeasure σpC := Measure.isFiniteMeasure_map _ _
  have hfin_σmC : IsFiniteMeasure σmC := Measure.isFiniteMeasure_map _ _
  have hσpC_le : σpC ≤ ENNReal.ofReal C_H • μC := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change σp.map ((↑) : H → ℂ) s ≤ ENNReal.ofReal C_H * μ.toMeasure.map ((↑) : H → ℂ) s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.map_apply continuous_subtype_val.measurable hs]
    exact hσp_le _
  have hσmC_le : σmC ≤ ENNReal.ofReal C_H • μC := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change σm.map ((↑) : H → ℂ) s ≤ ENNReal.ofReal C_H * μ.toMeasure.map ((↑) : H → ℂ) s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.map_apply continuous_subtype_val.measurable hs]
    exact hσm_le _
  have hσpC_ac : σpC ≪ μC := Measure.AbsolutelyContinuous.mk fun s _ hs0 =>
    le_antisymm ((hσpC_le s).trans (by simp [hs0])) bot_le
  have hσmC_ac : σmC ≪ μC := Measure.AbsolutelyContinuous.mk fun s _ hs0 =>
    le_antisymm ((hσmC_le s).trans (by simp [hs0])) bot_le
  -- Bound Radon-Nikodym derivatives by C_H μC-a.e.
  have hrn_le : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ ≤ ENNReal.ofReal C_H • μC → τ ≪ μC →
      ∀ᵐ z ∂μC, τ.rnDeriv μC z ≤ ENNReal.ofReal C_H := by
    intro τ _ hle hac
    rw [ae_iff]
    set A := {z : ℂ | ¬τ.rnDeriv μC z ≤ ENNReal.ofReal C_H}
    let A_k : ℕ → Set ℂ := fun k => {z : ℂ | ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) ≤ τ.rnDeriv μC z}
    have hsub : A ⊆ ⋃ k : ℕ, A_k k := by
      intro z hz
      have hlt : ENNReal.ofReal C_H < τ.rnDeriv μC z := not_le.mp hz
      rw [Set.mem_iUnion]
      by_cases htop : τ.rnDeriv μC z = ⊤
      · exact ⟨0, by simp [A_k, htop]⟩
      · have hlt_r : C_H < (τ.rnDeriv μC z).toReal := by
          have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hlt
          rwa [ENNReal.toReal_ofReal hCH_nn] at this
        obtain ⟨k, hk⟩ := exists_nat_gt ((τ.rnDeriv μC z).toReal - C_H)⁻¹
        refine ⟨k, ?_⟩
        show ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) ≤ τ.rnDeriv μC z
        have hpos : 0 < (τ.rnDeriv μC z).toReal - C_H := sub_pos.mpr hlt_r
        have hinv : ((k : ℝ) + 1)⁻¹ < (τ.rnDeriv μC z).toReal - C_H := by
          have hk1 : ((τ.rnDeriv μC z).toReal - C_H)⁻¹ < (k : ℝ) + 1 := by linarith
          exact (inv_lt_comm₀ hpos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hk1
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hAk_meas : MeasurableSet (A_k k) := measurableSet_le measurable_const (Measure.measurable_rnDeriv τ μC)
    by_contra hne0
    have hlt_c : ENNReal.ofReal C_H < ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)])
    have hstrict : ENNReal.ofReal C_H * μC (A_k k) < ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) * μC (A_k k) := by
      rw [mul_comm _ (μC (A_k k)), mul_comm _ (μC (A_k k))]
      exact ENNReal.mul_lt_mul_right hne0 (measure_ne_top μC _) hlt_c
    have hge : ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) * μC (A_k k) ≤ τ (A_k k) := by
      have hwd := congr_arg (fun m : Measure ℂ => m (A_k k)) (Measure.withDensity_rnDeriv_eq τ μC hac)
      rw [withDensity_apply _ hAk_meas] at hwd
      rw [← hwd]
      calc ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) * μC (A_k k)
          = ∫⁻ _z in A_k k, ENNReal.ofReal (C_H + ((k : ℝ) + 1)⁻¹) ∂μC := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ z in A_k k, τ.rnDeriv μC z ∂μC :=
            setLIntegral_mono' hAk_meas fun z hz => hz
    have hle_k : τ (A_k k) ≤ ENNReal.ofReal C_H * μC (A_k k) := hle (A_k k)
    exact not_lt_of_ge (hge.trans hle_k) hstrict
  have hgp_ae := hrn_le σpC hσpC_le hσpC_ac
  have hgm_ae := hrn_le σmC hσmC_le hσmC_ac
  -- Equal total mass: σpC univ = σmC univ!
  have hmass_eq : σpC Set.univ = σmC Set.univ := by
    have h1 : (σpC Set.univ).toReal = (σp Set.univ).toReal := by
      dsimp [σpC]; rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
    have h2 : (σmC Set.univ).toReal = (σm Set.univ).toReal := by
      dsimp [σmC]; rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
    have h3 : (σp Set.univ).toReal - (σm Set.univ).toReal = 0 := by
      let oneF : C(H, ℝ) := ⟨fun _ => 1, continuous_const⟩
      have hp := hσp_int oneF
      have hm := hσm_int oneF
      have hp_l : ∫ x : H, oneF x ∂σp = (σp Set.univ).toReal := by
        dsimp only [oneF, ContinuousMap.coe_mk]; rw [integral_const, Measure.real, smul_eq_mul, mul_one]
      have hm_l : ∫ x : H, oneF x ∂σm = (σm Set.univ).toReal := by
        dsimp only [oneF, ContinuousMap.coe_mk]; rw [integral_const, Measure.real, smul_eq_mul, mul_one]
      rw [hp_l] at hp
      rw [hm_l] at hm
      have hbal1 : ∀ θ : ℝ, balayageIntegral hH hcapH oneF (circleMap 0 R_c θ) = 1 := fun θ => by
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        dsimp only [balayageIntegral]; rw [dif_pos hwc]
        dsimp only [oneF, ContinuousMap.coe_mk]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp_rw [hbal1, mul_one] at hp hm
      rw [hp, hm, ← mul_sub, ← intervalIntegral.integral_sub (hb_pos_cont.intervalIntegrable _ _)
        (hb_neg_cont.intervalIntegrable _ _)]
      have : (fun θ : ℝ => b_pos θ - b_neg θ) = b := by ext θ; exact (hb_split θ).symm
      rw [this, hb_int0, mul_zero]
    have h4 : (σpC Set.univ).toReal = (σmC Set.univ).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h4
  -- Step 4: Compute logPotential σpC z and logPotential σmC z for volume-a.e. z ∈ H!
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hsupp_μR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed μ)
  have hsupp_σpR : σpC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    le_antisymm ((hσpC_le _).trans (by simp [hsupp_μR])) bot_le
  have hsupp_σmR : σmC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    le_antisymm ((hσmC_le _).trans (by simp [hsupp_μR])) bot_le
  -- For EVERY z : ℂ, Integrable (log ‖z - ·‖) w.r.t. σ±C (since σ±C ≤ C_H • μC and Frostman gives Integrable w.r.t. μC!)
  have hint_σ : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ ≤ ENNReal.ofReal C_H • μC →
      ∀ z : ℂ, Integrable (fun s : ℂ => Real.log ‖z - s‖) τ := by
    intro τ _ hle z
    have hμ_int := (frostman_ge_everywhere hH hcapH z).2.1
    refine ⟨(Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂τ
        ≤ ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(ENNReal.ofReal C_H • μC) := lintegral_mono' hle le_rfl
      _ = ENNReal.ofReal C_H * ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂μC := by
            rw [lintegral_smul_measure, smul_eq_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_int.2
  -- Compute ∫⁻ logKernelENN D z s ∂σC for EVERY z ∈ H via monotone convergence of logKernelTrunc!
  have hkern_σ : ∀ (σ : Measure H) [IsFiniteMeasure σ] (w_fn : ℝ → ℝ), Continuous w_fn →
      (∀ θ, 0 ≤ w_fn θ) →
      (∀ f : C(H, ℝ), ∫ x : H, f x ∂σ = (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)) →
      ∀ z ∈ H,
        ∫⁻ s : ℂ, logKernelENN D z s ∂(σ.map ((↑) : H → ℂ)) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (w_fn θ) *
                (∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) ∂volume := by
    intro σ _ w_fn hw_cont hw_nn hσ_int z hz
    have hfin_map : IsFiniteMeasure (σ.map ((↑) : H → ℂ)) := Measure.isFiniteMeasure_map _ _
    have hsupp_map : (σ.map ((↑) : H → ℂ)) (closedBall (0 : ℂ) R)ᶜ = 0 := by
      rw [Measure.map_apply continuous_subtype_val.measurable isClosed_closedBall.isOpen_compl.measurableSet]
      have : ((↑) : H → ℂ) ⁻¹' (closedBall (0 : ℂ) R)ᶜ = ∅ := by
        ext ⟨x, hx⟩; simp [hHR hx]
      rw [this, measure_empty]
    have hsup_gen : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ (closedBall (0 : ℂ) R)ᶜ = 0 →
        ∫⁻ s : ℂ, logKernelENN D z s ∂τ =
          ⨆ n : ℕ, ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂τ) := by
      intro τ _ hsupp_τ
      have hmem : ∀ᵐ s ∂τ, s ∈ closedBall (0 : ℂ) R := by rw [ae_iff]; exact hsupp_τ
      have htrunc_nn : ∀ n : ℕ, ∀ᵐ s ∂τ, 0 ≤ logKernelTrunc D (n : ℝ) z s := fun n =>
        hmem.mono fun s hs => by
          unfold logKernelTrunc; split_ifs with heq
          · exact Nat.cast_nonneg n
          · refine le_min ?_ (Nat.cast_nonneg n)
            have hpos : 0 < ‖z - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
            have hzR : ‖z‖ ≤ R := by simpa using hHR hz
            have hsR : ‖s‖ ≤ R := by simpa using hs
            have hleD : ‖z - s‖ ≤ D := (norm_sub_le z s).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
            linarith [Real.log_le_log hpos hleD]
      have hpt : ∀ᵐ s ∂τ, logKernelENN D z s = ⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z s) :=
        hmem.mono fun s _ => by
          unfold logKernelENN logKernelTrunc; split_ifs with heq
          · refine (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).symm
            obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
            refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (n : ℝ)) N)
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hN
          · refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
            obtain ⟨N, hN⟩ := exists_nat_ge (Real.log D - Real.log ‖z - s‖)
            exact le_iSup_of_le N (by rw [min_eq_left hN])
      have hmono : Monotone (fun (n : ℕ) (s : ℂ) => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z s)) := by
        intro m n hmn s
        refine ENNReal.ofReal_le_ofReal ?_
        unfold logKernelTrunc; split_ifs
        · exact Nat.cast_le.mpr hmn
        · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
      have hmeas : ∀ n : ℕ, Measurable (fun s : ℂ => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z s)) :=
        fun n => ENNReal.measurable_ofReal.comp
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).measurable
      rw [lintegral_congr_ae hpt, lintegral_iSup hmeas hmono]
      congr 1; ext n
      have hcont_n : Continuous (fun s : ℂ => logKernelTrunc D (n : ℝ) z s) :=
        (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_n.continuousOn
      have hint_n : Integrable (fun s : ℂ => logKernelTrunc D (n : ℝ) z s) τ :=
        Integrable.mono' (integrable_const M) hcont_n.aestronglyMeasurable (hmem.mono fun s hs => hM s hs)
      exact (ofReal_integral_eq_lintegral_ofReal hint_n (htrunc_nn n)).symm
    rw [hsup_gen (σ.map ((↑) : H → ℂ)) hsupp_map]
    have hstep_n : ∀ n : ℕ,
        ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂(σ.map ((↑) : H → ℂ))) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (w_fn θ) *
                ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
                  ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) ∂volume := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_subtype_val)⟩
      have hmap_σ : ∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂(σ.map ((↑) : H → ℂ)) = ∫ x : H, g_n x ∂σ :=
        integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hmap_ν : ∀ θ : ℝ,
          ∫ s : ℂ, logKernelTrunc D (n : ℝ) z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) =
            balayageIntegral hH hcapH g_n (circleMap 0 R_c θ) := fun θ => by
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        dsimp only [balayageIntegral]
        rw [dif_pos hwc]
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      rw [hmap_σ, hσ_int g_n, intervalIntegral.integral_of_le (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcont_θ : Continuous (fun θ : ℝ => w_fn θ * balayageIntegral hH hcapH g_n (circleMap 0 R_c θ)) :=
        hw_cont.mul ((continuousOn_balayageIntegral hH hcapH g_n).comp_continuous
          (continuous_circleMap 0 R_c) hcm_compl)
      have hnn_θ : ∀ θ : ℝ, 0 ≤ w_fn θ * balayageIntegral hH hcapH g_n (circleMap 0 R_c θ) := fun θ => by
        refine mul_nonneg (hw_nn θ) ?_
        rw [← hmap_ν θ]
        refine integral_nonneg_of_ae ?_
        have hmem : ∀ᵐ s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))), s ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]
          exact measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        filter_upwards [hmem] with s hs
        dsimp only [Pi.zero_apply]
        unfold logKernelTrunc; split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          have hpos : 0 < ‖z - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          have hzR : ‖z‖ ≤ R := by simpa using hHR hz
          have hsR : ‖s‖ ≤ R := by simpa using hs
          have hleD : ‖z - s‖ ≤ D := (norm_sub_le z s).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
          linarith [Real.log_le_log hpos hleD]
      rw [ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc (Filter.Eventually.of_forall hnn_θ)]
      congr 1; ext θ
      rw [ENNReal.ofReal_mul (hw_nn θ), hmap_ν θ]
    simp_rw [hstep_n]
    rw [← ENNReal.mul_iSup]
    congr 1
    have hmeas_θ : ∀ n : ℕ, Measurable (fun θ : ℝ => ENNReal.ofReal (w_fn θ) *
        ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
          ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))))) := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_subtype_val)⟩
      have hrew : (fun θ : ℝ => ∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
            ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) =
          fun θ : ℝ => balayageIntegral hH hcapH g_n (circleMap 0 R_c θ) := by
        ext θ
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        dsimp only [balayageIntegral]
        rw [dif_pos hwc]
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hrew' : (fun θ : ℝ => ENNReal.ofReal (w_fn θ) *
            ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
              ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))))) =
          fun θ : ℝ => ENNReal.ofReal (w_fn θ) *
            ENNReal.ofReal (balayageIntegral hH hcapH g_n (circleMap 0 R_c θ)) := by
        ext θ; congr 2; exact congr_fun hrew θ
      rw [hrew']
      exact (ENNReal.measurable_ofReal.comp hw_cont.measurable).mul
        (ENNReal.measurable_ofReal.comp
          ((continuousOn_balayageIntegral hH hcapH g_n).comp_continuous
            (continuous_circleMap 0 R_c) hcm_compl).measurable)
    have hmono_θ : Monotone (fun (n : ℕ) (θ : ℝ) => ENNReal.ofReal (w_fn θ) *
        ENNReal.ofReal (∫ s : ℂ, logKernelTrunc D (n : ℝ) z s
          ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))))) := by
      intro m n hmn θ
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
      have hint_k : ∀ k : ℕ, Integrable (fun s : ℂ => logKernelTrunc D (k : ℝ) z s)
          (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) := fun k => by
        have hcont_k : Continuous (fun s : ℂ => logKernelTrunc D (k : ℝ) z s) :=
          (continuous_logKernelTrunc D (k : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_k.continuousOn
        have hmem : ∀ᵐ s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))), s ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]
          exact measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        exact Integrable.mono' (integrable_const M) hcont_k.aestronglyMeasurable (hmem.mono fun s hs => hM s hs)
      refine integral_mono (hint_k m) (hint_k n) fun s => ?_
      unfold logKernelTrunc; split_ifs
      · exact Nat.cast_le.mpr hmn
      · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    rw [← lintegral_iSup hmeas_θ hmono_θ]
    congr 1; ext θ
    rw [← ENNReal.mul_iSup]
    congr 1
    exact (hsup_gen _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
      (toComplexMeasure_compl_eq_zero hH.isClosed _))).symm
  -- By Fubini on Ioc 0 (2π) × H, for volume.restrict H-a.e. z, for a.e. θ ∈ Ioc 0 (2π):
  -- logPotential ν_{circleMap 0 R_c θ}C z = Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc H (circleMap 0 R_c θ)!
  have hae_z_θ : ∀ᵐ z ∂(volume.restrict H),
      ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) z =
          Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ) := by
    have hmeas_U_pair : Measurable (fun p : ℝ × ℂ =>
        logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))) p.2) := by
      -- Prove measurability of (θ, z) ↦ logPotential ν_{w(θ)}C z on ℝ × ℂ via continuous truncated log!
      have hlim_tr : ∀ p : ℝ × ℂ,
          Tendsto (fun n : ℕ => ∫ s : ℂ, (if p.2 = s then -(n : ℝ) else max (-(n : ℝ)) (Real.log ‖p.2 - s‖))
            ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))))
            atTop (𝓝 (logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))) p.2)) := by
        intro ⟨θ, z⟩
        set νθ := toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))
        have hsupp_ν : νθ (closedBall (0 : ℂ) R)ᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        have hInt : Integrable (fun s : ℂ => Real.log ‖z - s‖) νθ := by
          by_cases hzw : z = circleMap 0 R_c θ
          · subst hzw
            have hcont : ContinuousOn (fun s : ℂ => Real.log ‖circleMap 0 R_c θ - s‖) H := fun s hs => by
              have hne : ‖circleMap 0 R_c θ - s‖ ≠ 0 :=
                norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hcm_compl θ (h ▸ hs))
              have hnorm_s : ContinuousAt (fun x : ℂ => ‖circleMap 0 R_c θ - x‖) s :=
                (continuousAt_const.sub continuousAt_id).norm
              exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ‖circleMap 0 R_c θ - x‖)
                (Real.continuousAt_log hne) hnorm_s).continuousWithinAt
            obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn hcont
            have hmem : ∀ᵐ s ∂νθ, s ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed _
            exact Integrable.mono' (integrable_const M)
              (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable
              (hmem.mono fun s hs => hM s hs)
          · exact (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).2.1
        have hsing : νθ {z} = 0 := by
          by_cases hzw : z = circleMap 0 R_c θ
          · subst hzw
            exact measure_mono_null (Set.singleton_subset_iff.mpr (hcm_compl θ))
              (toComplexMeasure_compl_eq_zero hH.isClosed _)
          · exact (integrable_and_eq_of_logPotentialEReal_ne_bot νθ hsupp_ν
              (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).1).2.1
        have hae_ne : ∀ᵐ s ∂νθ, z ≠ s := by
          rw [ae_iff]; have : {s : ℂ | ¬z ≠ s} = {z} := by ext s; simp [eq_comm]
          rwa [this]
        refine tendsto_integral_of_dominated_convergence (fun s => |Real.log ‖z - s‖| + 1)
          (fun n => (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id)
            measurable_const (measurable_const.max (Real.measurable_log.comp
              (measurable_const.sub measurable_id).norm))).aestronglyMeasurable)
          (hInt.abs.add (integrable_const 1))
          (fun n => hae_ne.mono fun s hs => ?_)
          (hae_ne.mono fun s hs => ?_)
        · rw [if_neg hs, Real.norm_eq_abs, abs_le]
          rcases le_total (-(n : ℝ)) (Real.log ‖z - s‖) with h | h
          · rw [max_eq_right h]; constructor <;> linarith [neg_abs_le (Real.log ‖z - s‖), le_abs_self (Real.log ‖z - s‖)]
          · rw [max_eq_left h]
            have hnn : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
            constructor <;> linarith [neg_abs_le (Real.log ‖z - s‖), le_abs_self (Real.log ‖z - s‖)]
        · obtain ⟨N, hN⟩ := exists_nat_ge (-Real.log ‖z - s‖)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          rw [if_neg hs]
          exact max_eq_right (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)
      refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hlim_tr)
      -- Each truncated integral is jointly continuous in (θ, z)!
      refine Continuous.measurable ?_
      rw [continuous_iff_continuousAt]
      rintro ⟨θ₁, z₁⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      let h_fn : ℂ × H → ℝ := fun q => if q.1 = q.2.1 then -(n : ℝ) else max (-(n : ℝ)) (Real.log ‖q.1 - q.2.1‖)
      have hh_cont : Continuous h_fn := by
        rw [continuous_iff_continuousAt]
        rintro ⟨z₀, x₀⟩
        by_cases hzx : z₀ = x₀.1
        · subst hzx
          have hball : ∀ q : ℂ × H, ‖q.1 - q.2.1‖ < Real.exp (-(n : ℝ)) → h_fn q = -(n : ℝ) := fun q hq => by
            dsimp [h_fn]
            split_ifs with h0
            · rfl
            · have hpos : 0 < ‖q.1 - q.2.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
              have hlog := Real.log_lt_log hpos hq
              rw [Real.log_exp] at hlog
              exact max_eq_left hlog.le
          have hev : h_fn =ᶠ[𝓝 (x₀.1, x₀)] fun _ => -(n : ℝ) := by
            have hopen : IsOpen {q : ℂ × H | ‖q.1 - q.2.1‖ < Real.exp (-(n : ℝ))} :=
              isOpen_lt (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)).norm continuous_const
            have hmem : (x₀.1, x₀) ∈ {q : ℂ × H | ‖q.1 - q.2.1‖ < Real.exp (-(n : ℝ))} := by
              simp [Real.exp_pos]
            filter_upwards [hopen.mem_nhds hmem] with q hq
            exact hball q hq
          exact continuousAt_const.congr hev.symm
        · have hne : ‖z₀ - x₀.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx)
          have hopen : IsOpen {q : ℂ × H | q.1 ≠ q.2.1} :=
            isOpen_ne_fun continuous_fst (continuous_subtype_val.comp continuous_snd)
          have hev : h_fn =ᶠ[𝓝 (z₀, x₀)] fun q : ℂ × H => max (-(n : ℝ)) (Real.log ‖q.1 - q.2.1‖) := by
            filter_upwards [hopen.mem_nhds hzx] with q hq
            dsimp [h_fn]; rw [if_neg hq]
          have hnorm_q : ContinuousAt (fun q : ℂ × H => ‖q.1 - q.2.1‖) (z₀, x₀) :=
            (continuousAt_fst.sub (continuous_subtype_val.continuousAt.comp continuousAt_snd)).norm
          have hlog_q : ContinuousAt (fun q : ℂ × H => Real.log ‖q.1 - q.2.1‖) (z₀, x₀) :=
            ContinuousAt.comp (g := Real.log) (f := fun q : ℂ × H => ‖q.1 - q.2.1‖)
              (Real.continuousAt_log hne) hnorm_q
          exact ContinuousAt.congr (continuousAt_const.max hlog_q) hev.symm
      have hunif : ∃ δ₁ > 0, ∀ z : ℂ, dist z z₁ < δ₁ → ∀ x : H, |h_fn (z, x) - h_fn (z₁, x)| < ε / 2 := by
        have huc := ((isCompact_closedBall z₁ 1).prod isCompact_univ).uniformContinuousOn_of_continuous hh_cont.continuousOn
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity) with ⟨δ₁, hδ₁, hδ₁_u⟩
        refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun z hz x => ?_⟩
        have hz_cb : z ∈ closedBall z₁ 1 := by
          rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hz (min_le_right _ _)).le
        have hdp : dist (z, x) (z₁, x) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact lt_of_lt_of_le hz (min_le_left _ _)
        simpa [Real.dist_eq] using hδ₁_u (z, x) ⟨hz_cb, trivial⟩ (z₁, x) ⟨mem_closedBall_self zero_le_one, trivial⟩ hdp
      rcases hunif with ⟨δ₁, hδ₁, hδ₁_bd⟩
      let g₁ : C(H, ℝ) := ⟨fun x => h_fn (z₁, x), hh_cont.comp (continuous_const.prodMk continuous_id)⟩
      have hθ_cont : Continuous (fun θ : ℝ => balayageIntegral hH hcapH g₁ (circleMap 0 R_c θ)) :=
        (continuousOn_balayageIntegral hH hcapH g₁).comp_continuous (continuous_circleMap 0 R_c) hcm_compl
      rcases Metric.continuousAt_iff.mp (hθ_cont.continuousAt (x := θ₁)) (ε / 2) (by positivity) with ⟨δ₂, hδ₂, hδ₂_bd⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨θ, z⟩ hp => ?_⟩
      have hθ_d : dist θ θ₁ < δ₂ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_right _ _))
      have hz_d : dist z z₁ < δ₁ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_left _ _))
      have hmap_eq : ∀ (θ' : ℝ) (z' : ℂ),
          ∫ s : ℂ, (if z' = s then -(n : ℝ) else max (-(n : ℝ)) (Real.log ‖z' - s‖))
            ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ'))) =
          ∫ x : H, h_fn (z', x) ∂(balayageMeasure hH hcapH (hcm_compl θ')) := fun θ' z' => by
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
            (measurable_const.max (Real.measurable_log.comp (measurable_const.sub measurable_id).norm))).aestronglyMeasurable
      rw [Real.dist_eq, hmap_eq θ z, hmap_eq θ₁ z₁]
      have hi_z : Integrable (fun x : H => h_fn (z, x)) (balayageMeasure hH hcapH (hcm_compl θ)) :=
        (hh_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi_z₁ : Integrable (fun x : H => h_fn (z₁, x)) (balayageMeasure hH hcapH (hcm_compl θ)) :=
        g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpart1 : |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
          (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ)))| ≤ ε / 2 := by
        rw [← integral_sub hi_z hi_z₁, ← Real.norm_eq_abs]
        calc ‖∫ x : H, (h_fn (z, x) - h_fn (z₁, x)) ∂(balayageMeasure hH hcapH (hcm_compl θ))‖
            ≤ ∫ _x : H, (ε / 2) ∂(balayageMeasure hH hcapH (hcm_compl θ)) :=
              norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs]; exact (hδ₁_bd z hz_d x).le)
          _ = ε / 2 := by simp
      have hpart2 : |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
          (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ₁)))| < ε / 2 := by
        have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
        have hwc₁ : circleMap 0 R_c θ₁ ∈ (polyHull K)ᶜ := hcm_compl θ₁
        have h2 := hδ₂_bd hθ_d
        dsimp only [balayageIntegral] at h2
        rw [dif_pos hwc, dif_pos hwc₁, Real.dist_eq] at h2
        exact h2
      calc |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
            (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ₁)))|
          ≤ |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
              (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ)))| +
            |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ))) -
              (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcapH (hcm_compl θ₁)))| := abs_sub_le _ _ _
        _ < ε := by linarith
    have hmeas_rhs : Measurable (fun p : ℝ × ℂ =>
        Real.log ‖p.2 - circleMap 0 R_c p.1‖ - greenFunc hH hcapH (circleMap 0 R_c p.1)) := by
      have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
        have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
          unfold greenFunc
          exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
        exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
      exact (Real.measurable_log.comp (measurable_snd.sub ((continuous_circleMap 0 R_c).measurable.comp measurable_fst)).norm).sub
        (hcont_g.measurable.comp measurable_fst)
    let Bad : Set (ℝ × ℂ) := {p | logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl p.1))) p.2 ≠
        Real.log ‖p.2 - circleMap 0 R_c p.1‖ - greenFunc hH hcapH (circleMap 0 R_c p.1)}
    have hBad_meas : MeasurableSet Bad := (measurableSet_eq_fun hmeas_U_pair hmeas_rhs).compl
    have hBad_zero : ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (volume.restrict H)) Bad = 0 := by
      rw [Measure.prod_apply hBad_meas]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hBad_meas) |>.mpr ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      exact ae_iff.mp (balayage_potential_ae_eq_volume hH hcapH (hcm_compl θ))
    have hBad_swap : ((volume.restrict H).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) (Prod.swap ⁻¹' Bad) = 0 := by
      rw [← Measure.map_apply measurable_swap hBad_meas, Measure.prod_swap, hBad_zero]
    have hBad_swap_ae : ∀ᵐ q : ℂ × ℝ ∂((volume.restrict H).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))),
        q ∉ Prod.swap ⁻¹' Bad := by
      rw [ae_iff]
      have hset : {q : ℂ × ℝ | ¬q ∉ Prod.swap ⁻¹' Bad} = Prod.swap ⁻¹' Bad := by ext q; simp
      rw [hset]
      exact hBad_swap
    have hswap := Measure.ae_ae_of_ae_prod hBad_swap_ae
    filter_upwards [hswap] with z hz
    filter_upwards [hz] with θ hθ
    exact not_not.mp hθ
  -- Evaluate logPotential σpC z - logPotential σmC z = (1 - P.eval z).re for volume.restrict H-a.e. z!
  have hpot_diff_ae : ∀ᵐ z ∂(volume.restrict H),
      logPotential σpC z - logPotential σmC z = (1 - P.eval z).re := by
    have hσ_pot_eval : ∀ (σ : Measure H) [IsFiniteMeasure σ] (w_fn : ℝ → ℝ), Continuous w_fn →
        (∀ θ, 0 ≤ w_fn θ) →
        (∀ f : C(H, ℝ), ∫ x : H, f x ∂σ = (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ * balayageIntegral hH hcapH f (circleMap 0 R_c θ)) →
        σ.map ((↑) : H → ℂ) ≤ ENNReal.ofReal C_H • μC →
        ∀ z ∈ H,
          (∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
            logPotential (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) z =
              Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) →
          logPotential (σ.map ((↑) : H → ℂ)) z =
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      intro σ _ w_fn hw_cont hw_nn hσ_int hle z hz hae_θ
      have hfin_map : IsFiniteMeasure (σ.map ((↑) : H → ℂ)) := Measure.isFiniteMeasure_map _ _
      have hsupp_map : (σ.map ((↑) : H → ℂ)) (closedBall (0 : ℂ) R)ᶜ = 0 :=
        le_antisymm ((hle _).trans (by simp [hsupp_μR])) bot_le
      have hint_z := hint_σ (σ.map ((↑) : H → ℂ)) hle z
      have hnb_z : logPotentialEReal (σ.map ((↑) : H → ℂ)) z ≠ ⊥ := by
        rw [logPotentialEReal_ne_bot_iff _ hsupp_map z]
        have hsing : (σ.map ((↑) : H → ℂ)) {z} = 0 := by
          have hμ_sing : μC {z} = 0 :=
            (integrable_and_eq_of_logPotentialEReal_ne_bot μC hsupp_μR
              (frostman_ge_everywhere hH hcapH z).1).2.1
          exact le_antisymm ((hle {z}).trans (by simp [hμ_sing])) bot_le
        have hae_ne : ∀ᵐ s ∂(σ.map ((↑) : H → ℂ)), z ≠ s := by
          rw [ae_iff]; have : {s : ℂ | ¬z ≠ s} = {z} := by ext s; simp [eq_comm]
          rwa [this]
        have hle_inv : ∫⁻ s : ℂ, logInvPosENN z s ∂(σ.map ((↑) : H → ℂ)) ≤
            ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(σ.map ((↑) : H → ℂ)) := by
          refine lintegral_mono_ae (hae_ne.mono fun s hs => ?_)
          simp only [logInvPosENN, hs, ↓reduceIte, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
        exact ne_of_lt (lt_of_le_of_lt hle_inv hint_z.2)
      have hzR : ‖z‖ ≤ R := by simpa using hHR hz
      have hrep := logPotentialEReal_eq_sub_lintegral_logKernelENN (σ.map ((↑) : H → ℂ)) hsupp_map (M := R) hzR
      simp only [max_self] at hrep
      have heq_z := (integrable_and_eq_of_logPotentialEReal_ne_bot _ hsupp_map hnb_z).2.2
      rw [heq_z] at hrep
      set Kval := ∫⁻ s : ℂ, logKernelENN D z s ∂(σ.map ((↑) : H → ℂ))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hrep
        exact EReal.coe_ne_bot _ hrep
      rw [ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep
      -- Compute Kval using hkern_σ and hae_θ!
      have hK_eq := hkern_σ σ w_fn hw_cont hw_nn hσ_int z hz
      have hK_θ_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          ENNReal.ofReal (w_fn θ) *
            (∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))) =
          ENNReal.ofReal (w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)))) := by
        filter_upwards [hae_θ] with θ hθ
        have hsupp_θ : toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)) (closedBall (0 : ℂ) R)ᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        have hzw : z ≠ circleMap 0 R_c θ := fun h => hcm_compl θ (h ▸ hz)
        have hnb_θ := (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).1
        have hrep_θ := logPotentialEReal_eq_sub_lintegral_logKernelENN
          (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) hsupp_θ (M := R) hzR
        simp only [max_self, measure_univ, ENNReal.toReal_one, one_mul] at hrep_θ
        rw [(integrable_and_eq_of_logPotentialEReal_ne_bot _ hsupp_θ hnb_θ).2.2, hθ] at hrep_θ
        set Kθ := ∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))
        have hKθ_nt : Kθ ≠ ⊤ := by
          intro htop
          rw [htop, EReal.coe_ennreal_top] at hrep_θ
          have hbot : (↑(Real.log (2 * max R 1)) : EReal) - ⊤ = ⊥ := by
            rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
          rw [hbot] at hrep_θ
          exact EReal.coe_ne_bot _ hrep_θ
        rw [ereal_coe_ennreal_eq_toReal hKθ_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep_θ
        have hKθ_val : Kθ.toReal = Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          linarith
        rw [← ENNReal.ofReal_toReal hKθ_nt, hKθ_val, ← ENNReal.ofReal_mul (hw_nn θ)]
      rw [lintegral_congr_ae hK_θ_ae] at hK_eq
      have hcont_fn : Continuous (fun θ : ℝ =>
          w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)))) := by
        have hcont_log := hcont_log_z z hz
        have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
            unfold greenFunc
            exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
          exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
        exact hw_cont.mul (continuous_const.sub (hcont_log.sub hcont_g))
      have hnn_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          0 ≤ w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) := by
        filter_upwards [hae_θ] with θ hθ
        refine mul_nonneg (hw_nn θ) ?_
        have hsupp_θ : toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)) (closedBall (0 : ℂ) R)ᶜ = 0 :=
          measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed _)
        have hzw : z ≠ circleMap 0 R_c θ := fun h => hcm_compl θ (h ▸ hz)
        have hnb_θ := (balayage_potential_ge hH hcapH (hcm_compl θ) hzw).1
        have hrep_θ := logPotentialEReal_eq_sub_lintegral_logKernelENN
          (toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ))) hsupp_θ (M := R) hzR
        simp only [max_self, measure_univ, ENNReal.toReal_one, one_mul] at hrep_θ
        rw [(integrable_and_eq_of_logPotentialEReal_ne_bot _ hsupp_θ hnb_θ).2.2, hθ] at hrep_θ
        set Kθ := ∫⁻ s : ℂ, logKernelENN D z s ∂(toComplexMeasure (balayageMeasure hH hcapH (hcm_compl θ)))
        have hKθ_nt : Kθ ≠ ⊤ := by
          intro htop
          rw [htop, EReal.coe_ennreal_top] at hrep_θ
          have hbot : (↑(Real.log (2 * max R 1)) : EReal) - ⊤ = ⊥ := by
            rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
          rw [hbot] at hrep_θ
          exact EReal.coe_ne_bot _ hrep_θ
        rw [ereal_coe_ennreal_eq_toReal hKθ_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep_θ
        linarith [ENNReal.toReal_nonneg (a := Kθ)]
      rw [← ofReal_integral_eq_lintegral_ofReal hcont_fn.integrableOn_Ioc hnn_ae,
        ← ENNReal.ofReal_mul (by positivity)] at hK_eq
      have hK_toReal : Kval.toReal = (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) := by
        have hnn_int : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi),
            w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) ∂volume :=
          mul_nonneg (by positivity) (integral_nonneg_of_ae hnn_ae)
        have htr := congr_arg ENNReal.toReal hK_eq
        rw [ENNReal.toReal_ofReal hnn_int] at htr
        rw [htr, intervalIntegral.integral_of_le (by positivity)]
      -- Also evaluate (σ.map Subtype.val univ).toReal = (2π)⁻¹ * ∫_0^{2π} w_fn θ dθ!
      have hmass_val : ((σ.map ((↑) : H → ℂ)) Set.univ).toReal =
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ := by
        rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
        let oneF : C(H, ℝ) := ⟨fun _ => 1, continuous_const⟩
        have h1 := hσ_int oneF
        have h1_l : ∫ x : H, oneF x ∂σ = (σ Set.univ).toReal := by
          dsimp only [oneF, ContinuousMap.coe_mk]; rw [integral_const, Measure.real, smul_eq_mul, mul_one]
        rw [h1_l] at h1
        have hbal1 : ∀ θ : ℝ, balayageIntegral hH hcapH oneF (circleMap 0 R_c θ) = 1 := fun θ => by
          have hwc : circleMap 0 R_c θ ∈ (polyHull K)ᶜ := hcm_compl θ
          dsimp only [balayageIntegral]; rw [dif_pos hwc]
          dsimp only [oneF, ContinuousMap.coe_mk]
          rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
        simp_rw [hbal1, mul_one] at h1
        exact h1
      have hcont_sub : Continuous (fun θ : ℝ =>
          w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) := by
        have hcont_log := hcont_log_z z hz
        have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
            unfold greenFunc
            exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
          exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
        exact hw_cont.mul (hcont_log.sub hcont_g)
      have hsplit_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w_fn θ) * Real.log D -
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
        have hrew : (fun θ : ℝ => w_fn θ * (Real.log D - (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)))) =
            fun θ : ℝ => w_fn θ * Real.log D - w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
          ext θ; ring
        have hi1 : IntervalIntegrable (fun θ : ℝ => w_fn θ * Real.log D) volume 0 (2 * Real.pi) :=
          (hw_cont.mul continuous_const).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun θ : ℝ =>
            w_fn θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) volume 0 (2 * Real.pi) :=
          hcont_sub.intervalIntegrable _ _
        rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const]
      rw [hrep, hK_toReal, hsplit_int, hmass_val]
      ring
    filter_upwards [ae_restrict_mem hH.measurableSet, hae_z_θ] with z hz hae_θ
    rw [hσ_pot_eval σp b_pos hb_pos_cont (fun _ => le_max_right _ _) hσp_int hσpC_le z hz hae_θ,
      hσ_pot_eval σm b_neg hb_neg_cont (fun _ => le_max_right _ _) hσm_int hσmC_le z hz hae_θ,
      ← mul_sub]
    have hcont_sub : Continuous (fun θ : ℝ =>
        Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      have hcont_log := hcont_log_z z hz
      have hcont_g : Continuous (fun θ : ℝ => greenFunc hH hcapH (circleMap 0 R_c θ)) := by
        have h1 : ContinuousOn (greenFunc hH hcapH) Hᶜ := by
          unfold greenFunc
          exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
        exact h1.comp_continuous (continuous_circleMap 0 R_c) hcm_compl
      exact hcont_log.sub hcont_g
    have hi_p : IntervalIntegrable (fun θ : ℝ =>
        b_pos θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) volume 0 (2 * Real.pi) :=
      (hb_pos_cont.mul hcont_sub).intervalIntegrable _ _
    have hi_m : IntervalIntegrable (fun θ : ℝ =>
        b_neg θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) volume 0 (2 * Real.pi) :=
      (hb_neg_cont.mul hcont_sub).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi_p hi_m]
    have hrew : (fun θ : ℝ =>
        b_pos θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) -
        b_neg θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ))) =
        fun θ : ℝ => b θ * (Real.log ‖z - circleMap 0 R_c θ‖ - greenFunc hH hcapH (circleMap 0 R_c θ)) := by
      ext θ; rw [hb_split θ]; ring
    rw [hrew]
    exact hfull_eval z hz
  -- Step 5: Construct ρ_t for any t > 0 with t * (C_H + 1) < 1!
  refine ⟨C_H, hCH_nn, fun t ht_pos ht_lt => ?_⟩
  let gp : ℂ → ℝ := fun z => (σpC.rnDeriv μC z).toReal
  let gm : ℂ → ℝ := fun z => (σmC.rnDeriv μC z).toReal
  have hgp_meas : Measurable gp := (Measure.measurable_rnDeriv σpC μC).ennreal_toReal
  have hgm_meas : Measurable gm := (Measure.measurable_rnDeriv σmC μC).ennreal_toReal
  have hσpC_wd : μC.withDensity (fun z => ENNReal.ofReal (gp z)) = σpC := by
    have h1 := Measure.withDensity_rnDeriv_eq σpC μC hσpC_ac
    rw [← h1]
    refine withDensity_congr_ae ?_
    filter_upwards [hgp_ae] with z hz
    have hnt : σpC.rnDeriv μC z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)
    exact ENNReal.ofReal_toReal hnt
  have hσmC_wd : μC.withDensity (fun z => ENNReal.ofReal (gm z)) = σmC := by
    have h1 := Measure.withDensity_rnDeriv_eq σmC μC hσmC_ac
    rw [← h1]
    refine withDensity_congr_ae ?_
    filter_upwards [hgm_ae] with z hz
    have hnt : σmC.rnDeriv μC z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)
    exact ENNReal.ofReal_toReal hnt
  have hg_bounds : ∀ᵐ z ∂μC, 0 ≤ gp z ∧ gp z ≤ C_H ∧ 0 ≤ gm z ∧ gm z ≤ C_H := by
    filter_upwards [hgp_ae, hgm_ae] with z hzp hzm
    refine ⟨ENNReal.toReal_nonneg, ?_, ENNReal.toReal_nonneg, ?_⟩
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hzp).trans_eq (ENNReal.toReal_ofReal hCH_nn)
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hzm).trans_eq (ENNReal.toReal_ofReal hCH_nn)
  let dens : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (max 0 (1 + t * (gp z - gm z)))
  have hdens_meas : Measurable dens :=
    ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_const.add (measurable_const.mul (hgp_meas.sub hgm_meas))))
  let ρC : Measure ℂ := μC.withDensity dens
  -- Key measure identity: ρC + ENNReal.ofReal t • σmC = μC + ENNReal.ofReal t • σpC!
  have hmeas_id : ρC + ENNReal.ofReal t • σmC = μC + ENNReal.ofReal t • σpC := by
    have hsmul_wd : ∀ (f : ℂ → ℝ≥0∞),
        ENNReal.ofReal t • μC.withDensity f = μC.withDensity (fun z => ENNReal.ofReal t * f z) := fun f => by
      refine Measure.ext fun s hs => ?_
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ENNReal.ofReal t • σmC = μC.withDensity (fun z => ENNReal.ofReal t * ENNReal.ofReal (gm z)) := by
      rw [← hσmC_wd, hsmul_wd]
    have h2 : ENNReal.ofReal t • σpC = μC.withDensity (fun z => ENNReal.ofReal t * ENNReal.ofReal (gp z)) := by
      rw [← hσpC_wd, hsmul_wd]
    have hμ_wd : μC = μC.withDensity (fun _ => 1) := (withDensity_one (μ := μC)).symm
    rw [h1, h2]
    conv_rhs => arg 1; rw [hμ_wd]
    rw [← withDensity_add_left hdens_meas, ← withDensity_add_left measurable_const]
    refine withDensity_congr_ae ?_
    filter_upwards [hg_bounds] with z ⟨h0p, hCp, h0m, hCm⟩
    have hpos_d : 0 ≤ 1 + t * (gp z - gm z) := by nlinarith
    dsimp [dens]
    rw [max_eq_right hpos_d, ← ENNReal.ofReal_mul ht_pos.le, ← ENNReal.ofReal_mul ht_pos.le,
      ← ENNReal.ofReal_add hpos_d (mul_nonneg ht_pos.le h0m),
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg ht_pos.le h0p)]
    congr 1; ring
  have hρC_prob : IsProbabilityMeasure ρC := by
    constructor
    have h1 := congr_arg (fun m : Measure ℂ => m Set.univ) hmeas_id
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ] at h1
    rw [hmass_eq] at h1
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp h1
  have hρC_K : ρC Kᶜ = 0 := by
    have h1 := congr_arg (fun m : Measure ℂ => m Kᶜ) hmeas_id
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h1
    have hμK : μC Kᶜ = 0 := hpoly.2.1
    have hσpK : σpC Kᶜ = 0 := le_antisymm ((hσpC_le Kᶜ).trans (by simp [hμK])) bot_le
    rw [hμK, hσpK, mul_zero, add_zero] at h1
    exact (add_eq_zero.mp h1).1
  -- Pull back ρC to ρ : ProbabilityMeasure K!
  have hinjK : MeasurableEmbedding ((↑) : K → ℂ) :=
    hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  let ρ : ProbabilityMeasure K :=
    ⟨ρC.comap ((↑) : K → ℂ), by
      constructor
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinjK.measurableSet_image.mpr hs)
        _ MeasurableSet.univ]
      simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
      have h1 := measure_add_measure_compl hK.measurableSet (μ := ρC)
      rw [hρC_K, add_zero, measure_univ] at h1
      exact h1⟩
  have hρ_C : toComplexMeasure ρ = ρC := by
    refine Measure.ext fun s hs => ?_
    change Measure.map ((↑) : K → ℂ) (ρC.comap ((↑) : K → ℂ)) s = ρC s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.comap_apply _ Subtype.val_injective (fun u hu => hinjK.measurableSet_image.mpr hu)
        _ (continuous_subtype_val.measurable hs)]
    have himg : ((↑) : K → ℂ) '' (((↑) : K → ℂ) ⁻¹' s) = s ∩ K := by ext z; simp [and_comm]
    rw [himg]
    have hdiff : ρC (s \ K) = 0 := measure_mono_null (fun z hz => hz.2) hρC_K
    have hunion : s = (s ∩ K) ∪ (s \ K) := (Set.inter_union_sdiff s K).symm
    have hdisj : Disjoint (s ∩ K) (s \ K) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_rhs => rw [hunion, measure_union hdisj (hs.diff hK.measurableSet), hdiff, add_zero]
  -- Potential identity for EVERY z : ℂ!
  have hpot_all : ∀ z : ℂ, logPotential ρC z = logPotential μC z + t * (logPotential σpC z - logPotential σmC z) := by
    intro z
    have hint_μ := (frostman_ge_everywhere hH hcapH z).2.1
    have hint_σp := hint_σ σpC hσpC_le z
    have hint_σm := hint_σ σmC hσmC_le z
    have hint_ρ : Integrable (fun s : ℂ => Real.log ‖z - s‖) ρC := by
      refine ⟨(Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂ρC
          ≤ ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(ρC + ENNReal.ofReal t • σmC) :=
            lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
        _ = ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂(μC + ENNReal.ofReal t • σpC) := by rw [hmeas_id]
        _ = (∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂μC) + ENNReal.ofReal t * ∫⁻ s : ℂ, ‖Real.log ‖z - s‖‖ₑ ∂σpC := by
            rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hint_μ.2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_σp.2⟩
    have hsmul_int : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ],
        Integrable (fun s : ℂ => Real.log ‖z - s‖) τ →
        Integrable (fun s : ℂ => Real.log ‖z - s‖) (ENNReal.ofReal t • τ) := fun τ _ hi =>
      hi.smul_measure ENNReal.ofReal_ne_top
    have hlhs := integral_add_measure hint_ρ (hsmul_int σmC hint_σm)
    have hrhs := integral_add_measure hint_μ (hsmul_int σpC hint_σp)
    rw [hmeas_id] at hlhs
    have heq := hlhs.symm.trans hrhs
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht_pos.le, smul_eq_mul, smul_eq_mul] at heq
    unfold logPotential; linarith
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ_C]
    filter_upwards [hpot_diff_ae] with z hz
    rw [hpot_all z, hz]
  · intro w hw
    rw [hρ_C, hpot_all w, add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
    have habs_le : |logPotential σpC w - logPotential σmC w| ≤
        (2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by
      have hbd_τ : ∀ (τ : Measure ℂ) [IsFiniteMeasure τ], τ ≤ ENNReal.ofReal C_H • μC →
          |logPotential τ w| ≤ C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := fun τ _ hle => by
        have hint_μ_abs : Integrable (fun s : ℂ => |Real.log ‖w - s‖|) μC :=
          (frostman_ge_everywhere hH hcapH w).2.1.abs
        have hint_τ_abs : Integrable (fun s : ℂ => |Real.log ‖w - s‖|) τ :=
          (hint_σ τ hle w).abs
        have h1 : |logPotential τ w| ≤ ∫ s : ℂ, |Real.log ‖w - s‖| ∂τ := by
          unfold logPotential; rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        have h2 : ∫ s : ℂ, |Real.log ‖w - s‖| ∂τ ≤ C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by
          have hlin1 := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hint_τ_abs.aestronglyMeasurable
          have hlin2 := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            hint_μ_abs.aestronglyMeasurable
          rw [hlin1, hlin2]
          have hlin_le : ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂τ ≤
              ENNReal.ofReal C_H * ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂μC := by
            calc ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂τ
                ≤ ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂(ENNReal.ofReal C_H • μC) := lintegral_mono' hle le_rfl
              _ = ENNReal.ofReal C_H * ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂μC := by
                  rw [lintegral_smul_measure, smul_eq_mul]
          have hfin2 : ∫⁻ s : ℂ, ENNReal.ofReal |Real.log ‖w - s‖| ∂μC ≠ ⊤ := by
            have := hint_μ_abs.2
            have heq_e : (fun s : ℂ => ‖|Real.log ‖w - s‖|‖ₑ) = fun s => ENNReal.ofReal |Real.log ‖w - s‖| := by
              ext s; rw [Real.enorm_eq_ofReal (abs_nonneg _)]
            rw [HasFiniteIntegral, heq_e] at this; exact this.ne
          have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2) hlin_le
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCH_nn] at htoR
        exact h1.trans h2
      have h1 := hbd_τ σpC hσpC_le
      have h2 := hbd_τ σmC hσmC_le
      calc |logPotential σpC w - logPotential σmC w|
          ≤ |logPotential σpC w| + |logPotential σmC w| := abs_sub _ _
        _ ≤ C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC + C_H * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := add_le_add h1 h2
        _ = (2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by ring
    calc t * |logPotential σpC w - logPotential σmC w|
        ≤ t * ((2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC) := mul_le_mul_of_nonneg_left habs_le ht_pos.le
      _ = t * (2 * C_H) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂μC := by ring

end Jsp0863
