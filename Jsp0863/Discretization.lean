import Jsp0863.Defs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# From Probability Measures to Monic Polynomials (Section 5 of Tzachristas 2026)

Proves:
- Uniform planar `L¹` integrability of `log ‖z - t‖` and the tail bound `(π / 2) e^{-2L}`.
- Lemma 5.1 (`tendsto_l1_logPotential`): weak convergence `ρ_j → ρ` in `ProbabilityMeasure K`
  implies `‖U_{ρ_j} - U_ρ‖_{L¹(B)} → 0` on every bounded disk `B`.
- Empirical measure approximation (`exists_empirical_tendsto`): every `ρ ∈ ProbabilityMeasure K`
  is the weak limit of equally weighted empirical measures supported on `K`.
- Proposition 5.2 (`infLemniscateArea_le_volume_sublevel`):
  `ϑ(K) ≤ volume {z : ℂ | U_ρ(z) ≤ 0}`.
-/

open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Truncated logarithm and uniform planar tail bound -/

/-- Truncated logarithmic kernel `k_L(z, t) = max (log ‖z - t‖) (-L)`, taking `-L` at `z = t`. -/
noncomputable def truncLog (L : ℝ) (z t : ℂ) : ℝ :=
  if z = t then -L else max (Real.log ‖z - t‖) (-L)

lemma continuous_truncLog (L : ℝ) : Continuous (fun p : ℂ × ℂ => truncLog L p.1 p.2) := by
  have hrew : (fun p : ℂ × ℂ => truncLog L p.1 p.2) =
      fun p : ℂ × ℂ => -logKernelTrunc 1 L p.1 p.2 := by
    ext p
    unfold truncLog logKernelTrunc
    split_ifs with heq
    · rfl
    · simp only [Real.log_one, zero_sub]
      rcases le_total (-Real.log ‖p.1 - p.2‖) L with h | h
      · rw [min_eq_left h, neg_neg, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]
  rw [hrew]
  exact (continuous_logKernelTrunc 1 L zero_lt_one).neg

lemma truncLog_ge_log {L : ℝ} {z t : ℂ} (hzt : z ≠ t) :
    Real.log ‖z - t‖ ≤ truncLog L z t := by
  simp [truncLog, hzt]

lemma truncLog_sub_log_eq_max {L : ℝ} {z t : ℂ} (hzt : z ≠ t) :
    truncLog L z t - Real.log ‖z - t‖ = max 0 (-L - Real.log ‖z - t‖) := by
  simp only [truncLog, hzt, ↓reduceIte]
  rcases le_total (Real.log ‖z - t‖) (-L) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, sub_self, max_eq_left (by linarith)]

private lemma tendsto_mul_log_nhdsGT_zero_aux :
    Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto (fun r : ℝ => 2 * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous (fun r : ℝ => 2 * Real.sqrt r) := by fun_prop
    have h0 := (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h0
  rw [Metric.tendsto_nhds] at hsqrt ⊢
  intro ε hε
  filter_upwards [hsqrt ε hε, Ioo_mem_nhdsGT zero_lt_one] with r hr hIoo
  rw [Real.dist_eq, sub_zero] at hr ⊢
  have hr0 : 0 < r := hIoo.1
  have hr1 : r < 1 := hIoo.2
  have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
  have habs : |r * Real.log r| = -r * Real.log r := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr0.le hlog_neg)]; ring
  have hle : -r * Real.log r ≤ 2 * Real.sqrt r := by
    have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hlog_inv : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)).trans (by linarith)
    have hlog_eq : -Real.log r = 2 * Real.log (Real.sqrt r)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt hr0.le]; ring
    calc -r * Real.log r = r * (-Real.log r) := by ring
      _ = r * (2 * Real.log (Real.sqrt r)⁻¹) := by rw [hlog_eq]
      _ ≤ r * (2 * (Real.sqrt r)⁻¹) := by gcongr
      _ = 2 * (r * (Real.sqrt r)⁻¹) := by ring
      _ = 2 * Real.sqrt r := by
          congr 1
          rw [mul_inv_eq_iff_eq_mul₀ hs_pos.ne', Real.mul_self_sqrt hr0.le]
  rw [abs_of_nonneg (by positivity)] at hr
  linarith

/-- Explicit 1D radial integral `∫_0^{e^{-L}} r (-L - log r) dr = (1/4) e^{-2L}`. -/
lemma lintegral_radial_log_tail (L : ℝ) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (max 0 (-L - Real.log r)) =
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-2 * L)) := by
  set a : ℝ := Real.exp (-L)
  have ha : 0 < a := Real.exp_pos _
  have hrestrict : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (max 0 (-L - Real.log r)) =
      ∫⁻ r in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (r * (-L - Real.log r)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hr0 : 0 < r
    · by_cases hra : r ≤ a
      · have hlog : Real.log r ≤ -L := by
          have := Real.log_le_log hr0 hra
          rwa [Real.log_exp] at this
        have hmem_Ioc : r ∈ Set.Ioc 0 a := ⟨hr0, hra⟩
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
            Set.indicator_of_mem hmem_Ioc,
            max_eq_right (by linarith : 0 ≤ -L - Real.log r),
            ENNReal.ofReal_mul hr0.le]
      · push Not at hra
        have hlog : -L < Real.log r := by
          have := Real.log_lt_log ha hra
          rwa [Real.log_exp] at this
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
            Set.indicator_of_notMem (fun h : r ∈ Set.Ioc 0 a => not_le.mpr hra h.2),
            max_eq_left (by linarith), ENNReal.ofReal_zero, mul_zero]
    · rw [Set.indicator_of_notMem (fun h : r ∈ Set.Ioi (0 : ℝ) => hr0 h),
          Set.indicator_of_notMem (fun h : r ∈ Set.Ioc 0 a => hr0 h.1)]
  rw [hrestrict]
  let F : ℝ → ℝ := fun r => -(r ^ 2 / 2) * (L + Real.log r - 1 / 2)
  have hderiv : ∀ r > 0, HasDerivAt F (r * (-L - Real.log r)) r := by
    intro r hr
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
      have hdiv : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-(2 * r ^ (2 - 1) / 2)) r :=
        (hsq.div_const 2).neg
      convert hdiv using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => L + Real.log x - 1 / 2) (r⁻¹) r := by
      have := ((hasDerivAt_const r L).add (Real.hasDerivAt_log hr.ne')).sub_const (1 / 2 : ℝ)
      simpa using this
    have h3 := h1.mul h2
    have hEq : -r * (L + Real.log r - 1 / 2) + -(r ^ 2 / 2) * r⁻¹ = r * (-L - Real.log r) := by
      have hr0 : r ≠ 0 := hr.ne'
      have hmul : -(r ^ 2 / 2) * r⁻¹ = -(r / 2) := by field_simp [hr0]
      rw [hmul]; ring
    exact hEq ▸ h3
  have hFa : F a = (1 / 4 : ℝ) * Real.exp (-2 * L) := by
    dsimp [F, a]
    rw [Real.log_exp, ← Real.exp_nat_mul]
    have : (2 : ℕ) * (-L) = -2 * L := by push_cast; ring
    rw [this]; ring
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog := tendsto_mul_log_nhdsGT_zero_aux
    have ha1 : Tendsto (fun r : ℝ => -(r ^ 2 / 2) * (L - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => -(r ^ 2 / 2) * (L - 1 / 2)) := by fun_prop
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h0
    have hr2 : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r / 2) := by fun_prop
      have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h0
    have ha2 : Tendsto (fun r : ℝ => (r / 2) * (r * Real.log r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hr2.mul hlog
    have hsub : Tendsto (fun r : ℝ => -(r ^ 2 / 2) * (L - 1 / 2) - (r / 2) * (r * Real.log r))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ha1.sub ha2
    refine hsub.congr fun r => ?_
    dsimp [F]; ring
  have hε_int : ∀ n : ℕ,
      ∫⁻ r in Set.Ioc (a / ((n : ℝ) + 2)) a, ENNReal.ofReal (r * (-L - Real.log r)) =
        ENNReal.ofReal (F a - F (a / ((n : ℝ) + 2))) := by
    intro n
    set ε := a / ((n : ℝ) + 2)
    have hε : 0 < ε := by positivity
    have hεa : ε ≤ a := div_le_self ha.le (by linarith)
    have hcont : ContinuousOn (fun r : ℝ => r * (-L - Real.log r)) (Set.Icc ε a) := by
      refine continuousOn_id.mul (continuousOn_const.sub ?_)
      exact ContinuousOn.log continuousOn_id fun r hr => ne_of_gt (lt_of_lt_of_le hε hr.1)
    have hnn : ∀ r ∈ Set.Ioc ε a, 0 ≤ r * (-L - Real.log r) := fun r hr => by
      have hr0 : 0 < r := lt_trans hε hr.1
      have hlog : Real.log r ≤ -L := by
        have := Real.log_le_log hr0 hr.2; rwa [Real.log_exp] at this
      exact mul_nonneg hr0.le (by linarith)
    have hint : IntegrableOn (fun r : ℝ => r * (-L - Real.log r)) (Set.Ioc ε a) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hnn r hr)]
    congr 1
    rw [← intervalIntegral.integral_of_le hεa]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hderiv r (lt_of_lt_of_le hε (Set.uIcc_of_le hεa ▸ hr).1))
      (hcont.intervalIntegrable_of_Icc hεa)
  have hmono_lim : Tendsto (fun n : ℕ =>
      ∫⁻ r in Set.Ioc (a / ((n : ℝ) + 2)) a, ENNReal.ofReal (r * (-L - Real.log r)))
      atTop (𝓝 (∫⁻ r in Set.Ioc 0 a, ENNReal.ofReal (r * (-L - Real.log r)))) := by
    have hEq : ∀ n : ℕ,
        ∫⁻ r in Set.Ioc (a / ((n : ℝ) + 2)) a, ENNReal.ofReal (r * (-L - Real.log r)) =
          ∫⁻ r in Set.Ioc 0 a, (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
            (fun r => ENNReal.ofReal (r * (-L - Real.log r))) r := by
      intro n
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by positivity))]
    simp_rw [hEq]
    have hlim0 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmon : Monotone (fun n : ℕ => (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
        (fun r => ENNReal.ofReal (r * (-L - Real.log r)))) := by
      intro m n hmn r
      refine Set.indicator_le_indicator_of_subset ?_ (fun _ => bot_le) r
      refine Set.Ioc_subset_Ioc_left ?_
      exact div_le_div_of_nonneg_left ha.le (by positivity) (by gcongr)
    have hsup : ∀ r ∈ Set.Ioc (0 : ℝ) a,
        (⨆ n : ℕ, (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
          (fun r => ENNReal.ofReal (r * (-L - Real.log r))) r) =
          ENNReal.ofReal (r * (-L - Real.log r)) := by
      intro r hr
      apply le_antisymm
      · exact iSup_le fun n => Set.indicator_le_self _ _ r
      · rcases ((tendsto_order.mp hlim0).2 r hr.1).exists with ⟨n, hn⟩
        have hmem : r ∈ Set.Ioc (a / ((n : ℝ) + 2)) a := ⟨hn, hr.2⟩
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
    have hsup_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) a)),
        (⨆ n : ℕ, (Set.Ioc (a / ((n : ℝ) + 2)) a).indicator
          (fun r => ENNReal.ofReal (r * (-L - Real.log r))) r) =
          ENNReal.ofReal (r * (-L - Real.log r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hsup r hr
    rw [← lintegral_congr_ae hsup_ae, lintegral_iSup]
    · exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmon hmn)
    · intro n
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioc
    · exact hmon
  have hRHS_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (F a - F (a / ((n : ℝ) + 2))))
      atTop (𝓝 (ENNReal.ofReal (F a))) := by
    have hlim0 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity))
    have h1 := (tendsto_const_nhds (x := F a)).sub (hF0.comp hlim0)
    rw [sub_zero] at h1
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  rw [← hFa]
  exact tendsto_nhds_unique hmono_lim (hRHS_lim.congr fun n => (hε_int n).symm)

/-- Planar tail bound (eq. (5.1) of Tzachristas 2026):
`∫⁻_{z ∈ ℂ} (truncLog L z t - log ‖z - t‖) dm(z) = (π / 2) e^{-2L}`. -/
lemma lintegral_truncLog_sub_log_le (L : ℝ) (t : ℂ) (B : Set ℂ) :
    ∫⁻ z in B, ENNReal.ofReal (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) ∂volume ≤
      ENNReal.ofReal ((Real.pi / 2) * Real.exp (-2 * L)) := by
  calc ∫⁻ z in B, ENNReal.ofReal (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) ∂volume
      ≤ ∫⁻ z : ℂ, ENNReal.ofReal (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u : ℂ, ENNReal.ofReal (if u = 0 then 0 else max 0 (-L - Real.log ‖u‖)) ∂volume := by
        rw [← lintegral_add_right_eq_self _ t]
        refine lintegral_congr fun u => ?_
        by_cases hu : u = 0
        · simp [hu]
        · have hne : u + t ≠ t := fun h => hu (by simpa using congr_arg (· - t) h)
          rw [if_neg hne, if_neg hu, truncLog_sub_log_eq_max hne]
          simp
    _ = ∫⁻ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 *
            ENNReal.ofReal (if Complex.polarCoord.symm p = 0 then 0
              else max 0 (-L - Real.log ‖Complex.polarCoord.symm p‖)) := by
        rw [← Complex.lintegral_comp_polarCoord_symm]
        simp only [smul_eq_mul, polarCoord_target]
    _ = ∫⁻ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * ENNReal.ofReal (max 0 (-L - Real.log p.1)) := by
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have hp1 : 0 < p.1 := hp.1
        have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        have hne : Complex.polarCoord.symm p ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm; linarith
        rw [if_neg hne, hnorm]
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (max 0 (-L - Real.log r))) *
          volume (Set.Ioo (-Real.pi) Real.pi) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
        · simp_rw [lintegral_const, Measure.restrict_apply_univ]
          rw [lintegral_mul_const]
          exact (ENNReal.measurable_ofReal.comp measurable_id).mul
            (ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_const.sub Real.measurable_log)))
        · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
            (ENNReal.measurable_ofReal.comp (measurable_const.max
              (measurable_const.sub (Real.measurable_log.comp measurable_fst))))).aemeasurable
    _ = ENNReal.ofReal ((Real.pi / 2) * Real.exp (-2 * L)) := by
        rw [lintegral_radial_log_tail L, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Uniform planar `L¹` integrability of `log ‖z - t‖` on any bounded disk `B = closedBall 0 R_B`. -/
lemma lintegral_abs_log_norm_le_const (R_B R_K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ closedBall (0 : ℂ) R_K,
      ∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume ≤
        ENNReal.ofReal C := by
  let D : ℝ := max R_B 0 + max R_K 0 + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right R_B 0, le_max_right R_K 0]
  have hB_fin : volume (closedBall (0 : ℂ) R_B) < ⊤ := measure_closedBall_lt_top
  refine ⟨Real.log D * (volume (closedBall (0 : ℂ) R_B)).toReal + Real.pi / 2,
    add_nonneg (mul_nonneg (Real.log_nonneg hD) ENNReal.toReal_nonneg) (by positivity),
    fun t ht => ?_⟩
  have hae_ne : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)), z ≠ t := by
    rw [ae_iff]
    have hset : {z : ℂ | ¬z ≠ t} = {t} := by ext z; simp
    rw [hset, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t)
  have hle : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)),
      ENNReal.ofReal |Real.log ‖z - t‖| ≤
        ENNReal.ofReal (Real.log D) +
          ENNReal.ofReal (if z = t then 0 else truncLog 0 z t - Real.log ‖z - t‖) := by
    filter_upwards [hae_ne, ae_restrict_mem measurableSet_closedBall] with z hne hz
    rw [← ENNReal.ofReal_add (Real.log_nonneg hD) (by
      simp only [hne, ↓reduceIte]
      linarith [truncLog_ge_log (L := 0) hne])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz' : ‖z‖ ≤ R_B := by simpa using hz
    have ht' : ‖t‖ ≤ R_K := by simpa using ht
    have hdist : ‖z - t‖ ≤ D := by
      calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ R_B + R_K := add_le_add hz' ht'
        _ ≤ max R_B 0 + max R_K 0 := add_le_add (le_max_left _ _) (le_max_left _ _)
        _ ≤ D := by dsimp [D]; linarith
    simp only [hne, ↓reduceIte, truncLog_sub_log_eq_max hne, neg_zero, zero_sub]
    rcases le_total 0 (Real.log ‖z - t‖) with hlog | hlog
    · rw [abs_of_nonneg hlog, max_eq_left (by linarith), add_zero]
      exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hdist
    · rw [abs_of_nonpos hlog, max_eq_right (by linarith)]
      linarith [Real.log_nonneg hD]
  calc ∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume
      ≤ ∫⁻ z in closedBall (0 : ℂ) R_B,
          (ENNReal.ofReal (Real.log D) +
            ENNReal.ofReal (if z = t then 0 else truncLog 0 z t - Real.log ‖z - t‖)) ∂volume :=
        lintegral_mono_ae hle
    _ = ENNReal.ofReal (Real.log D) * volume (closedBall (0 : ℂ) R_B) +
          ∫⁻ z in closedBall (0 : ℂ) R_B,
            ENNReal.ofReal (if z = t then 0 else truncLog 0 z t - Real.log ‖z - t‖) ∂volume := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (Real.log D) * volume (closedBall (0 : ℂ) R_B) +
          ENNReal.ofReal ((Real.pi / 2) * Real.exp (-2 * 0)) := by
        gcongr; exact lintegral_truncLog_sub_log_le 0 t _
    _ = ENNReal.ofReal (Real.log D * (volume (closedBall (0 : ℂ) R_B)).toReal + Real.pi / 2) := by
        rw [mul_zero, Real.exp_zero, mul_one,
          ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg hD) ENNReal.toReal_nonneg) (by positivity),
          ENNReal.ofReal_mul (Real.log_nonneg hD), ENNReal.ofReal_toReal hB_fin.ne]

/-- Truncated potential `U_ρ^L(z) = ∫ truncLog L z t dρ(t)`. -/
noncomputable def truncLogPotential (L : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ t : ℂ, truncLog L z t ∂μ

/-- Uniform `L¹(B)` truncation error bound for any probability measure `τ` supported on compact `K`. -/
lemma l1_truncLogPotential_sub_logPotential_le
    {K : Set ℂ} (hK : IsCompact K) (τ : ProbabilityMeasure K) (L R_B : ℝ) :
    IntegrableOn (fun z : ℂ => logPotential (toComplexMeasure τ) z) (closedBall (0 : ℂ) R_B) volume ∧
    ∫ z in closedBall (0 : ℂ) R_B,
      |truncLogPotential L (toComplexMeasure τ) z - logPotential (toComplexMeasure τ) z| ≤
      (Real.pi / 2) * Real.exp (-2 * L) := by
  let μ := toComplexMeasure τ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R_K, hR_K⟩
  have hsupp : μ (closedBall (0 : ℂ) R_K)ᶜ = 0 := by
    unfold μ toComplexMeasure
    rw [Measure.map_apply continuous_subtype_val.measurable isClosed_closedBall.measurableSet.compl]
    have hempty : ((↑) : K → ℂ) ⁻¹' (closedBall (0 : ℂ) R_K)ᶜ = ∅ := by
      ext ⟨x, hx⟩; simp [hR_K hx]
    rw [hempty, measure_empty]
  obtain ⟨C, _, hC⟩ := lintegral_abs_log_norm_le_const R_B R_K
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R_B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hjoint : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) := by
    refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal_abs]
    have hmeas_abs : AEMeasurable (fun p : ℂ × ℂ => ENNReal.ofReal |Real.log ‖p.1 - p.2‖|)
        ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun p : ℂ × ℂ => |Real.log ‖p.1 - p.2‖|)).aemeasurable
    rw [lintegral_prod_symm _ hmeas_abs]
    have hae : ∀ᵐ t ∂μ, ∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume ≤
        ENNReal.ofReal C := by
      have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R_K := by rwa [ae_iff]
      filter_upwards [hmem] with t ht
      exact hC t ht
    calc ∫⁻ t : ℂ, (∫⁻ z in closedBall (0 : ℂ) R_B, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume) ∂μ
        ≤ ∫⁻ _t : ℂ, ENNReal.ofReal C ∂μ := lintegral_mono_ae hae
      _ = ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint_U : IntegrableOn (fun z : ℂ => logPotential μ z) (closedBall (0 : ℂ) R_B) volume :=
    hjoint.integral_prod_left
  refine ⟨hint_U, ?_⟩
  have hjoint_trunc : Integrable (fun p : ℂ × ℂ => truncLog L p.1 p.2)
      ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) := by
    have hcomp : IsCompact (closedBall (0 : ℂ) R_B ×ˢ closedBall (0 : ℂ) R_K) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuous_truncLog L).continuousOn
    have hae_B : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ),
        p ∈ closedBall (0 : ℂ) R_B ×ˢ closedBall (0 : ℂ) R_K := by
      have h1 : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ),
          p.1 ∈ closedBall (0 : ℂ) R_B :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_closedBall)
      have h2 : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ),
          p.2 ∈ closedBall (0 : ℂ) R_K :=
        Measure.quasiMeasurePreserving_snd.ae (by rwa [ae_iff])
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    refine Integrable.mono' (integrable_const (max M 0)) (continuous_truncLog L).aestronglyMeasurable ?_
    filter_upwards [hae_B] with p hp
    exact (hM p hp).trans (le_max_left _ _)
  have hdiag_zero : ((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ) (Set.diagonal ℂ) = 0 := by
    rw [Measure.prod_apply_symm isClosed_diagonal.measurableSet]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right isClosed_diagonal.measurableSet) |>.mpr ?_
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hpre : (fun z : ℂ => (z, t)) ⁻¹' Set.diagonal ℂ = {t} := by ext z; simp [Set.diagonal]
    rw [hpre, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t)
  have hae_ne : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (closedBall (0 : ℂ) R_B)).prod μ), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hset : {p : ℂ × ℂ | ¬p.1 ≠ p.2} = Set.diagonal ℂ := by ext p; simp [Set.diagonal]
    rwa [hset]
  have hdiff_nn : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)),
      0 ≤ truncLogPotential L μ z - logPotential μ z := by
    have h1 : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)), ∀ᵐ t ∂μ, z ≠ t :=
      Measure.ae_ae_of_ae_prod hae_ne
    filter_upwards [h1, hjoint.prod_right_ae, hjoint_trunc.prod_right_ae] with z hne hz1 hz2
    unfold truncLogPotential logPotential
    rw [← integral_sub hz2 hz1]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hne] with t ht
    change 0 ≤ truncLog L z t - Real.log ‖z - t‖
    linarith [truncLog_ge_log (L := L) ht]
  have hEq_abs : ∫ z in closedBall (0 : ℂ) R_B, |truncLogPotential L μ z - logPotential μ z| =
      ∫ z in closedBall (0 : ℂ) R_B, (truncLogPotential L μ z - logPotential μ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hdiff_nn] with z hz
    exact abs_of_nonneg hz
  rw [hEq_abs]
  have hdiff_int := hjoint_trunc.sub hjoint
  have hswap : ∫ z in closedBall (0 : ℂ) R_B, (truncLogPotential L μ z - logPotential μ z) =
      ∫ t : ℂ, (∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖)) ∂μ := by
    have h1 : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)),
        truncLogPotential L μ z - logPotential μ z =
          ∫ t : ℂ, (truncLog L z t - Real.log ‖z - t‖) ∂μ := by
      filter_upwards [hjoint.prod_right_ae, hjoint_trunc.prod_right_ae] with z hz1 hz2
      exact (integral_sub hz2 hz1).symm
    rw [integral_congr_ae h1]
    exact integral_integral_swap (f := fun z t => truncLog L z t - Real.log ‖z - t‖) hdiff_int
  rw [hswap]
  have hbound_t : ∀ t : ℂ,
      ∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖) ≤
        (Real.pi / 2) * Real.exp (-2 * L) := by
    intro t
    have hae_z : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R_B)), z ≠ t := by
      rw [ae_iff]
      have hset : {z : ℂ | ¬z ≠ t} = {t} := by ext z; simp
      rw [hset, Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton t)
    have hEq_z : ∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖) =
        ∫ z in closedBall (0 : ℂ) R_B,
          (if z = t then 0 else truncLog L z t - Real.log ‖z - t‖) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_z] with z hz
      simp [hz]
    rw [hEq_z]
    have hnn_z : ∀ z : ℂ, 0 ≤ (if z = t then (0 : ℝ) else truncLog L z t - Real.log ‖z - t‖) := by
      intro z
      split_ifs with hz
      · exact le_rfl
      · linarith [truncLog_ge_log (L := L) hz]
    have hmeas_z : AEStronglyMeasurable
        (fun z : ℂ => if z = t then (0 : ℝ) else truncLog L z t - Real.log ‖z - t‖)
        (volume.restrict (closedBall (0 : ℂ) R_B)) := by
      have h1 : Measurable (fun z : ℂ => if z = t then (0 : ℝ) else truncLog L z t - Real.log ‖z - t‖) := by
        refine Measurable.ite (measurableSet_singleton t) measurable_const ?_
        exact ((continuous_truncLog L).measurable.comp (measurable_id.prodMk measurable_const)).sub (by fun_prop)
      exact h1.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_z) hmeas_z]
    have hle := lintegral_truncLog_sub_log_le L t (closedBall (0 : ℂ) R_B)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
  calc ∫ t : ℂ, (∫ z in closedBall (0 : ℂ) R_B, (truncLog L z t - Real.log ‖z - t‖)) ∂μ
      ≤ ∫ _t : ℂ, ((Real.pi / 2) * Real.exp (-2 * L)) ∂μ :=
        integral_mono (hdiff_int.integral_prod_right) (integrable_const _) hbound_t
    _ = (Real.pi / 2) * Real.exp (-2 * L) := by simp

/-! ## Lemma 5.1: Weak convergence implies `L¹(B)` convergence of logarithmic potentials -/

private lemma truncLogPotential_eq_subtype {K : Set ℂ} (L : ℝ) (τ : ProbabilityMeasure K) (z : ℂ) :
    truncLogPotential L (toComplexMeasure τ) z = ∫ t : K, truncLog L z (t : ℂ) ∂τ := by
  unfold truncLogPotential toComplexMeasure
  have hcont : Continuous (fun t : ℂ => truncLog L z t) :=
    (continuous_truncLog L).comp (continuous_const.prodMk continuous_id)
  exact integral_map continuous_subtype_val.aemeasurable hcont.aestronglyMeasurable

private lemma continuous_truncLogPotential {K : Set ℂ} (hK : IsCompact K) (L : ℝ)
    (τ : ProbabilityMeasure K) :
    Continuous (fun z : ℂ => truncLogPotential L (toComplexMeasure τ) z) := by
  simp_rw [truncLogPotential_eq_subtype]
  rw [continuous_iff_continuousAt]
  intro z₀
  have hcomp0 : IsCompact (closedBall z₀ 1 ×ˢ K) := (isCompact_closedBall z₀ 1).prod hK
  obtain ⟨M₀, hM₀⟩ := hcomp0.exists_bound_of_continuousOn (continuous_truncLog L).continuousOn
  refine continuousAt_of_dominated (bound := fun _ => max M₀ 0) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun z =>
      ((continuous_truncLog L).comp (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z₀ zero_lt_one] with z hz
    exact Filter.Eventually.of_forall fun t => (hM₀ (z, (t : ℂ)) ⟨hz, t.2⟩).trans (le_max_left _ _)
  · exact Filter.Eventually.of_forall fun t =>
      ((continuous_truncLog L).comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Lemma 5.1 of Tzachristas (2026): If `ρ_j → ρ` weakly in `ProbabilityMeasure K`
for compact `K ⊂ ℂ`, then `‖U_{ρ_j} - U_ρ‖_{L¹(B)} → 0` on every bounded disk `B`. -/
theorem tendsto_l1_logPotential
    {K : Set ℂ} (hK : IsCompact K)
    {ρs : ℕ → ProbabilityMeasure K} {ρ : ProbabilityMeasure K}
    (hconv : Tendsto ρs atTop (𝓝 ρ)) (R_B : ℝ) :
    Tendsto (fun j : ℕ => ∫ z in closedBall (0 : ℂ) R_B,
      |logPotential (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure ρ) z|)
      atTop (𝓝 0) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R_B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R_K, hR_K⟩
  have htrunc_conv : ∀ L : ℝ,
      Tendsto (fun j : ℕ => ∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure (ρs j)) z -
          truncLogPotential L (toComplexMeasure ρ) z|)
        atTop (𝓝 0) := by
    intro L
    have hcomp : IsCompact (closedBall (0 : ℂ) R_B ×ˢ closedBall (0 : ℂ) R_K) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuous_truncLog L).continuousOn
    have hpt : ∀ z : ℂ,
        Tendsto (fun j : ℕ => truncLogPotential L (toComplexMeasure (ρs j)) z)
          atTop (𝓝 (truncLogPotential L (toComplexMeasure ρ) z)) := by
      intro z
      let f : BoundedContinuousFunction K ℝ :=
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : K => truncLog L z (t : ℂ),
            (continuous_truncLog L).comp (continuous_const.prodMk continuous_subtype_val)⟩
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) f
      have hf_eq : ∀ t : K, f t = truncLog L z (t : ℂ) := fun _ => rfl
      simp_rw [truncLogPotential_eq_subtype, ← hf_eq]
      exact h1
    have h0 : (0 : ℝ) = ∫ _z in closedBall (0 : ℂ) R_B, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => 2 * max M 0) ?_ (integrable_const _) ?_ ?_
    · intro j
      exact ((continuous_truncLogPotential hK L (ρs j)).sub
        (continuous_truncLogPotential hK L ρ)).abs.aestronglyMeasurable
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      rw [Real.norm_eq_abs, abs_abs]
      have hbd : ∀ τ : ProbabilityMeasure K,
          |truncLogPotential L (toComplexMeasure τ) z| ≤ max M 0 := by
        intro τ
        rw [truncLogPotential_eq_subtype]
        calc |∫ t : K, truncLog L z (t : ℂ) ∂τ|
            ≤ ∫ _t : K, max M 0 ∂τ := by
              rw [← Real.norm_eq_abs]
              refine norm_integral_le_of_norm_le (integrable_const _)
                (Filter.Eventually.of_forall fun t => ?_)
              exact (hM (z, (t : ℂ)) ⟨hz, hR_K t.2⟩).trans (le_max_left _ _)
          _ = max M 0 := by simp
      calc |truncLogPotential L (toComplexMeasure (ρs j)) z -
              truncLogPotential L (toComplexMeasure ρ) z|
          ≤ |truncLogPotential L (toComplexMeasure (ρs j)) z| +
              |truncLogPotential L (toComplexMeasure ρ) z| := abs_sub _ _
        _ ≤ max M 0 + max M 0 := add_le_add (hbd (ρs j)) (hbd ρ)
        _ = 2 * max M 0 := by ring
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z _
      have hsub := ((hpt z).sub (tendsto_const_nhds (x := truncLogPotential L (toComplexMeasure ρ) z))).abs
      simpa using hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun L : ℝ => Real.pi * Real.exp (-2 * L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -2 * L) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul Real.pi
  rcases ((tendsto_order.mp htail_lim).2 (ε / 2) (by positivity)).exists with ⟨L, hL⟩
  rcases (Metric.tendsto_atTop.mp (htrunc_conv L)) (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun j hj => ?_⟩
  have h1 := l1_truncLogPotential_sub_logPotential_le hK (ρs j) L R_B
  have h2 := l1_truncLogPotential_sub_logPotential_le hK ρ L R_B
  have h3 := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _)] at h3
  have hnn : 0 ≤ ∫ z in closedBall (0 : ℂ) R_B,
      |logPotential (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure ρ) z| :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hint_t : ∀ τ : ProbabilityMeasure K,
      IntegrableOn (fun z : ℂ => truncLogPotential L (toComplexMeasure τ) z)
        (closedBall (0 : ℂ) R_B) volume := fun τ =>
    (continuous_truncLogPotential hK L τ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have ha : IntegrableOn (fun z : ℂ =>
      |truncLogPotential L (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure (ρs j)) z|)
      (closedBall (0 : ℂ) R_B) volume := ((hint_t (ρs j)).sub h1.1).abs
  have hb : IntegrableOn (fun z : ℂ =>
      |truncLogPotential L (toComplexMeasure (ρs j)) z - truncLogPotential L (toComplexMeasure ρ) z|)
      (closedBall (0 : ℂ) R_B) volume := ((hint_t (ρs j)).sub (hint_t ρ)).abs
  have hc : IntegrableOn (fun z : ℂ =>
      |truncLogPotential L (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρ) z|)
      (closedBall (0 : ℂ) R_B) volume := ((hint_t ρ).sub h2.1).abs
  have htri : ∫ z in closedBall (0 : ℂ) R_B,
      |logPotential (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure ρ) z| ≤
      (∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure (ρs j)) z|) +
      (∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure (ρs j)) z - truncLogPotential L (toComplexMeasure ρ) z|) +
      (∫ z in closedBall (0 : ℂ) R_B,
        |truncLogPotential L (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρ) z|) := by
    have hab : IntegrableOn (fun z : ℂ =>
        |truncLogPotential L (toComplexMeasure (ρs j)) z - logPotential (toComplexMeasure (ρs j)) z| +
        |truncLogPotential L (toComplexMeasure (ρs j)) z - truncLogPotential L (toComplexMeasure ρ) z|)
        (closedBall (0 : ℂ) R_B) volume := ha.add hb
    rw [← integral_add ha hb, ← integral_add hab hc]
    refine setIntegral_mono_on ((h1.1.sub h2.1).abs) (hab.add hc) measurableSet_closedBall fun z _ => ?_
    have hstep1 := abs_sub_le (logPotential (toComplexMeasure (ρs j)) z)
      (truncLogPotential L (toComplexMeasure (ρs j)) z) (logPotential (toComplexMeasure ρ) z)
    have hstep2 := abs_sub_le (truncLogPotential L (toComplexMeasure (ρs j)) z)
      (truncLogPotential L (toComplexMeasure ρ) z) (logPotential (toComplexMeasure ρ) z)
    have hsym : |logPotential (toComplexMeasure (ρs j)) z -
        truncLogPotential L (toComplexMeasure (ρs j)) z| =
        |truncLogPotential L (toComplexMeasure (ρs j)) z -
        logPotential (toComplexMeasure (ρs j)) z| := abs_sub_comm _ _
    linarith
  linarith [h1.2, h2.2]

/-! ## Empirical measure approximation on compact `K` -/

/-- Equally weighted empirical probability measure `(1/N) ∑_{j=1}^N δ_{roots j}` on `K`. -/
noncomputable def empiricalProb {K : Set ℂ} {N : ℕ} (hN : 0 < N) (roots : Fin N → K) :
    ProbabilityMeasure K :=
  ⟨((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (roots j), by
    constructor
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top N)⟩

lemma integral_empiricalProb {K : Set ℂ} {N : ℕ} (hN : 0 < N) (roots : Fin N → K)
    (f : K → ℝ) :
    ∫ x : K, f x ∂(empiricalProb hN roots) = ((N : ℝ)⁻¹) * ∑ j : Fin N, f (roots j) := by
  have hcast : (empiricalProb hN roots : Measure K) =
      ((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (roots j) := rfl
  rw [hcast, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun j _ => integrable_dirac (by simp))]
  simp [integral_dirac]

/-- Every probability measure on a compact nonempty set `K ⊂ ℂ` is the weak limit of
equally weighted empirical probability measures supported on `K`. -/
theorem exists_empirical_tendsto {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (ρ : ProbabilityMeasure K) :
    ∃ (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (roots : ∀ m, Fin (N m) → K),
      Tendsto (fun m => empiricalProb (hN m) (roots m)) atTop (𝓝 ρ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases hne with ⟨x₀, hx₀⟩
  let k₀ : K := ⟨x₀, hx₀⟩
  have : Nonempty K := ⟨k₀⟩
  have hex : ∀ m : ℕ, ∃ (N : ℕ) (_ : 0 < N) (roots : Fin N → K),
      ∀ f : BoundedContinuousFunction K ℝ,
        |(∫ x : K, f x ∂(empiricalProb ‹0 < N› roots)) - ∫ x : K, f x ∂ρ| ≤
          (⨆ (x : K) (y : K) (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y|) +
            2 * ‖f‖ / ((m : ℝ) + 1) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : K => ball x ε) (fun _ => isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self hε⟩)
    let e : Fin t.card ≃ t := t.equivFin.symm
    let B : Fin t.card → Set K := fun i => ball (e i : K) ε
    let A : Fin t.card → Set K := fun i => B i \ ⋃ (j : Fin t.card) (_ : j < i), B j
    have hA_meas : ∀ i : Fin t.card, MeasurableSet (A i) := fun i =>
      isOpen_ball.measurableSet.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => isOpen_ball.measurableSet)
    have hA_disj : Pairwise fun i j => Disjoint (A i) (A j) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    have hA_cover : ⋃ i : Fin t.card, A i = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hcov : ∃ i : Fin t.card, x ∈ B i := by
        have hx : x ∈ ⋃ y ∈ t, ball y ε := ht (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨y, hy, hxy⟩
        refine ⟨e.symm ⟨y, hy⟩, ?_⟩
        simpa [B] using hxy
      let S : Set ℕ := {k : ℕ | ∃ hk : k < t.card, x ∈ B ⟨k, hk⟩}
      have hSne : S.Nonempty := by
        rcases hcov with ⟨i, hi⟩
        exact ⟨i.1, i.2, hi⟩
      let k := Nat.find hSne
      have hk_spec := Nat.find_spec hSne
      refine ⟨⟨k, hk_spec.1⟩, hk_spec.2, ?_⟩
      intro hx'
      simp only [Set.mem_iUnion] at hx'
      rcases hx' with ⟨j, hjk, hxj⟩
      exact Nat.find_min hSne hjk ⟨j.2, hxj⟩
    let rep : Fin t.card → K := fun i =>
      if h : (A i).Nonempty then h.choose else k₀
    have hrep_mem : ∀ i : Fin t.card, (A i).Nonempty → rep i ∈ A i := fun i h => by
      simp [rep, h, h.choose_spec]
    let N : ℕ := (m + 1) * (t.card + 1)
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos t.card)
    let c : Fin t.card → ℕ := fun i => Nat.floor ((N : ℝ) * (ρ.toMeasure (A i)).toReal)
    have hc_le : ∀ i : Fin t.card, (c i : ℝ) ≤ (N : ℝ) * (ρ.toMeasure (A i)).toReal := fun i =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) ENNReal.toReal_nonneg)
    have hc_gt : ∀ i : Fin t.card, (N : ℝ) * (ρ.toMeasure (A i)).toReal - 1 < (c i : ℝ) := fun i => by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * (ρ.toMeasure (A i)).toReal)]
    have hsum_mass : ∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal = 1 := by
      have h1 : ∑ i : Fin t.card, ρ.toMeasure (A i) = 1 := by
        rw [← measure_biUnion_finset (fun i _ j _ hij => hA_disj hij) (fun i _ => hA_meas i)]
        have : (⋃ i ∈ (Finset.univ : Finset (Fin t.card)), A i) = Set.univ := by
          simpa using hA_cover
        rw [this, measure_univ]
      rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), h1, ENNReal.toReal_one]
    have hsum_c_le : ∑ i : Fin t.card, c i ≤ N := by
      have hreal : (∑ i : Fin t.card, (c i : ℝ)) ≤ (N : ℝ) := by
        calc ∑ i : Fin t.card, (c i : ℝ)
            ≤ ∑ i : Fin t.card, (N : ℝ) * (ρ.toMeasure (A i)).toReal :=
              Finset.sum_le_sum fun i _ => hc_le i
          _ = (N : ℝ) * ∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal := (Finset.mul_sum _ _ _).symm
          _ = (N : ℝ) := by rw [hsum_mass, mul_one]
      exact_mod_cast hreal
    let rem : ℕ := N - ∑ i : Fin t.card, c i
    have hcard_eq : (∑ i : Fin t.card, c i) + rem = N := Nat.add_sub_of_le hsum_c_le
    let L : List K := (List.finRange t.card).flatMap (fun i => List.replicate (c i) (rep i)) ++
      List.replicate rem k₀
    have hL_len : L.length = N := by
      simp only [L, List.length_append, List.length_flatMap, List.length_replicate]
      have hsum_c : ((List.finRange t.card).map c).sum = ∑ i : Fin t.card, c i := by
        rw [Fin.sum_univ_def]
      rw [hsum_c]
      exact hcard_eq
    let roots : Fin N → K := fun j => L.get (j.cast hL_len.symm)
    refine ⟨N, hN, roots, fun f => ?_⟩
    have hsum_emp : ∑ j : Fin N, f (roots j) =
        (∑ i : Fin t.card, (c i : ℝ) * f (rep i)) + (rem : ℝ) * f k₀ := by
      have h1 : ∑ j : Fin N, f (roots j) = (L.map f).sum := by
        rw [← Fin.sum_univ_getElem (L.map f)]
        refine Fintype.sum_equiv (finCongr (hL_len.symm.trans (List.length_map _).symm)) _ _ fun j => ?_
        simp [roots]
      rw [h1]
      have hflat : ∀ (xs : List (Fin t.card)) (g : Fin t.card → List ℝ),
          (xs.flatMap g).sum = (xs.map (fun i => (g i).sum)).sum := by
        intro xs g
        induction xs with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      simp only [L, List.map_append, List.sum_append, List.map_flatMap, List.map_replicate]
      rw [hflat]
      simp only [List.sum_replicate, nsmul_eq_mul]
      have hsum_r : ((List.finRange t.card).map (fun i => (c i : ℝ) * f (rep i))).sum =
          ∑ i : Fin t.card, (c i : ℝ) * f (rep i) := by
        rw [Fin.sum_univ_def]
      rw [hsum_r]
    rw [integral_empiricalProb hN roots f, hsum_emp]
    have hint_f : Integrable f ρ.toMeasure :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
    have hsplit_ρ : ∫ x : K, f x ∂ρ = ∑ i : Fin t.card, ∫ x in A i, f x ∂ρ.toMeasure := by
      have hpt : ∀ x : K, f x = ∑ i : Fin t.card, (A i).indicator f x := by
        intro x
        have hx : x ∈ ⋃ i, A i := by rw [hA_cover]; trivial
        rcases Set.mem_iUnion.mp hx with ⟨i₀, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · simp [Set.indicator_of_mem hi₀]
        · intro j _ hji
          have hnot : x ∉ A j := fun hj => Set.disjoint_left.mp (hA_disj hji) hj hi₀
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      calc ∫ x : K, f x ∂ρ
          = ∫ x : K, ∑ i : Fin t.card, (A i).indicator f x ∂ρ.toMeasure := by
              congr 1; ext x; exact hpt x
        _ = ∑ i : Fin t.card, ∫ x : K, (A i).indicator f x ∂ρ.toMeasure :=
              integral_finsetSum _ fun i _ => hint_f.indicator (hA_meas i)
        _ = ∑ i : Fin t.card, ∫ x in A i, f x ∂ρ.toMeasure := by
              congr 1; ext i; exact integral_indicator (hA_meas i)
    rw [hsplit_ρ]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsplit_diff :
        (N : ℝ)⁻¹ * ((∑ i : Fin t.card, (c i : ℝ) * f (rep i)) + (rem : ℝ) * f k₀) -
          ∑ i : Fin t.card, ∫ x in A i, f x ∂ρ.toMeasure =
        (∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure)) +
        (∑ i : Fin t.card, (((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i))) +
        ((rem : ℝ) / (N : ℝ)) * f k₀ := by
      rw [mul_add, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin t.card,
          (N : ℝ)⁻¹ * ((c i : ℝ) * f (rep i)) - ∫ x in A i, f x ∂ρ.toMeasure =
            ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure) +
              ((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i) := by
        intro i; ring
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    rw [hsplit_diff]
    set ω := ⨆ (x : K) (y : K) (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y|
    have hω_bdd : ∀ x y : K, dist x y ≤ 2 / ((m : ℝ) + 1) → |f x - f y| ≤ ω := by
      intro x y hxy
      have hbdd_y : ∀ a : K, BddAbove (Set.range fun b : K =>
          ⨆ (_ : dist a b ≤ 2 / ((m : ℝ) + 1)), |f a - f b|) := by
        intro a
        refine ⟨2 * ‖f‖, ?_⟩
        rintro _ ⟨b, rfl⟩
        dsimp only
        by_cases h : dist a b ≤ 2 / ((m : ℝ) + 1)
        · rw [ciSup_pos h]
          exact (abs_sub _ _).trans (by
            linarith [f.norm_coe_le_norm a, f.norm_coe_le_norm b, Real.norm_eq_abs (f a), Real.norm_eq_abs (f b)])
        · rw [ciSup_neg h, Real.sSup_empty]; exact mul_nonneg (by norm_num) (norm_nonneg f)
      have hbdd_x : BddAbove (Set.range fun a : K =>
          ⨆ (b : K) (_ : dist a b ≤ 2 / ((m : ℝ) + 1)), |f a - f b|) := by
        refine ⟨2 * ‖f‖, ?_⟩
        rintro _ ⟨a, rfl⟩
        refine ciSup_le fun b => ?_
        by_cases h : dist a b ≤ 2 / ((m : ℝ) + 1)
        · rw [ciSup_pos h]
          exact (abs_sub _ _).trans (by
            linarith [f.norm_coe_le_norm a, f.norm_coe_le_norm b, Real.norm_eq_abs (f a), Real.norm_eq_abs (f b)])
        · rw [ciSup_neg h, Real.sSup_empty]; exact mul_nonneg (by norm_num) (norm_nonneg f)
      have h1 : |f x - f y| = ⨆ (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y| :=
        (ciSup_pos (f := fun _ : dist x y ≤ 2 / ((m : ℝ) + 1) => |f x - f y|) hxy).symm
      calc |f x - f y|
          = ⨆ (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y| := h1
        _ ≤ ⨆ (b : K) (_ : dist x b ≤ 2 / ((m : ℝ) + 1)), |f x - f b| := le_ciSup (hbdd_y x) y
        _ ≤ ω := le_ciSup hbdd_x x
    have hterm1 : |∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) -
        ∫ x in A i, f x ∂ρ.toMeasure)| ≤ ω := by
      calc |∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure)|
          ≤ ∑ i : Fin t.card, |(ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal * ω := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hAi : (A i).Nonempty
            · have hconst : (ρ.toMeasure (A i)).toReal * f (rep i) =
                  ∫ _x in A i, f (rep i) ∂ρ.toMeasure := by
                simp [Measure.real]
              rw [hconst, ← integral_sub (integrable_const _) hint_f.integrableOn, ← Real.norm_eq_abs]
              calc ‖∫ x in A i, (f (rep i) - f x) ∂ρ.toMeasure‖
                  ≤ ∫ _x in A i, ω ∂ρ.toMeasure := by
                    refine norm_integral_le_of_norm_le (integrable_const _) ?_
                    filter_upwards [ae_restrict_mem (hA_meas i)] with x hx
                    rw [Real.norm_eq_abs]
                    refine hω_bdd (rep i) x ?_
                    have h1 : dist (rep i) (e i : K) < ε := (hrep_mem i hAi).1
                    have h2 : dist x (e i : K) < ε := hx.1
                    calc dist (rep i) x ≤ dist (rep i) (e i : K) + dist (e i : K) x := dist_triangle _ _ _
                      _ = dist (rep i) (e i : K) + dist x (e i : K) := by rw [dist_comm (e i : K) x]
                      _ ≤ ε + ε := by linarith
                      _ = 2 / ((m : ℝ) + 1) := by dsimp [ε]; ring
                _ = (ρ.toMeasure (A i)).toReal * ω := by simp [Measure.real]
            · rw [Set.not_nonempty_iff_eq_empty] at hAi
              simp [hAi]
        _ = (∑ i : Fin t.card, (ρ.toMeasure (A i)).toReal) * ω := (Finset.sum_mul _ _ _).symm
        _ = ω := by rw [hsum_mass, one_mul]
    have hrem_le : (rem : ℝ) / (N : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      have hrem_nat : (rem : ℝ) = (N : ℝ) - ∑ i : Fin t.card, (c i : ℝ) := by
        have := congr_arg (Nat.cast (R := ℝ)) hcard_eq
        push_cast at this
        linarith
      have hsum_lb : (N : ℝ) - (t.card : ℝ) ≤ ∑ i : Fin t.card, (c i : ℝ) := by
        have h1 : ∑ i : Fin t.card, ((N : ℝ) * (ρ.toMeasure (A i)).toReal - 1) ≤
            ∑ i : Fin t.card, (c i : ℝ) :=
          Finset.sum_le_sum fun i _ => (hc_gt i).le
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_mass, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
        exact h1
      have hrem_bd : (rem : ℝ) ≤ (t.card : ℝ) := by linarith
      have hN_eq : (N : ℝ) = ((m : ℝ) + 1) * ((t.card : ℝ) + 1) := by
        dsimp [N]; push_cast; ring
      rw [div_le_div_iff₀ hN_pos (by positivity)]
      rw [hN_eq]
      nlinarith
    have hterm2 : |∑ i : Fin t.card, ((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)| ≤
        ‖f‖ / ((m : ℝ) + 1) := by
      calc |∑ i : Fin t.card, ((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)|
          ≤ ∑ i : Fin t.card, |((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal - (c i : ℝ) / (N : ℝ)) * ‖f‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hle_i : (c i : ℝ) / (N : ℝ) ≤ (ρ.toMeasure (A i)).toReal :=
              (div_le_iff₀ hN_pos).mpr (by linarith [hc_le i])
            rw [abs_of_nonpos (by linarith), neg_sub]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (rep i)
        _ = (∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal - (c i : ℝ) / (N : ℝ))) * ‖f‖ :=
            (Finset.sum_mul _ _ _).symm
        _ = ((rem : ℝ) / (N : ℝ)) * ‖f‖ := by
            congr 1
            rw [Finset.sum_sub_distrib, hsum_mass, ← Finset.sum_div]
            have hrem_nat : (rem : ℝ) = (N : ℝ) - ∑ i : Fin t.card, (c i : ℝ) := by
              have := congr_arg (Nat.cast (R := ℝ)) hcard_eq
              push_cast at this
              linarith
            rw [hrem_nat, sub_div, div_self hN_pos.ne']
        _ ≤ (1 / ((m : ℝ) + 1)) * ‖f‖ := mul_le_mul_of_nonneg_right hrem_le (norm_nonneg f)
        _ = ‖f‖ / ((m : ℝ) + 1) := by ring
    have hterm3 : |((rem : ℝ) / (N : ℝ)) * f k₀| ≤ ‖f‖ / ((m : ℝ) + 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((rem : ℝ) / (N : ℝ)) * |f k₀|
          ≤ (1 / ((m : ℝ) + 1)) * ‖f‖ :=
            mul_le_mul hrem_le (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm k₀)
              (abs_nonneg _) (by positivity)
        _ = ‖f‖ / ((m : ℝ) + 1) := by ring
    have htri1 := abs_add_le
      ((∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure)) +
       (∑ i : Fin t.card, (((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i))))
      (((rem : ℝ) / (N : ℝ)) * f k₀)
    have htri2 := abs_add_le
      (∑ i : Fin t.card, ((ρ.toMeasure (A i)).toReal * f (rep i) - ∫ x in A i, f x ∂ρ.toMeasure))
      (∑ i : Fin t.card, (((c i : ℝ) / (N : ℝ) - (ρ.toMeasure (A i)).toReal) * f (rep i)))
    have h2 : ‖f‖ / ((m : ℝ) + 1) + ‖f‖ / ((m : ℝ) + 1) = 2 * ‖f‖ / ((m : ℝ) + 1) := by ring
    linarith
  choose N hN roots hbound using hex
  refine ⟨N, hN, roots, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have huc : UniformContinuous f := isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn
    |> fun h => by rwa [uniformContinuousOn_univ] at h
  rcases Metric.uniformContinuous_iff.mp huc (δ / 3) (by positivity) with ⟨η, hη, hη_uc⟩
  have hlim1 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim2 : Tendsto (fun m : ℕ => 2 * ‖f‖ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases ((tendsto_order.mp hlim1).2 η hη).exists_forall_of_atTop with ⟨M₁, hM₁⟩
  rcases ((tendsto_order.mp hlim2).2 (δ / 3) (by positivity)).exists_forall_of_atTop with ⟨M₂, hM₂⟩
  refine ⟨max M₁ M₂, fun m hm => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound m f
  have hω_le : (⨆ (x : K) (y : K) (_ : dist x y ≤ 2 / ((m : ℝ) + 1)), |f x - f y|) ≤ δ / 3 := by
    refine ciSup_le fun x => ciSup_le fun y => ?_
    by_cases hxy : dist x y ≤ 2 / ((m : ℝ) + 1)
    · rw [ciSup_pos hxy]
      have hdist : dist x y < η := lt_of_le_of_lt hxy (hM₁ m (le_trans (le_max_left _ _) hm))
      have := hη_uc hdist
      rw [Real.dist_eq] at this
      exact this.le
    · rw [ciSup_neg hxy, Real.sSup_empty]
      exact (by positivity : (0 : ℝ) ≤ δ / 3)
  have h2 := hM₂ m (le_trans (le_max_right _ _) hm)
  linarith

/-! ## Proposition 5.2: `ϑ(K) ≤ volume {z | U_ρ(z) ≤ 0}` -/

lemma logPotential_pos_of_norm_gt {K : Set ℂ} {r : ℝ} (hKr : K ⊆ closedBall (0 : ℂ) r)
    (τ : ProbabilityMeasure K) {z : ℂ} (hz : max r 0 + 1 < ‖z‖) :
    0 < logPotential (toComplexMeasure τ) z := by
  unfold logPotential toComplexMeasure
  have hcont : Continuous (fun t : K => Real.log ‖z - (t : ℂ)‖) := by
    refine Continuous.log (by fun_prop) fun t => ?_
    have ht : ‖(t : ℂ)‖ ≤ r := by simpa using hKr t.2
    have hgt : 1 < ‖z - (t : ℂ)‖ := by
      have := norm_sub_norm_le z (t : ℂ)
      linarith [le_max_left r 0]
    linarith
  have hmin : 0 < Real.log (‖z‖ - max r 0) := Real.log_pos (by linarith)
  rw [integral_map continuous_subtype_val.aemeasurable
    (by fun_prop : Measurable fun t : ℂ => Real.log ‖z - t‖).aestronglyMeasurable]
  calc (0 : ℝ) < Real.log (‖z‖ - max r 0) := hmin
    _ = ∫ _t : K, Real.log (‖z‖ - max r 0) ∂τ := by simp
    _ ≤ ∫ t : K, Real.log ‖z - (t : ℂ)‖ ∂τ := by
        refine integral_mono (integrable_const _) ?_ fun t => ?_
        · refine Integrable.mono' (integrable_const (Real.log (‖z‖ + max r 0 + 1)))
            hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
          have ht : ‖(t : ℂ)‖ ≤ r := by simpa using hKr t.2
          have hgt : 1 < ‖z - (t : ℂ)‖ := by
            have := norm_sub_norm_le z (t : ℂ); linarith [le_max_left r 0]
          rw [Real.norm_of_nonneg (Real.log_pos hgt).le]
          refine Real.log_le_log (by linarith) ?_
          calc ‖z - (t : ℂ)‖ ≤ ‖z‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖z‖ + max r 0 + 1 := by linarith [le_max_left r 0]
        · have ht : ‖(t : ℂ)‖ ≤ r := by simpa using hKr t.2
          refine Real.log_le_log (by linarith) ?_
          have := norm_sub_norm_le z (t : ℂ)
          linarith [le_max_left r 0]

/-- Proposition 5.2 of Tzachristas (2026): For any compact nonempty `K ⊂ ℂ` and
probability measure `ρ ∈ ProbabilityMeasure K`, `ϑ(K) ≤ volume {z : ℂ | U_ρ(z) ≤ 0}`. -/
theorem infLemniscateArea_le_volume_sublevel
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (ρ : ProbabilityMeasure K) :
    infLemniscateArea K ≤ volume {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 0} := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨r, hKr⟩
  set R_B : ℝ := max r 0 + 1
  let B : Set ℂ := closedBall (0 : ℂ) R_B
  have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
  obtain ⟨N, hN, roots, hconv⟩ := exists_empirical_tendsto hK hne ρ
  have hlem_vol : ∀ m : ℕ,
      volume (lemniscate (fun j => (roots m j : ℂ))) ≤
        volume (B ∩ {z : ℂ | logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0}) := by
    intro m
    let Z : Set ℂ := Set.range (fun j : Fin (N m) => (roots m j : ℂ))
    have hZ_null : volume Z = 0 := (Set.finite_range _).measure_zero volume
    have hsub : lemniscate (fun j => (roots m j : ℂ)) \ Z ⊆
        B ∩ {z : ℂ | logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0} := by
      intro z ⟨hz, hzZ⟩
      have hprod_lt : ‖∏ j : Fin (N m), (z - (roots m j : ℂ))‖ < 1 := hz
      have hne_j : ∀ j : Fin (N m), z ≠ (roots m j : ℂ) := fun j heq => hzZ ⟨j, heq.symm⟩
      have hpos : ∀ j : Fin (N m), 0 < ‖z - (roots m j : ℂ)‖ := fun j =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (hne_j j))
      have hUm_lt : logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0 := by
        unfold logPotential toComplexMeasure
        rw [integral_map continuous_subtype_val.aemeasurable
          (by fun_prop : Measurable fun t : ℂ => Real.log ‖z - t‖).aestronglyMeasurable,
          integral_empiricalProb]
        have hsum : ∑ j : Fin (N m), Real.log ‖z - (roots m j : ℂ)‖ =
            Real.log ‖∏ j : Fin (N m), (z - (roots m j : ℂ))‖ := by
          rw [norm_prod, Real.log_prod (fun j _ => (hpos j).ne')]
        rw [hsum]
        have hprod_pos : 0 < ‖∏ j : Fin (N m), (z - (roots m j : ℂ))‖ := by
          rw [norm_prod]; exact Finset.prod_pos fun j _ => hpos j
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr (hN m)))
          (Real.log_neg hprod_pos hprod_lt)
      have hzB : z ∈ B := by
        by_contra hnot
        simp only [B, mem_closedBall_zero_iff, not_le] at hnot
        have := logPotential_pos_of_norm_gt hKr (empiricalProb (hN m) (roots m)) hnot
        linarith
      exact ⟨hzB, hUm_lt⟩
    calc volume (lemniscate (fun j => (roots m j : ℂ)))
        ≤ volume ((lemniscate (fun j => (roots m j : ℂ)) \ Z) ∪ Z) :=
          measure_mono (fun z hz => by by_cases h : z ∈ Z; exact Or.inr h; exact Or.inl ⟨hz, h⟩)
      _ ≤ volume (lemniscate (fun j => (roots m j : ℂ)) \ Z) + volume Z := measure_union_le _ _
      _ = volume (lemniscate (fun j => (roots m j : ℂ)) \ Z) := by rw [hZ_null, add_zero]
      _ ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z < 0}) :=
          measure_mono hsub
  have hle_s : ∀ s : ℝ, 0 < s →
      infLemniscateArea K ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) := by
    intro s hs
    have hL1 := tendsto_l1_logPotential hK hconv R_B
    have hstep : ∀ m : ℕ,
        infLemniscateArea K ≤
          volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
            ENNReal.ofReal (s⁻¹ * ∫ z in B,
              |logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z -
                logPotential (toComplexMeasure ρ) z|) := by
      intro m
      let ρm := empiricalProb (hN m) (roots m)
      have h1 : infLemniscateArea K ≤ volume (lemniscate (fun j => (roots m j : ℂ))) :=
        infLemniscateArea_le (hN m) (fun j => (roots m j : ℂ)) (fun j => (roots m j).2)
      have h2 := hlem_vol m
      have hsplit : B ∩ {z : ℂ | logPotential (toComplexMeasure ρm) z < 0} ⊆
          (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) ∪
          (B ∩ {z : ℂ | s ≤ |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|}) := by
        intro z ⟨hzB, hzNeg⟩
        have hzNeg' : logPotential (toComplexMeasure ρm) z < 0 := hzNeg
        by_cases hle : logPotential (toComplexMeasure ρ) z ≤ s
        · exact Or.inl ⟨hzB, hle⟩
        · push Not at hle
          right
          refine ⟨hzB, ?_⟩
          have : s < logPotential (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρm) z := by
            linarith
          calc s ≤ logPotential (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρm) z := this.le
            _ ≤ |logPotential (toComplexMeasure ρ) z - logPotential (toComplexMeasure ρm) z| := le_abs_self _
            _ = |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z| := abs_sub_comm _ _
      have hmarkov : volume (B ∩ {z : ℂ | s ≤
          |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|}) ≤
          ENNReal.ofReal (s⁻¹ * ∫ z in B,
            |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) := by
        have hint_diff : IntegrableOn (fun z : ℂ =>
            |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) B volume :=
          ((l1_truncLogPotential_sub_logPotential_le hK ρm 0 R_B).1.sub
            (l1_truncLogPotential_sub_logPotential_le hK ρ 0 R_B).1).abs
        have hmark := mul_meas_ge_le_lintegral₀ hint_diff.aestronglyMeasurable.enorm (ENNReal.ofReal s)
        have hEq_set : volume (B ∩ {z : ℂ | s ≤
            |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|}) =
            (volume.restrict B) {z : ℂ | ENNReal.ofReal s ≤
              ‖|logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|‖ₑ} := by
          rw [Measure.restrict_apply' (s := B) measurableSet_closedBall]
          congr 1; ext z
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Real.enorm_eq_ofReal (abs_nonneg _),
            ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), and_comm]
        rw [hEq_set]
        have hlint_eq : ∫⁻ z in B, ‖|logPotential (toComplexMeasure ρm) z -
            logPotential (toComplexMeasure ρ) z|‖ₑ ∂volume =
            ENNReal.ofReal (∫ z in B, |logPotential (toComplexMeasure ρm) z -
              logPotential (toComplexMeasure ρ) z|) := by
          have h1 := ofReal_integral_eq_lintegral_ofReal hint_diff
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          rw [h1]
          refine lintegral_congr fun z => ?_
          rw [Real.enorm_eq_ofReal (abs_nonneg _)]
        rw [hlint_eq] at hmark
        have hs_pos : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
        have hs_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ENNReal.ofReal_inv_of_pos hs]
        calc (volume.restrict B) {z : ℂ | ENNReal.ofReal s ≤
                ‖|logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|‖ₑ}
            = (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal s * (volume.restrict B) {z : ℂ | ENNReal.ofReal s ≤
                ‖|logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hs_pos hs_top, one_mul]
          _ ≤ (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (∫ z in B,
                |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) := by
              gcongr
      calc infLemniscateArea K
          ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρm) z < 0}) := h1.trans h2
        _ ≤ volume ((B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) ∪
              (B ∩ {z : ℂ | s ≤ |logPotential (toComplexMeasure ρm) z -
                logPotential (toComplexMeasure ρ) z|})) := measure_mono hsplit
        _ ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
              volume (B ∩ {z : ℂ | s ≤ |logPotential (toComplexMeasure ρm) z -
                logPotential (toComplexMeasure ρ) z|}) := measure_union_le _ _
        _ ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
              ENNReal.ofReal (s⁻¹ * ∫ z in B,
                |logPotential (toComplexMeasure ρm) z - logPotential (toComplexMeasure ρ) z|) := by
            gcongr
    have hlim_rhs : Tendsto (fun m : ℕ =>
        volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}) +
          ENNReal.ofReal (s⁻¹ * ∫ z in B,
            |logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z -
              logPotential (toComplexMeasure ρ) z|))
        atTop (𝓝 (volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ s}))) := by
      have h0 : Tendsto (fun m : ℕ => ENNReal.ofReal (s⁻¹ * ∫ z in B,
          |logPotential (toComplexMeasure (empiricalProb (hN m) (roots m))) z -
            logPotential (toComplexMeasure ρ) z|)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using hL1.const_mul s⁻¹)
      simpa using tendsto_const_nhds.add h0
    exact ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hstep)
  have hanti : Antitone (fun k : ℕ =>
      B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) := by
    intro m n hmn z ⟨hzB, hz⟩
    have hz' : logPotential (toComplexMeasure ρ) z ≤ 1 / ((n : ℝ) + 1) := hz
    refine ⟨hzB, le_trans hz' ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hinter : (⋂ k : ℕ, B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) =
      B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 0} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      by_contra hpos
      push Not at hpos
      have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rcases ((tendsto_order.mp hlim).2 _ hpos).exists with ⟨k, hk⟩
      linarith [(h k).2]
    · rintro ⟨hzB, hz⟩ k
      exact ⟨hzB, le_trans hz (by positivity)⟩
  have hmeas_k : ∀ k : ℕ,
      NullMeasurableSet (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) volume := by
    intro k
    have hmeas_U : AEStronglyMeasurable (fun z : ℂ => logPotential (toComplexMeasure ρ) z)
        (volume.restrict B) := (l1_truncLogPotential_sub_logPotential_le hK ρ 0 R_B).1.aestronglyMeasurable
    have hnull_B : NullMeasurableSet {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}
        (volume.restrict B) :=
      hmeas_U.aemeasurable.nullMeasurable (measurableSet_Iic (a := 1 / ((k : ℝ) + 1)))
    rcases hnull_B with ⟨S, hS_meas, hS_ae⟩
    refine ⟨B ∩ S, measurableSet_closedBall.inter hS_meas, ?_⟩
    rw [ae_eq_set] at hS_ae ⊢
    rw [Measure.restrict_apply' measurableSet_closedBall,
        Measure.restrict_apply' measurableSet_closedBall] at hS_ae
    have hdiff1 : (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) \ (B ∩ S) =
        ({z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)} \ S) ∩ B := by
      ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    have hdiff2 : (B ∩ S) \ (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) =
        (S \ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / ((k : ℝ) + 1)}) ∩ B := by
      ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [hdiff1, hdiff2]
    exact hS_ae
  have hfin0 : volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 1 / (((0 : ℕ) : ℝ) + 1)}) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin).ne
  have hlim_vol := tendsto_measure_iInter_atTop hmeas_k hanti ⟨0, hfin0⟩
  rw [hinter] at hlim_vol
  have hle_B : infLemniscateArea K ≤ volume (B ∩ {z : ℂ | logPotential (toComplexMeasure ρ) z ≤ 0}) :=
    ge_of_tendsto hlim_vol (Filter.Eventually.of_forall fun k => hle_s (1 / ((k : ℝ) + 1)) (by positivity))
  exact hle_B.trans (measure_mono Set.inter_subset_right)

end Jsp0863
