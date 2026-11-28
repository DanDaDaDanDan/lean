import Jsp0863.Defs
import Jsp0863.EnergyPositivity
import Jsp0863.Discretization
import Jsp0863.PotentialTheory
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Frostman's Theorem, Evans–Vasilesco Continuity Principle, and Support on `∂H`

Proves:
1. `logPotentialEReal`: the extended-real logarithmic potential (no Bochner junk values),
   its upper semicontinuity, and exact relation to `logPotential`.
2. Frostman's first variation: `U_μ ≤ log (logCap K)` `σ`-a.e. for all finite-energy
   probability measures `σ` on `K` (and `volume`-a.e. on `K`), and `U_μ = log (logCap K)`
   `μ`-a.e.
3. Circle mean value formula for `logPotential`, strong minimum principle for circle-MVP
   functions, and the Evans–Vasilesco continuity principle.
4. Global Frostman lower bound: `log ‖z - ·‖` is `μ`-integrable and
   `log (logCap K) ≤ U_μ(z)` for ALL `z : ℂ`, with strict inequality on `extDomain K`.
5. For `H = polyHull K`, `equilibMeasure H` puts zero mass on `interior H`, so it is
   supported on `frontier H ⊆ K`, giving `logCap H = logCap K` and
   `toComplexMeasure (equilibMeasure H) = toComplexMeasure (equilibMeasure K)`.
-/

open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Section 1: Extended-real logarithmic potential -/

private lemma ereal_coe_sub_top (r : ℝ) : (r : EReal) - ⊤ = ⊥ := by
  rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]

/-- Extended-real logarithmic potential `U_μ(z) ∈ [-∞, +∞)`. -/
noncomputable def logPotentialEReal (μ : Measure ℂ) (z : ℂ) : EReal :=
  ((∫⁻ t : ℂ, logPosENN z t ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ t : ℂ, logInvPosENN z t ∂μ : ℝ≥0∞) : EReal)

lemma lintegral_logPosENN_pt_lt_top (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z : ℂ) :
    ∫⁻ t : ℂ, logPosENN z t ∂μ < ⊤ := by
  set M := max (‖z‖ + max R 0) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  calc ∫⁻ t : ℂ, logPosENN z t ∂μ
      ≤ ∫⁻ _t : ℂ, ENNReal.ofReal (Real.log M) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmem] with t ht
        unfold logPosENN
        refine ENNReal.ofReal_le_ofReal (max_le hlogM_nn ?_)
        have htR : ‖t‖ ≤ R := by simpa using ht
        have hzt : ‖z - t‖ ≤ M := calc
          ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ ‖z‖ + max R 0 := by gcongr; exact htR.trans (le_max_left R 0)
          _ ≤ M := le_max_left _ _
        by_cases h0 : ‖z - t‖ = 0
        · rw [h0, Real.log_zero]; exact hlogM_nn
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hzt
    _ = ENNReal.ofReal (Real.log M) * μ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)

lemma logPotentialEReal_ne_top (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z : ℂ) :
    logPotentialEReal μ z ≠ ⊤ := by
  unfold logPotentialEReal
  have hpos_nt : ∫⁻ t : ℂ, logPosENN z t ∂μ ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μ hsupp z).ne
  set A := ∫⁻ t : ℂ, logPosENN z t ∂μ
  set B := ∫⁻ t : ℂ, logInvPosENN z t ∂μ
  by_cases hB : B = ⊤
  · rw [hB, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_sub_top]
    exact bot_ne_top
  · rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hB, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

lemma logPotentialEReal_ne_bot_iff (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z : ℂ) :
    logPotentialEReal μ z ≠ ⊥ ↔ ∫⁻ t : ℂ, logInvPosENN z t ∂μ ≠ ⊤ := by
  unfold logPotentialEReal
  have hpos_nt : ∫⁻ t : ℂ, logPosENN z t ∂μ ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μ hsupp z).ne
  set A := ∫⁻ t : ℂ, logPosENN z t ∂μ
  set B := ∫⁻ t : ℂ, logInvPosENN z t ∂μ
  constructor
  · intro hnb hB
    apply hnb
    rw [hB, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_sub_top]
  · intro hB
    rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hB, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

lemma integrable_and_eq_of_logPotentialEReal_ne_bot (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) {z : ℂ}
    (hnb : logPotentialEReal μ z ≠ ⊥) :
    Integrable (fun t : ℂ => Real.log ‖z - t‖) μ ∧
      μ {z} = 0 ∧
      logPotentialEReal μ z = (logPotential μ z : EReal) := by
  have hpos_lt := lintegral_logPosENN_pt_lt_top μ hsupp z
  have hinv_nt : ∫⁻ t : ℂ, logInvPosENN z t ∂μ ≠ ⊤ :=
    (logPotentialEReal_ne_bot_iff μ hsupp z).mp hnb
  have hmeas_inv : Measurable (fun t : ℂ => logInvPosENN z t) :=
    measurable_logInvPosENN.comp (measurable_const.prodMk measurable_id)
  have hae_ne : ∀ᵐ t ∂μ, z ≠ t := by
    filter_upwards [ae_lt_top hmeas_inv hinv_nt] with t ht heq
    simp [logInvPosENN, heq] at ht
  have hsing : μ {z} = 0 := by
    have : {z} = {t : ℂ | ¬z ≠ t} := by ext t; simp [eq_comm]
    rw [this]; exact ae_iff.mp hae_ne
  have hint_pos : Integrable (fun t : ℂ => max 0 (Real.log ‖z - t‖)) μ := by
    refine ⟨(by fun_prop : Measurable fun t : ℂ => max 0 (Real.log ‖z - t‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ t : ℂ, ‖max 0 (Real.log ‖z - t‖)‖ₑ = logPosENN z t := fun t => by
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]; rfl
    simp_rw [hrew]; exact hpos_lt
  have hint_neg : Integrable (fun t : ℂ => max 0 (-Real.log ‖z - t‖)) μ := by
    refine ⟨(by fun_prop : Measurable fun t : ℂ => max 0 (-Real.log ‖z - t‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ᵐ t ∂μ, ‖max 0 (-Real.log ‖z - t‖)‖ₑ = logInvPosENN z t := by
      filter_upwards [hae_ne] with t ht
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]
      simp [logInvPosENN, ht]
    rw [lintegral_congr_ae hrew]; exact hinv_nt.lt_top
  have hlog_eq : (fun t : ℂ => Real.log ‖z - t‖) =
      fun t : ℂ => max 0 (Real.log ‖z - t‖) - max 0 (-Real.log ‖z - t‖) := by
    ext t
    rcases le_total 0 (Real.log ‖z - t‖) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  have hint : Integrable (fun t : ℂ => Real.log ‖z - t‖) μ := by
    rw [hlog_eq]; exact hint_pos.sub hint_neg
  refine ⟨hint, hsing, ?_⟩
  have h1 : (∫⁻ t : ℂ, logPosENN z t ∂μ).toReal = ∫ t : ℂ, max 0 (Real.log ‖z - t‖) ∂μ := by
    have := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => le_max_left (0 : ℝ) (Real.log ‖z - t‖))
      hint_pos.aestronglyMeasurable
    exact this.symm
  have h2 : (∫⁻ t : ℂ, logInvPosENN z t ∂μ).toReal = ∫ t : ℂ, max 0 (-Real.log ‖z - t‖) ∂μ := by
    have := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => le_max_left (0 : ℝ) (-Real.log ‖z - t‖))
      hint_neg.aestronglyMeasurable
    rw [this]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with t ht
    simp [logInvPosENN, ht]
  unfold logPotentialEReal logPotential
  rw [ereal_coe_ennreal_eq_toReal hpos_lt.ne, ereal_coe_ennreal_eq_toReal hinv_nt,
    h1, h2, ← EReal.coe_sub, ← integral_sub hint_pos hint_neg, ← hlog_eq]

lemma logPotentialEReal_add_measure (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (z : ℂ) :
    logPotentialEReal (μ₁ + μ₂) z = logPotentialEReal μ₁ z + logPotentialEReal μ₂ z := by
  have hpos1 := (lintegral_logPosENN_pt_lt_top μ₁ hsupp₁ z).ne
  have hpos2 := (lintegral_logPosENN_pt_lt_top μ₂ hsupp₂ z).ne
  unfold logPotentialEReal
  rw [lintegral_add_measure, lintegral_add_measure]
  set A₁ := ∫⁻ t : ℂ, logPosENN z t ∂μ₁
  set A₂ := ∫⁻ t : ℂ, logPosENN z t ∂μ₂
  set B₁ := ∫⁻ t : ℂ, logInvPosENN z t ∂μ₁
  set B₂ := ∫⁻ t : ℂ, logInvPosENN z t ∂μ₂
  by_cases hB₁ : B₁ = ⊤
  · rw [hB₁, top_add, EReal.coe_ennreal_top,
      ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hpos1, hpos2⟩),
      ereal_coe_ennreal_eq_toReal hpos1,
      ereal_coe_sub_top, ereal_coe_sub_top]
    exact (EReal.bot_add _).symm
  · by_cases hB₂ : B₂ = ⊤
    · rw [hB₂, add_top, EReal.coe_ennreal_top,
        ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hpos1, hpos2⟩),
        ereal_coe_ennreal_eq_toReal hpos2,
        ereal_coe_sub_top, ereal_coe_sub_top]
      exact (EReal.add_bot _).symm
    · rw [ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hpos1, hpos2⟩),
        ereal_coe_ennreal_eq_toReal (ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩),
        ereal_coe_ennreal_eq_toReal hpos1, ereal_coe_ennreal_eq_toReal hB₁,
        ereal_coe_ennreal_eq_toReal hpos2, ereal_coe_ennreal_eq_toReal hB₂,
        ENNReal.toReal_add hpos1 hpos2, ENNReal.toReal_add hB₁ hB₂,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring

/-- Representation of `logPotentialEReal μ z` via `logKernelENN D` when `‖z‖ ≤ M`. -/
lemma logPotentialEReal_eq_sub_lintegral_logKernelENN (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R M : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) {z : ℂ} (hz : ‖z‖ ≤ M) :
    logPotentialEReal μ z =
      (((μ Set.univ).toReal * Real.log (2 * max (max R M) 1) : ℝ) : EReal) -
        ((∫⁻ t : ℂ, logKernelENN (2 * max (max R M) 1) z t ∂μ : ℝ≥0∞) : EReal) := by
  set D := 2 * max (max R M) 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right (max R M) (1 : ℝ)]
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hpt : ∀ᵐ t ∂μ,
      logInvPosENN z t + ENNReal.ofReal (Real.log D) = logKernelENN D z t + logPosENN z t := by
    filter_upwards [hmem] with t ht
    have hzt : ‖z - t‖ ≤ D := by
      have htR : ‖t‖ ≤ R := by simpa using ht
      calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
        _ ≤ M + R := add_le_add hz htR
        _ ≤ max R M + max R M := add_le_add (le_max_right R M) (le_max_left R M)
        _ ≤ D := by dsimp [D]; linarith [le_max_left (max R M) (1 : ℝ)]
    by_cases hEq : z = t
    · simp [logInvPosENN, logKernelENN, hEq]
    · have hpos : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      have hlog_le : Real.log ‖z - t‖ ≤ Real.log D := Real.log_le_log hpos hzt
      simp only [logInvPosENN, logKernelENN, logPosENN, hEq, ↓reduceIte]
      rw [← ENNReal.ofReal_add (le_max_left _ _) hlogD_nn,
        ← ENNReal.ofReal_add (by linarith) (le_max_left _ _)]
      congr 1
      by_cases h1 : 0 ≤ Real.log ‖z - t‖
      · rw [max_eq_left (by linarith), max_eq_right h1]; ring
      · push Not at h1
        rw [max_eq_right (by linarith), max_eq_left h1.le]; ring
  have hsum : (∫⁻ t : ℂ, logInvPosENN z t ∂μ) + ENNReal.ofReal (Real.log D) * μ Set.univ =
      (∫⁻ t : ℂ, logKernelENN D z t ∂μ) + (∫⁻ t : ℂ, logPosENN z t ∂μ) := by
    have hmeas1 : Measurable (fun t : ℂ => logInvPosENN z t) :=
      measurable_logInvPosENN.comp (measurable_const.prodMk measurable_id)
    have hmeas2 : Measurable (fun t : ℂ => logKernelENN D z t) :=
      (measurable_logKernelENN D).comp (measurable_const.prodMk measurable_id)
    calc (∫⁻ t : ℂ, logInvPosENN z t ∂μ) + ENNReal.ofReal (Real.log D) * μ Set.univ
        = (∫⁻ t : ℂ, logInvPosENN z t ∂μ) + ∫⁻ _t : ℂ, ENNReal.ofReal (Real.log D) ∂μ := by
            rw [lintegral_const]
      _ = ∫⁻ t : ℂ, (logInvPosENN z t + ENNReal.ofReal (Real.log D)) ∂μ :=
            (lintegral_add_left hmeas1 _).symm
      _ = ∫⁻ t : ℂ, (logKernelENN D z t + logPosENN z t) ∂μ := lintegral_congr_ae hpt
      _ = (∫⁻ t : ℂ, logKernelENN D z t ∂μ) + (∫⁻ t : ℂ, logPosENN z t ∂μ) :=
            lintegral_add_left hmeas2 _
  have hpos_nt := (lintegral_logPosENN_pt_lt_top μ hsupp z).ne
  have hC_nt : ENNReal.ofReal (Real.log D) * μ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
  unfold logPotentialEReal
  set A := ∫⁻ t : ℂ, logPosENN z t ∂μ
  set B := ∫⁻ t : ℂ, logInvPosENN z t ∂μ
  set Kval := ∫⁻ t : ℂ, logKernelENN D z t ∂μ
  set C := ENNReal.ofReal (Real.log D) * μ Set.univ
  have hC_real : C.toReal = (μ Set.univ).toReal * Real.log D := by
    dsimp [C]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlogD_nn, mul_comm]
  by_cases hB : B = ⊤
  · have hK : Kval = ⊤ := by
      by_contra hK_ne
      have h1 : B + C = ⊤ := by rw [hB, top_add]
      rw [hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hK_ne, hpos_nt⟩ h1
    rw [hB, hK, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt,
      ereal_coe_sub_top, ereal_coe_sub_top]
  · have hK : Kval ≠ ⊤ := by
      intro hKt
      have h1 : Kval + A = ⊤ := by rw [hKt, top_add]
      rw [← hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hB, hC_nt⟩ h1
    have hreal : B.toReal + C.toReal = Kval.toReal + A.toReal := by
      have := congr_arg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add hB hC_nt, ENNReal.toReal_add hK hpos_nt] at this
    rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hB,
      ereal_coe_ennreal_eq_toReal hK, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; linarith

/-- Upper semicontinuity of `logPotentialEReal μ`: if `logPotentialEReal μ z₀ < a`, then
`logPotentialEReal μ z < a` for `z` near `z₀`. -/
lemma logPotentialEReal_upperSemicontinuous (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) (z₀ : ℂ) {a : ℝ}
    (hlt : logPotentialEReal μ z₀ < (a : EReal)) :
    ∀ᶠ z in 𝓝 z₀, logPotentialEReal μ z < (a : EReal) := by
  set M := ‖z₀‖ + 1
  set D := 2 * max (max R M) 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right (max R M) (1 : ℝ)]
  have hD_pos : 0 < D := by linarith
  have hmem : ∀ᵐ t ∂μ, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hz₀_le : ‖z₀‖ ≤ M := by dsimp [M]; linarith
  have hrep : ∀ z ∈ ball z₀ 1,
      logPotentialEReal μ z = (((μ Set.univ).toReal * Real.log D : ℝ) : EReal) -
        ((∫⁻ t : ℂ, logKernelENN D z t ∂μ : ℝ≥0∞) : EReal) := fun z hz => by
    have hzM : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_sub_le z z₀
      have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      dsimp [M]; linarith
    exact logPotentialEReal_eq_sub_lintegral_logKernelENN μ hsupp hzM
  set c := (μ Set.univ).toReal * Real.log D - a
  by_cases hc_neg : c < 0
  · -- Then (μ univ).toReal * log D < a, so logPotentialEReal μ z < a for ALL z ∈ ball z₀ 1!
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [hrep z hz]
    set Kz := ∫⁻ t : ℂ, logKernelENN D z t ∂μ
    by_cases hKz : Kz = ⊤
    · rw [hKz, EReal.coe_ennreal_top, ereal_coe_sub_top]; exact EReal.bot_lt_coe a
    · rw [ereal_coe_ennreal_eq_toReal hKz, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      dsimp [c] at hc_neg
      linarith [ENNReal.toReal_nonneg (a := Kz)]
  push Not at hc_neg
  have hc_lt : ENNReal.ofReal c < ∫⁻ t : ℂ, logKernelENN D z₀ t ∂μ := by
    have h0 := hrep z₀ (mem_ball_self zero_lt_one)
    rw [h0] at hlt
    set K0 := ∫⁻ t : ℂ, logKernelENN D z₀ t ∂μ
    by_cases hK0 : K0 = ⊤
    · rw [hK0]; exact ENNReal.ofReal_lt_top
    · rw [ereal_coe_ennreal_eq_toReal hK0, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
      have h1 : c < K0.toReal := by dsimp [c]; linarith
      rw [← ENNReal.ofReal_toReal hK0]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc_neg h1)).mpr h1
  -- Express ∫⁻ logKernelENN D z t ∂μ as iSup over truncations n : ℕ for z ∈ ball z₀ 1
  have hsup : ∀ z ∈ ball z₀ 1,
      ∫⁻ t : ℂ, logKernelENN D z t ∂μ =
        ⨆ n : ℕ, ∫⁻ t : ℂ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) ∂μ := by
    intro z hz
    have hzM : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      dsimp [M]; linarith
    have hmono : Monotone fun (n : ℕ) (t : ℂ) => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) := by
      intro m n hmn t
      refine ENNReal.ofReal_le_ofReal ?_
      unfold logKernelTrunc
      split_ifs
      · exact Nat.cast_le.mpr hmn
      · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    have hmeas : ∀ n : ℕ, Measurable fun t : ℂ => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) := fun n =>
      ENNReal.measurable_ofReal.comp
        ((continuous_logKernelTrunc D n hD_pos).comp (continuous_const.prodMk continuous_id)).measurable
    rw [← lintegral_iSup hmeas hmono]
    refine lintegral_congr_ae ?_
    filter_upwards [hmem] with t ht
    unfold logKernelENN logKernelTrunc
    split_ifs with heq
    · simp_rw [ENNReal.ofReal_natCast]; exact ENNReal.iSup_natCast.symm
    · symm
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      exact le_iSup_of_le ⌈Real.log D - Real.log ‖z - t‖⌉₊
        (ENNReal.ofReal_le_ofReal (le_min le_rfl (Nat.le_ceil _)))
  rw [hsup z₀ (mem_ball_self zero_lt_one), lt_iSup_iff] at hc_lt
  rcases hc_lt with ⟨n, hn⟩
  -- For fixed n, z ↦ ∫ t, logKernelTrunc D n z t ∂μ is continuous on ball z₀ 1
  have hcont_n : ContinuousAt (fun z : ℂ => ∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ) z₀ := by
    refine continuousAt_of_dominated (bound := fun _ => (n : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun z =>
        ((continuous_logKernelTrunc D n hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      have hzM : ‖z‖ ≤ M := by
        have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        dsimp [M]; linarith
      filter_upwards [hmem] with t ht
      have hzt : ‖z - t‖ ≤ D := by
        have htR : ‖t‖ ≤ R := by simpa using ht
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ M + R := add_le_add hzM htR
          _ ≤ max R M + max R M := add_le_add (le_max_right R M) (le_max_left R M)
          _ ≤ D := by dsimp [D]; linarith [le_max_left (max R M) (1 : ℝ)]
      have hnn : 0 ≤ logKernelTrunc D (n : ℝ) z t := by
        unfold logKernelTrunc
        split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hzt)
      have hle : logKernelTrunc D (n : ℝ) z t ≤ (n : ℝ) := by
        unfold logKernelTrunc; split_ifs; exact le_rfl; exact min_le_right _ _
      rw [Real.norm_of_nonneg hnn]; exact hle
    · filter_upwards [hmem] with t _
      exact ((continuous_logKernelTrunc D n hD_pos).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_enn : ContinuousAt (fun z : ℂ => ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ)) z₀ :=
    (ENNReal.continuous_ofReal.continuousAt).comp hcont_n
  have htrunc_eq : ∀ z ∈ ball z₀ 1,
      ∫⁻ t : ℂ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) ∂μ =
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ) := by
    intro z hz
    have hzM : ‖z‖ ≤ M := by
      have : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
      dsimp [M]; linarith
    have hae_nn : ∀ᵐ t ∂μ, 0 ≤ logKernelTrunc D (n : ℝ) z t := by
      filter_upwards [hmem] with t ht
      have hzt : ‖z - t‖ ≤ D := by
        have htR : ‖t‖ ≤ R := by simpa using ht
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ M + R := add_le_add hzM htR
          _ ≤ max R M + max R M := add_le_add (le_max_right R M) (le_max_left R M)
          _ ≤ D := by dsimp [D]; linarith [le_max_left (max R M) (1 : ℝ)]
      unfold logKernelTrunc
      split_ifs with heq
      · exact Nat.cast_nonneg n
      · refine le_min ?_ (Nat.cast_nonneg n)
        exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hzt)
    have hint_n : Integrable (fun t : ℂ => logKernelTrunc D (n : ℝ) z t) μ := by
      refine Integrable.mono' (integrable_const (n : ℝ))
        ((continuous_logKernelTrunc D n hD_pos).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      filter_upwards [hae_nn] with t ht
      rw [Real.norm_of_nonneg ht]
      unfold logKernelTrunc; split_ifs; exact le_rfl; exact min_le_right _ _
    exact (ofReal_integral_eq_lintegral_ofReal hint_n hae_nn).symm
  rw [htrunc_eq z₀ (mem_ball_self zero_lt_one)] at hn
  have hev_lt : ∀ᶠ z in 𝓝 z₀, ENNReal.ofReal c < ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂μ) :=
    hcont_enn.eventually (isOpen_Ioi.mem_nhds hn)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), hev_lt] with z hz hz_lt
  rw [hrep z hz]
  have hK_gt : ENNReal.ofReal c < ∫⁻ t : ℂ, logKernelENN D z t ∂μ := by
    rw [hsup z hz]
    exact lt_of_lt_of_le (htrunc_eq z hz ▸ hz_lt) (le_iSup _ n)
  set Kz := ∫⁻ t : ℂ, logKernelENN D z t ∂μ
  by_cases hKz : Kz = ⊤
  · rw [hKz, EReal.coe_ennreal_top, ereal_coe_sub_top]; exact EReal.bot_lt_coe a
  · rw [ereal_coe_ennreal_eq_toReal hKz, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hK_gt' : ENNReal.ofReal c < ENNReal.ofReal Kz.toReal := by
      rwa [ENNReal.ofReal_toReal hKz]
    have hKz_pos : 0 < Kz.toReal :=
      (ENNReal.toReal_pos_iff.mpr ⟨lt_of_le_of_lt bot_le hK_gt, lt_top_iff_ne_top.mpr hKz⟩)
    have htoReal : c < Kz.toReal := (ENNReal.ofReal_lt_ofReal_iff hKz_pos).mp hK_gt'
    dsimp [c] at htoReal; linarith

/-! ## Section 2: Frostman's first variation and `a.e.` upper bounds -/

/-- Frostman's first variation inequality: for any finite-energy `σ ∈ ProbabilityMeasure K`,
`∫ U_μ dσ ≤ log (logCap K)`. -/
theorem frostman_integral_le {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    (σ : ProbabilityMeasure K) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σ) ≤ Real.log (logCap K) := by
  intro hne μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hsupp_σ : toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σ)
  have hV_nt : robinConst K ≠ ⊤ := ((logCap_pos_iff hK).mp hcap).2
  have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
  have hμ_eq : logEnergy (toComplexMeasure μ) = robinConst K := logEnergy_equilibMeasure hK hne
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ := hμ_eq.symm ▸ hV_nt
  have hmut_nt : mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ) ≠ ⊤ :=
    (mutualLogEnergy_ne_top_and_le _ _ hsupp_μ hsupp_σ hμ_nt hσ).1
  -- Show (robinConst K).toReal ≤ (mutualLogEnergy μ σ).toReal via t → 0⁺
  have hV_le_mut : (robinConst K).toReal ≤
      (mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ)).toReal := by
    set V := (robinConst K).toReal
    set M := (mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ)).toReal
    set S := (logEnergy (toComplexMeasure σ)).toReal
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < V - M := sub_pos.mpr hlt
    -- Pick small t ∈ (0, 1) so 2 (M - V) + t (V - 2 M + S) < 0
    set B := |V - 2 * M + S| + 1
    set t := min (1 / 2 : ℝ) ((V - M) / B)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hdiff (by positivity))
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let ρ := convexCombProb μ σ ht0.le ht1
    have hρ := logEnergy_convexComb (toComplexMeasure μ) (toComplexMeasure σ)
      hsupp_μ hsupp_σ hμ_nt hσ ht0.le ht1
    rw [← toComplexMeasure_convexCombProb μ σ ht0.le ht1] at hρ
    have hmin : robinConst K ≤ logEnergy (toComplexMeasure ρ) := iInf_le _ ρ
    have hmin_r : V ≤ (logEnergy (toComplexMeasure ρ)).toReal :=
      EReal.toReal_le_toReal hmin hV_nb hρ.1
    rw [hρ.2, hμ_eq] at hmin_r
    have hquad : (1 - t) ^ 2 * V + 2 * t * (1 - t) * M + t ^ 2 * S - V =
        t * (2 * (M - V) + t * (V - 2 * M + S)) := by ring
    have hge0 : 0 ≤ t * (2 * (M - V) + t * (V - 2 * M + S)) := by linarith
    have hge0' : 0 ≤ 2 * (M - V) + t * (V - 2 * M + S) :=
      nonneg_of_mul_nonneg_right hge0 ht0
    have htb : t * (V - 2 * M + S) ≤ V - M := by
      have h1 : t * (V - 2 * M + S) ≤ t * B := by
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        exact (le_abs_self _).trans (by dsimp [B]; linarith)
      have h2 : t * B ≤ ((V - M) / B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      rw [div_mul_cancel₀ _ (by dsimp [B]; positivity)] at h2
      exact h1.trans h2
    linarith
  -- Convert mutualLogEnergy to -∫ U_μ dσ
  have hmut_symm : mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure μ) =
      mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ) := by
    have hcomm : ∀ (f : ℂ → ℂ → ℝ≥0∞), (∀ x y, f x y = f y x) → Measurable (fun p : ℂ × ℂ => f p.1 p.2) →
        ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure μ)) =
          ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure σ)) := by
      intro f hf hmf
      rw [lintegral_prod _ hmf.aemeasurable, lintegral_prod _ hmf.aemeasurable,
        lintegral_lintegral_swap hmf.aemeasurable]
      congr 1; ext x; congr 1; ext y; exact hf y x
    unfold mutualLogEnergy
    rw [hcomm logInvPosENN (fun x y => by
        unfold logInvPosENN; by_cases h : x = y
        · simp [h]
        · simp [h, Ne.symm h, norm_sub_rev]) measurable_logInvPosENN,
      hcomm logPosENN (fun x y => by unfold logPosENN; rw [norm_sub_rev]) measurable_logPosENN]
  have hint := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σ) (toComplexMeasure μ)
    hsupp_σ hsupp_μ (hmut_symm.symm ▸ hmut_nt)
  have hFub : ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂((toComplexMeasure σ).prod (toComplexMeasure μ)) =
      ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σ) :=
    integral_prod (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) hint.1
  rw [log_logCap hK hcap]
  have hEq : (mutualLogEnergy (toComplexMeasure μ) (toComplexMeasure σ)).toReal =
      -∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σ) := by
    rw [← hmut_symm, hint.2.2, hFub]
  linarith

/-- Frostman upper bound `σ`-a.e. for every finite-energy `σ ∈ ProbabilityMeasure K`. -/
theorem frostman_ae_le_of_finite_energy {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    (σ : ProbabilityMeasure K) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∀ᵐ z ∂(toComplexMeasure σ),
      logPotentialEReal (toComplexMeasure μ) z ≠ ⊥ ∧
        logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) := by
  intro hne μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  set D := 2 * max R 1
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hsupp_σ : toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σ)
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ :=
    (logEnergy_equilibMeasure hK hne).symm ▸ ((logCap_pos_iff hK).mp hcap).2
  have hmut_nt : mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure μ) ≠ ⊤ :=
    (mutualLogEnergy_ne_top_and_le _ _ hsupp_σ hsupp_μ hσ hμ_nt).1
  have hint_prod := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σ) (toComplexMeasure μ)
    hsupp_σ hsupp_μ hmut_nt
  -- First, logPotentialEReal μ z ≠ ⊥ for σC-a.e. z
  have hae_nb : ∀ᵐ z ∂(toComplexMeasure σ), logPotentialEReal (toComplexMeasure μ) z ≠ ⊥ := by
    have hinv_nt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure μ)) ≠ ⊤ := by
      intro htop
      apply hmut_nt
      unfold mutualLogEnergy
      have hpos_lt := lintegral_logPosENN_lt_top (toComplexMeasure σ) (toComplexMeasure μ) hsupp_σ hsupp_μ
      rw [htop, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_lt.ne, EReal.top_sub_coe]
    rw [lintegral_prod _ measurable_logInvPosENN.aemeasurable] at hinv_nt
    have hae_fin := ae_lt_top (measurable_logInvPosENN.lintegral_prod_right') hinv_nt
    filter_upwards [hae_fin] with z hz
    exact (logPotentialEReal_ne_bot_iff (toComplexMeasure μ) hsupp_μ z).mpr hz.ne
  -- Second, logPotential μ z ≤ log (logCap K) for σC-a.e. z
  have hae_le : ∀ᵐ z ∂(toComplexMeasure σ),
      logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) := by
    let A : Set ℂ := {z : ℂ | Real.log (logCap K) < logPotential (toComplexMeasure μ) z}
    have hmeas_U : Measurable (logPotential (toComplexMeasure μ)) :=
      ((by fun_prop : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖).stronglyMeasurable.integral_prod_right').measurable
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hmeas_U
    rw [ae_iff]
    have hEqA : {a : ℂ | ¬logPotential (toComplexMeasure μ) a ≤ Real.log (logCap K)} = A := by
      ext z; simp [A]
    rw [hEqA]
    by_contra hpos_ne
    have hA_pos : 0 < toComplexMeasure σ A := pos_iff_ne_zero.mpr hpos_ne
    have hA_lt : toComplexMeasure σ A < ⊤ := measure_lt_top _ _
    -- Define restricted probability measure σA on K
    let AK : Set K := ((↑) : K → ℂ) ⁻¹' A
    have hAK_meas : MeasurableSet AK := continuous_subtype_val.measurable hA_meas
    have hAK_mass : σ.toMeasure AK = toComplexMeasure σ A :=
      (Measure.map_apply continuous_subtype_val.measurable hA_meas).symm
    let σA : ProbabilityMeasure K :=
      ⟨(σ.toMeasure AK)⁻¹ • σ.toMeasure.restrict AK, by
        constructor
        rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel (hAK_mass ▸ hpos_ne) (hAK_mass ▸ hA_lt.ne)]⟩
    have hσA_C : toComplexMeasure σA = (toComplexMeasure σ A)⁻¹ • (toComplexMeasure σ).restrict A := by
      change Measure.map ((↑) : K → ℂ) ((σ.toMeasure AK)⁻¹ • σ.toMeasure.restrict AK) =
        (toComplexMeasure σ A)⁻¹ • (toComplexMeasure σ).restrict A
      rw [Measure.map_smul, hAK_mass]
      congr 1
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        Measure.restrict_apply (continuous_subtype_val.measurable hs),
        Measure.restrict_apply hs, toComplexMeasure,
        Measure.map_apply continuous_subtype_val.measurable (hs.inter hA_meas)]
      rfl
    have hσA_le : toComplexMeasure σA ≤ (toComplexMeasure σ A)⁻¹ • toComplexMeasure σ := by
      rw [hσA_C]
      exact Measure.le_iff.mpr fun s _ => by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self
    have hσA_fin : logEnergy (toComplexMeasure σA) ≠ ⊤ := by
      have hsupp_A : toComplexMeasure σA (closedBall (0 : ℂ) R)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σA)
      have hK_σ_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure σ)) ≠ ⊤ := by
        have heq := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ) (toComplexMeasure σ) hsupp_σ hsupp_σ
        rw [mutualLogEnergy_self] at heq
        intro htop
        rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
        exact hσ heq
      have hprod_le : (toComplexMeasure σA).prod (toComplexMeasure σA) ≤
          ((toComplexMeasure σ A)⁻¹ * (toComplexMeasure σ A)⁻¹) •
            ((toComplexMeasure σ).prod (toComplexMeasure σ)) := by
        have hinv_nt : (toComplexMeasure σ A)⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr hA_pos).ne
        have : IsFiniteMeasure ((toComplexMeasure σ A)⁻¹ • toComplexMeasure σ) :=
          ⟨by
            rw [Measure.smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hA_pos) (measure_lt_top _ _)⟩
        calc (toComplexMeasure σA).prod (toComplexMeasure σA)
            ≤ ((toComplexMeasure σ A)⁻¹ • toComplexMeasure σ).prod
                ((toComplexMeasure σ A)⁻¹ • toComplexMeasure σ) := Measure.prod_mono hσA_le hσA_le
          _ = ((toComplexMeasure σ A)⁻¹ * (toComplexMeasure σ A)⁻¹) •
                ((toComplexMeasure σ).prod (toComplexMeasure σ)) := by
                rw [measure_smul_prod _ hinv_nt, measure_prod_smul _ hinv_nt, smul_smul]
      have hK_A_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σA).prod (toComplexMeasure σA)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono' hprod_le le_rfl) ?_)
        rw [lintegral_smul_measure, smul_eq_mul]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hA_pos) (ENNReal.inv_lt_top.mpr hA_pos))
          (lt_top_iff_ne_top.mpr hK_σ_nt)
      rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ hsupp_A hsupp_A,
        ereal_coe_ennreal_eq_toReal hK_A_nt, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hupper := frostman_integral_le hK hcap σA hσA_fin
    -- On the other hand, U_μ > log (logCap K) on A and σA is supported on A!
    have hint_U : Integrable (logPotential (toComplexMeasure μ)) (toComplexMeasure σA) := by
      have hmut_A := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σA) (toComplexMeasure μ)
        (measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σA))
        hsupp_μ hσA_fin hμ_nt).1
      have hp := (integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σA) (toComplexMeasure μ)
        (measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed σA))
        hsupp_μ hmut_A).1
      exact hp.integral_prod_left
    have hae_gt : ∀ᵐ z ∂(toComplexMeasure σA), Real.log (logCap K) < logPotential (toComplexMeasure μ) z := by
      rw [hσA_C, ae_iff, Measure.smul_apply, smul_eq_mul]
      have h0 : (toComplexMeasure σ).restrict A
          {a : ℂ | ¬Real.log (logCap K) < logPotential (toComplexMeasure μ) a} = 0 :=
        ae_iff.mp (by filter_upwards [ae_restrict_mem hA_meas] with z hz; exact hz)
      rw [h0, mul_zero]
    have hgt : Real.log (logCap K) < ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure σA) := by
      have h1 : 0 < ∫ z : ℂ, (logPotential (toComplexMeasure μ) z - Real.log (logCap K)) ∂(toComplexMeasure σA) := by
        refine integral_pos_iff_support_of_nonneg_ae ?_ (hint_U.sub (integrable_const _)) |>.mpr ?_
        · filter_upwards [hae_gt] with z hz
          dsimp only [Pi.zero_apply, Pi.sub_apply]
          linarith
        · have hsub : A ⊆ Function.support (fun z => logPotential (toComplexMeasure μ) z - Real.log (logCap K)) :=
            fun z hz => ne_of_gt (sub_pos.mpr hz)
          have hmeas_A : toComplexMeasure σA A = 1 := by
            rw [hσA_C, Measure.smul_apply, Measure.restrict_apply hA_meas, Set.inter_self,
              smul_eq_mul, ENNReal.inv_mul_cancel hpos_ne hA_lt.ne]
          exact lt_of_lt_of_le zero_lt_one (hmeas_A ▸ measure_mono hsub)
      rw [integral_sub hint_U (integrable_const _), integral_const, probReal_univ, one_smul] at h1
      linarith
    linarith
  exact hae_nb.and hae_le

/-- `U_μ(z) = log (logCap K)` for `μ`-a.e. `z`. -/
theorem frostman_ae_eq_self {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∀ᵐ z ∂(toComplexMeasure μ),
      logPotentialEReal (toComplexMeasure μ) z = (Real.log (logCap K) : EReal) := by
  intro hne μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hμ_eq : logEnergy (toComplexMeasure μ) = robinConst K := logEnergy_equilibMeasure hK hne
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ := hμ_eq.symm ▸ ((logCap_pos_iff hK).mp hcap).2
  have hae := frostman_ae_le_of_finite_energy hK hcap μ hμ_nt
  have hint_prod := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure μ) (toComplexMeasure μ)
    hsupp_μ hsupp_μ hμ_nt
  have hint_U : Integrable (logPotential (toComplexMeasure μ)) (toComplexMeasure μ) :=
    hint_prod.1.integral_prod_left
  have hint_val : ∫ z : ℂ, logPotential (toComplexMeasure μ) z ∂(toComplexMeasure μ) =
      Real.log (logCap K) := by
    rw [log_logCap hK hcap, ← hμ_eq, ← mutualLogEnergy_self, hint_prod.2.2,
      integral_prod _ hint_prod.1, neg_neg]
    rfl
  have hzero : ∫ z : ℂ, (Real.log (logCap K) - logPotential (toComplexMeasure μ) z)
      ∂(toComplexMeasure μ) = 0 := by
    rw [integral_sub (integrable_const _) hint_U, integral_const, probReal_univ, one_smul, hint_val, sub_self]
  have hae_eq : ∀ᵐ z ∂(toComplexMeasure μ),
      Real.log (logCap K) - logPotential (toComplexMeasure μ) z = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ((integrable_const _).sub hint_U)).mp hzero
    filter_upwards [hae] with z hz
    dsimp only [Pi.sub_apply, Pi.zero_apply]
    linarith [hz.2]
  filter_upwards [hae, hae_eq] with z hz heq
  have hval : logPotential (toComplexMeasure μ) z = Real.log (logCap K) := by linarith
  rw [(integrable_and_eq_of_logPotentialEReal_ne_bot (toComplexMeasure μ) hsupp_μ hz.1).2.2, hval]

/-- Normalized planar area on any bounded measurable set of positive area has finite logarithmic energy. -/
lemma volume_restrict_has_finite_energy {A : Set ℂ} (_hA_meas : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A) :
    logEnergy ((volume A)⁻¹ • volume.restrict A) ≠ ⊤ := by
  rcases hA_bdd.subset_closedBall (0 : ℂ) with ⟨R, hAR⟩
  have hA_lt : volume A < ⊤ := lt_of_le_of_lt (measure_mono hAR) measure_closedBall_lt_top
  let ν : Measure ℂ := (volume A)⁻¹ • volume.restrict A
  have : IsProbabilityMeasure ν := by
    constructor
    simp [ν, ENNReal.inv_mul_cancel hA_pos.ne' hA_lt.ne]
  have hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0 := by
    dsimp [ν]
    rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
    have : (closedBall (0 : ℂ) R)ᶜ ∩ A = ∅ := Set.subset_eq_empty (fun z hz => hz.1 (hAR hz.2)) rfl
    rw [this, measure_empty, mul_zero]
  obtain ⟨C, hC_nn, hC⟩ := lintegral_abs_log_norm_le_const R R
  have hinv_lt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν) < ⊤ := by
    rw [lintegral_prod _ measurable_logInvPosENN.aemeasurable]
    have hinner : ∀ t ∈ closedBall (0 : ℂ) R, ∫⁻ z : ℂ, logInvPosENN z t ∂ν ≤
        (volume A)⁻¹ * ENNReal.ofReal C := by
      intro t ht
      dsimp [ν]
      rw [lintegral_smul_measure, smul_eq_mul]
      gcongr
      calc ∫⁻ z in A, logInvPosENN z t ∂volume
          ≤ ∫⁻ z in closedBall (0 : ℂ) R, logInvPosENN z t ∂volume :=
            lintegral_mono_set hAR
        _ ≤ ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal |Real.log ‖z - t‖| ∂volume := by
            refine lintegral_mono_ae ?_
            have hae_ne' : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R)), z ≠ t := by
              rw [ae_iff]
              have : {z : ℂ | ¬z ≠ t} = {t} := by ext z; simp
              rw [this, Measure.restrict_apply (measurableSet_singleton t)]
              exact measure_mono_null Set.inter_subset_left (measure_singleton t)
            filter_upwards [hae_ne'] with z hne
            simp only [logInvPosENN, hne, ↓reduceIte]
            refine ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
        _ ≤ ENNReal.ofReal C := hC t ht
    have hmem : ∀ᵐ t ∂ν, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
    have hsymm : ∫⁻ z : ℂ, ∫⁻ t : ℂ, logInvPosENN z t ∂ν ∂ν =
        ∫⁻ t : ℂ, ∫⁻ z : ℂ, logInvPosENN z t ∂ν ∂ν :=
      lintegral_lintegral_swap measurable_logInvPosENN.aemeasurable
    rw [hsymm]
    calc ∫⁻ t : ℂ, ∫⁻ z : ℂ, logInvPosENN z t ∂ν ∂ν
        ≤ ∫⁻ _t : ℂ, (volume A)⁻¹ * ENNReal.ofReal C ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmem] with t ht
          exact hinner t ht
      _ = (volume A)⁻¹ * ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hA_pos) ENNReal.ofReal_lt_top
  unfold logEnergy
  have hpos_lt := lintegral_logPosENN_lt_top ν ν hsupp hsupp
  rw [ereal_coe_ennreal_eq_toReal hinv_lt.ne, ereal_coe_ennreal_eq_toReal hpos_lt.ne, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

/-- `U_μ(z) ≤ log (logCap K)` for `volume`-a.e. `z ∈ K`. -/
theorem frostman_ae_le_volume {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    ∀ᵐ z ∂(volume.restrict K), logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) := by
  intro hne μ
  by_cases hvol : volume K = 0
  · simp [Measure.restrict_eq_zero.mpr hvol]
  · have hpos : 0 < volume K := pos_iff_ne_zero.mpr hvol
    have hlt : volume K < ⊤ := hK.measure_lt_top
    let νC : Measure ℂ := (volume K)⁻¹ • volume.restrict K
    have hνC_fin : logEnergy νC ≠ ⊤ :=
      volume_restrict_has_finite_energy hK.measurableSet hK.isBounded hpos
    -- Pull back νC to a ProbabilityMeasure K via comap Subtype.val
    let σ : ProbabilityMeasure K :=
      ⟨νC.comap ((↑) : K → ℂ), by
        constructor
        have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
          hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
        rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinj.measurableSet_image.mpr hs)
          _ MeasurableSet.univ]
        simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, νC,
          Measure.smul_apply, smul_eq_mul]
        rw [Measure.restrict_apply hK.measurableSet, Set.inter_self,
          ENNReal.inv_mul_cancel hvol hlt.ne]⟩
    have hσC : toComplexMeasure σ = νC := by
      have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
        hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
      refine Measure.ext fun s hs => ?_
      change Measure.map ((↑) : K → ℂ) (νC.comap ((↑) : K → ℂ)) s = νC s
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        Measure.comap_apply _ Subtype.val_injective (fun t ht => hinj.measurableSet_image.mpr ht)
          _ (continuous_subtype_val.measurable hs)]
      have himg : ((↑) : K → ℂ) '' (((↑) : K → ℂ) ⁻¹' s) = s ∩ K := by
        ext z; simp [and_comm]
      rw [himg]
      dsimp only [νC]
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.restrict_apply (hs.inter hK.measurableSet), Set.inter_assoc, Set.inter_self,
        Measure.restrict_apply hs]
    have hae := frostman_ae_le_of_finite_energy hK hcap σ (hσC.symm ▸ hνC_fin)
    rw [hσC] at hae
    have hae' : ∀ᵐ z ∂νC, logPotential (toComplexMeasure μ) z ≤ Real.log (logCap K) :=
      hae.mono fun _ hz => hz.2
    rw [ae_iff] at hae' ⊢
    dsimp [νC] at hae'
    exact (mul_eq_zero.mp hae').resolve_left (ENNReal.inv_ne_zero.mpr hlt.ne)

/-! ## Section 3: Circle mean value property and maximum principle -/

/-- Exact evaluation of `circleAverage (fun z => Real.log ‖z - a‖) c ρ` for `ρ > 0`. -/
lemma circleAverage_log_norm_sub_eq_max {c a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    circleAverage (fun z : ℂ => Real.log ‖z - a‖) c ρ =
      if c = a then Real.log ρ else max (Real.log ρ) (Real.log ‖c - a‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ.ne']
  split_ifs with hca
  · simp [hca]
  · have hpos : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hca)
    rw [Real.posLog_def]
    simp only [Pi.sup_apply, Pi.zero_apply]
    change Real.log ρ + max (0 : ℝ) (Real.log (ρ⁻¹ * ‖c - a‖)) = max (Real.log ρ) (Real.log ‖c - a‖)
    rw [Real.log_mul (inv_ne_zero hρ.ne') hpos.ne', Real.log_inv]
    by_cases h : ‖c - a‖ ≤ ρ
    · have hle : -Real.log ρ + Real.log ‖c - a‖ ≤ 0 := by
        have := Real.log_le_log hpos h; linarith
      rw [max_eq_left hle, add_zero, max_eq_left (Real.log_le_log hpos h)]
    · push Not at h
      have hgt : 0 ≤ -Real.log ρ + Real.log ‖c - a‖ := by
        have := Real.log_lt_log hρ h; linarith
      rw [max_eq_right hgt, max_eq_right (Real.log_lt_log hρ h).le]
      ring

/-- Fubini formula for the circle average of a logarithmic potential `logPotential ν`. -/
lemma circleAverage_logPotential_eq (ν : Measure ℂ) [IsFiniteMeasure ν]
    {R : ℝ} (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    circleAverage (logPotential ν) c ρ =
      ∫ t : ℂ, (if c = t then Real.log ρ else max (Real.log ρ) (Real.log ‖c - t‖)) ∂ν := by
  have hmem : ∀ᵐ t ∂ν, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  set M := ‖c‖ + ρ + max R 0 + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg c, le_max_right R 0]
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  -- Show (θ, t) ↦ Real.log ‖circleMap c ρ θ - t‖ is integrable on Ioc 0 (2π) × ℂ
  have hprod_int : Integrable (fun p : ℝ × ℂ => Real.log ‖circleMap c ρ p.1 - p.2‖)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod ν) := by
    refine ⟨(by fun_prop : Measurable fun p : ℝ × ℂ => Real.log ‖circleMap c ρ p.1 - p.2‖).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℂ => ‖Real.log ‖circleMap c ρ p.1 - p.2‖‖ₑ).aemeasurable,
      lintegral_lintegral_swap (by fun_prop : Measurable fun p : ℝ × ℂ => ‖Real.log ‖circleMap c ρ p.1 - p.2‖‖ₑ).aemeasurable]
    have hinner : ∀ t ∈ closedBall (0 : ℂ) R,
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖Real.log ‖circleMap c ρ θ - t‖‖ₑ ∂volume ≤
          ENNReal.ofReal ((2 * Real.pi) * (2 * Real.log M - Real.log ρ)) := by
      intro t ht
      have hci : CircleIntegrable (fun z : ℂ => Real.log ‖z - t‖) c ρ :=
        circleIntegrable_log_norm_sub_const ρ
      have hint_θ : IntegrableOn (fun θ : ℝ => Real.log ‖circleMap c ρ θ - t‖) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hci
      have hbd_θ : ∀ θ : ℝ, Real.log ‖circleMap c ρ θ - t‖ ≤ Real.log M := fun θ => by
        have htR : ‖t‖ ≤ R := by simpa using ht
        have hdist : ‖circleMap c ρ θ - t‖ ≤ M := calc
          ‖circleMap c ρ θ - t‖ = ‖(circleMap c ρ θ - c) + (c - t)‖ := by ring_nf
          _ ≤ ‖circleMap c ρ θ - c‖ + ‖c - t‖ := norm_add_le _ _
          _ ≤ |ρ| + (‖c‖ + ‖t‖) := by
              rw [circleMap_sub_center, norm_circleMap_zero]
              gcongr
              exact norm_sub_le c t
          _ ≤ ρ + (‖c‖ + max R 0) := by
              rw [abs_of_pos hρ]; linarith [htR.trans (le_max_left R 0)]
          _ ≤ M := by dsimp [M]; linarith
        by_cases h0 : ‖circleMap c ρ θ - t‖ = 0
        · rw [h0, Real.log_zero]; exact hlogM_nn
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hdist
      have habs_le : ∀ θ : ℝ, |Real.log ‖circleMap c ρ θ - t‖| ≤
          2 * Real.log M - Real.log ‖circleMap c ρ θ - t‖ := fun θ => by
        have h1 := hbd_θ θ
        rcases le_total 0 (Real.log ‖circleMap c ρ θ - t‖) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      have hint_abs : IntegrableOn (fun θ : ℝ => |Real.log ‖circleMap c ρ θ - t‖|) (Set.Ioc 0 (2 * Real.pi)) volume :=
        hint_θ.abs
      have hl : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖Real.log ‖circleMap c ρ θ - t‖‖ₑ ∂volume =
          ENNReal.ofReal (∫ θ in Set.Ioc 0 (2 * Real.pi), |Real.log ‖circleMap c ρ θ - t‖| ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
        congr 1; ext θ; rw [Real.enorm_eq_ofReal_abs]
      rw [hl]
      refine ENNReal.ofReal_le_ofReal ?_
      have havg_ge : Real.log ρ ≤ circleAverage (fun z : ℂ => Real.log ‖z - t‖) c ρ := by
        rw [circleAverage_log_norm_sub_eq_max hρ]
        split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      have hint_eq : ∫ θ in Set.Ioc 0 (2 * Real.pi), Real.log ‖circleMap c ρ θ - t‖ ∂volume =
          (2 * Real.pi) * circleAverage (fun z : ℂ => Real.log ‖z - t‖) c ρ := by
        rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
        field_simp [Real.pi_pos.ne']
      calc ∫ θ in Set.Ioc 0 (2 * Real.pi), |Real.log ‖circleMap c ρ θ - t‖| ∂volume
          ≤ ∫ θ in Set.Ioc 0 (2 * Real.pi), (2 * Real.log M - Real.log ‖circleMap c ρ θ - t‖) ∂volume :=
            integral_mono hint_abs ((integrableOn_const (C := 2 * Real.log M) (hs := measure_Ioc_lt_top.ne)).sub hint_θ) habs_le
        _ = (2 * Real.pi) * (2 * Real.log M) -
              ∫ θ in Set.Ioc 0 (2 * Real.pi), Real.log ‖circleMap c ρ θ - t‖ ∂volume := by
            rw [integral_sub (integrableOn_const (C := 2 * Real.log M) (hs := measure_Ioc_lt_top.ne)) hint_θ,
              setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        _ ≤ (2 * Real.pi) * (2 * Real.log M - Real.log ρ) := by
            rw [hint_eq]; nlinarith [Real.pi_pos]
    calc ∫⁻ t : ℂ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ‖Real.log ‖circleMap c ρ θ - t‖‖ₑ ∂volume ∂ν
        ≤ ∫⁻ _t : ℂ, ENNReal.ofReal ((2 * Real.pi) * (2 * Real.log M - Real.log ρ)) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmem] with t ht
          exact hinner t ht
      _ = ENNReal.ofReal ((2 * Real.pi) * (2 * Real.log M - Real.log ρ)) * ν Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  -- Now apply Fubini!
  rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  change (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), ∫ t : ℂ, Real.log ‖circleMap c ρ θ - t‖ ∂ν ∂volume = _
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hca : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Real.log ‖circleMap c ρ θ - t‖ ∂volume =
      circleAverage (fun z : ℂ => Real.log ‖z - t‖) c ρ := by
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  rw [hca, circleAverage_log_norm_sub_eq_max hρ]

/-- Off the support of `ν`, `logPotential ν` satisfies the exact circle mean value property. -/
lemma circleAverage_logPotential_off_support (ν : Measure ℂ) [IsFiniteMeasure ν]
    {S : Set ℂ} {R : ℝ} (hSR : S ⊆ closedBall (0 : ℂ) R) (hsuppS : ν Sᶜ = 0)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hdisj : closedBall c ρ ⊆ Sᶜ) :
    circleAverage (logPotential ν) c ρ = logPotential ν c := by
  have hsuppR : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hSR) hsuppS
  rw [circleAverage_logPotential_eq ν hsuppR c hρ]
  unfold logPotential
  refine integral_congr_ae ?_
  have hmem : ∀ᵐ t ∂ν, t ∈ S := by rwa [ae_iff]
  filter_upwards [hmem] with t ht
  have hgt : ρ < ‖c - t‖ := by
    by_contra hle
    push Not at hle
    exact hdisj (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle) ht
  have hne : c ≠ t := by intro heq; rw [heq, sub_self, norm_zero] at hgt; linarith
  rw [if_neg hne, max_eq_right (Real.log_lt_log hρ hgt).le]

/-- `logPotential ν` is continuous on `Sᶜ` when `ν` is supported on compact `S`. -/
lemma continuousOn_logPotential_compl {S : Set ℂ} (hS : IsCompact S)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hsupp : ν Sᶜ = 0) :
    ContinuousOn (logPotential ν) Sᶜ := by
  intro w₀ hw₀
  have hopen : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen w₀ hw₀ with ⟨r, hr, hball⟩
  rcases hS.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hSR⟩
  have hmem : ∀ᵐ t ∂ν, t ∈ S := by rwa [ae_iff]
  have hdist : ∀ z ∈ ball w₀ (r / 2), ∀ t ∈ S, r / 2 ≤ ‖z - t‖ := by
    intro z hz t ht
    have h1 : r ≤ ‖w₀ - t‖ := by
      by_contra hlt; push Not at hlt
      exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ht
    have h2 : ‖z - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h3 : ‖w₀ - t‖ ≤ ‖w₀ - z‖ + ‖z - t‖ := norm_sub_le_norm_sub_add_norm_sub w₀ z t
    rw [norm_sub_rev w₀ z] at h3
    linarith
  set M := ‖w₀‖ + r / 2 + max R 0 + 1
  set B := max |Real.log (r / 2)| |Real.log M|
  have hcont : ContinuousAt (logPotential ν) w₀ := by
    refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun z =>
        (by fun_prop : Measurable fun t : ℂ => Real.log ‖z - t‖).aestronglyMeasurable
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 2))] with z hz
      filter_upwards [hmem] with t ht
      have hlo : r / 2 ≤ ‖z - t‖ := hdist z hz t ht
      have hhi : ‖z - t‖ ≤ M := by
        have htR : ‖t‖ ≤ R := by simpa using hSR ht
        have hz_le : ‖z‖ ≤ ‖w₀‖ + r / 2 := by
          have : ‖z - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have := norm_sub_norm_le z w₀; linarith
        calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
          _ ≤ (‖w₀‖ + r / 2) + max R 0 := add_le_add hz_le (htR.trans (le_max_left R 0))
          _ ≤ M := by dsimp [M]; linarith
      have h1 : Real.log (r / 2) ≤ Real.log ‖z - t‖ := Real.log_le_log (by positivity) hlo
      have h2 : Real.log ‖z - t‖ ≤ Real.log M := Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_trans (neg_le_abs _) (le_max_left _ _))) (by linarith)
      · exact h2.trans (le_trans (le_abs_self _) (le_max_right _ _))
    · filter_upwards [hmem] with t ht
      have hne : ‖w₀ - t‖ ≠ 0 := by
        have := hdist w₀ (mem_ball_self (by positivity : 0 < r / 2)) t ht
        linarith
      exact ContinuousAt.comp (g := Real.log) (f := fun z : ℂ => ‖z - t‖)
        (Real.continuousAt_log hne) (by fun_prop)
  exact hcont.continuousWithinAt

/-- Strong minimum principle for continuous functions satisfying the circle mean value property
on a connected open set `U ⊆ ℂ`. -/
lemma strong_min_principle_circleMVP {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u U)
    (hMVP : ∀ w ∈ U, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ U ∧ circleAverage u w ρ = u w)
    {m : ℝ} (hge : ∀ w ∈ U, m ≤ u w) {w₀ : ℂ} (hw₀ : w₀ ∈ U) (hatt : u w₀ = m) :
    ∀ w ∈ U, u w = m := by
  let S : Set ℂ := {w ∈ U | u w = m}
  have hS_ne : S.Nonempty := ⟨w₀, hw₀, hatt⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwU, hwm⟩
    rcases hMVP w hwU with ⟨ρ₀, hρ₀, hball_mvp⟩
    refine ⟨ρ₀, hρ₀, fun z hz => ?_⟩
    have hz_dist : ‖z - w‖ < ρ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    by_cases hzw : z = w
    · exact hzw ▸ ⟨hwU, hwm⟩
    · set ρ := ‖z - w‖
      have hρ_pos : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      have ⟨hcb, havg⟩ := hball_mvp ρ ⟨hρ_pos, hz_dist⟩
      have hzU : z ∈ U := hcb (by simp [Metric.mem_closedBall, dist_eq_norm, ρ])
      refine ⟨hzU, ?_⟩
      -- u ≥ m on sphere w ρ, continuous on sphere w ρ, and circleAverage u w ρ = m ⇒ u z = m
      by_contra hne
      have hgt : m < u z := lt_of_le_of_ne (hge z hzU) (Ne.symm hne)
      -- Write z = circleMap w ρ θ₀
      let θ₀ := Complex.arg (z - w)
      have hmap_z : circleMap w ρ θ₀ = z := by
        unfold circleMap
        have h1 := Complex.norm_mul_exp_arg_mul_I (z - w)
        dsimp [ρ, θ₀]
        rw [h1]; ring
      -- Shift θ₀ into [0, 2π)
      set θ₁ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ₁_mem : θ₁ ∈ Set.Ico 0 (2 * Real.pi) := by
        have harg := Complex.neg_pi_lt_arg (z - w)
        have harg2 := Complex.arg_le_pi (z - w)
        dsimp [θ₁]
        split_ifs with h0
        · exact ⟨h0, by linarith [Real.pi_pos]⟩
        · push Not at h0; exact ⟨by linarith, by linarith⟩
      have hmap_z1 : circleMap w ρ θ₁ = z := by
        dsimp [θ₁]
        split_ifs
        · exact hmap_z
        · have hper : circleMap w ρ (θ₀ + 2 * Real.pi) = circleMap w ρ θ₀ := by
            simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
          rw [hper]; exact hmap_z
      have hcont_θ : Continuous (fun θ : ℝ => u (circleMap w ρ θ) - m) := by
        have hcm : Continuous (circleMap w ρ) := continuous_circleMap w ρ
        have hsub : ∀ θ : ℝ, circleMap w ρ θ ∈ U := fun θ =>
          hcb (by simp [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, abs_of_pos hρ_pos])
        exact ((hu_cont.comp_continuous hcm hsub)).sub continuous_const
      have hpos1 : 0 < u (circleMap w ρ θ₁) - m := by rw [hmap_z1]; linarith
      rcases Metric.continuousAt_iff.mp hcont_θ.continuousAt ((u (circleMap w ρ θ₁) - m) / 2) (by linarith) with ⟨δ, hδ, hδ_ball⟩
      -- Find a nontrivial subinterval [a, b] ⊆ [0, 2π] inside ball θ₁ δ
      set a := max 0 (θ₁ - δ / 2)
      set b := min (2 * Real.pi) (θ₁ + δ / 2)
      have hab : a < b := by
        have h1 : 0 < 2 * Real.pi := by positivity
        have h2 : 0 < θ₁ + δ / 2 := by linarith [hθ₁_mem.1]
        have h3 : θ₁ - δ / 2 < 2 * Real.pi := by linarith [hθ₁_mem.2]
        have h4 : θ₁ - δ / 2 < θ₁ + δ / 2 := by linarith
        exact max_lt (lt_min h1 h2) (lt_min h3 h4)
      have hsub_ivl : Set.Ioc a b ⊆ Set.Ioc 0 (2 * Real.pi) :=
        Set.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
      have hge_ab : ∀ θ ∈ Set.Ioc a b, (u (circleMap w ρ θ₁) - m) / 2 ≤ u (circleMap w ρ θ) - m := by
        intro θ hθ
        have hdist_θ : dist θ θ₁ < δ := by
          rw [Real.dist_eq, abs_lt]
          have ha_le : θ₁ - δ / 2 ≤ a := le_max_right _ _
          have hb_le : b ≤ θ₁ + δ / 2 := min_le_right _ _
          constructor <;> linarith [hθ.1, hθ.2]
        have := hδ_ball hdist_θ
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hint_all : IntegrableOn (fun θ : ℝ => u (circleMap w ρ θ) - m) (Set.Ioc 0 (2 * Real.pi)) volume :=
        hcont_θ.integrableOn_Ioc
      have hpos_int : 0 < ∫ θ in Set.Ioc 0 (2 * Real.pi), (u (circleMap w ρ θ) - m) ∂volume := by
        have h1 : 0 < (b - a) * ((u (circleMap w ρ θ₁) - m) / 2) := mul_pos (sub_pos.mpr hab) (by linarith)
        have h2 : (b - a) * ((u (circleMap w ρ θ₁) - m) / 2) ≤
            ∫ θ in Set.Ioc a b, (u (circleMap w ρ θ) - m) ∂volume := by
          have hconst := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hint_all.mono_set hsub_ivl) measurableSet_Ioc hge_ab
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le,
            smul_eq_mul] at hconst
          exact hconst
        have h3 : ∫ θ in Set.Ioc a b, (u (circleMap w ρ θ) - m) ∂volume ≤
            ∫ θ in Set.Ioc 0 (2 * Real.pi), (u (circleMap w ρ θ) - m) ∂volume := by
          refine setIntegral_mono_set hint_all ?_ (Filter.Eventually.of_forall hsub_ivl)
          filter_upwards with θ
          have hcm : circleMap w ρ θ ∈ U :=
            hcb (by simp [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, abs_of_pos hρ_pos])
          dsimp only [Pi.zero_apply]
          linarith [hge _ hcm]
        linarith
      have hzero_int : ∫ θ in Set.Ioc 0 (2 * Real.pi), (u (circleMap w ρ θ) - m) ∂volume = 0 := by
        have hint_u : IntegrableOn (fun θ : ℝ => u (circleMap w ρ θ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
          (hcont_θ.add (continuous_const (y := m))).integrableOn_Ioc.congr
            (Filter.Eventually.of_forall fun θ => by dsimp only [Pi.add_apply]; ring)
        rw [integral_sub hint_u (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
          setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have hca : ∫ θ in Set.Ioc 0 (2 * Real.pi), u (circleMap w ρ θ) ∂volume =
            (2 * Real.pi) * circleAverage u w ρ := by
          rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
          field_simp [Real.pi_pos.ne']
        rw [hca, havg, hwm, sub_self]
      linarith
  have hS_compl_open : IsOpen (U \ S) := by
    have heq : U \ S = U ∩ u ⁻¹' {y : ℝ | y ≠ m} := by ext z; simp [S]
    rw [heq]
    have hcont_sub := continuousOn_iff_continuous_domRestrict.mp hu_cont
    have hopen_pre : IsOpen ((U.domRestrict u) ⁻¹' {y : ℝ | y ≠ m}) :=
      isOpen_ne.preimage hcont_sub
    rw [isOpen_induced_iff] at hopen_pre
    rcases hopen_pre with ⟨V, hV_open, hV_eq⟩
    have : U ∩ u ⁻¹' {y : ℝ | y ≠ m} = U ∩ V := by
      ext z
      constructor
      · rintro ⟨hzU, hzu⟩
        have : (⟨z, hzU⟩ : U) ∈ (U.domRestrict u) ⁻¹' {y : ℝ | y ≠ m} := hzu
        rw [← hV_eq] at this
        exact ⟨hzU, this⟩
      · rintro ⟨hzU, hzV⟩
        have : (⟨z, hzU⟩ : U) ∈ ((↑) : U → ℂ) ⁻¹' V := hzV
        rw [hV_eq] at this
        exact ⟨hzU, this⟩
    rw [this]
    exact hU_open.inter hV_open
  have hdisj : Disjoint S (U \ S) := disjoint_sdiff_self_right
  have hsub : U ⊆ S ∪ (U \ S) := fun z hz => by by_cases h : z ∈ S; exact Or.inl h; exact Or.inr ⟨hz, h⟩
  have hUS_empty : (U ∩ (U \ S)) = ∅ := by
    by_contra hne
    have hne' : (U ∩ (U \ S)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hneS : (U ∩ S).Nonempty := ⟨w₀, hw₀, hw₀, hatt⟩
    rcases hU_conn.isPreconnected S (U \ S) hS_open hS_compl_open hsub hneS hne' with ⟨z, _, hzS, hzNS⟩
    exact hzNS.2 hzS
  intro w hw
  by_contra hne
  have : w ∈ U ∩ (U \ S) := ⟨hw, hw, fun h => hne h.2⟩
  rw [hUS_empty] at this
  exact this

/-- Boundary minimum principle on `Fᶜ` for continuous functions `ℂ → ℝ` satisfying circle MVP
on `Fᶜ` and tending to `+∞` at `∞`. -/
lemma min_principle_compl_compact {F : Set ℂ} (hF : IsCompact F)
    {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hMVP : ∀ w ∈ Fᶜ, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ Fᶜ ∧ circleAverage u w ρ = u w)
    (hinf : ∀ M : ℝ, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → M ≤ u z)
    {m : ℝ} (hF_ge : ∀ x ∈ F, m ≤ u x) :
    ∀ z : ℂ, m ≤ u z := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₁, hz₁⟩
  -- u attains a global minimum on ℂ
  obtain ⟨R₀, hR₀⟩ := hinf (m + 1)
  set R := max R₀ (‖z₁‖ + 1)
  obtain ⟨z_min, hz_min_cb, hmin_cb⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
      ⟨z₁, by simp [Metric.mem_closedBall, R]⟩ hu_cont.continuousOn
  have hmin_all : ∀ z : ℂ, u z_min ≤ u z := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · exact hmin_cb (by simpa using hz)
    · push Not at hz
      have h1 : m + 1 ≤ u z := hR₀ z (le_trans (le_max_left _ _) hz.le)
      have h2 : u z_min ≤ u z₁ := hmin_cb (by simp [Metric.mem_closedBall, R])
      linarith
  have hmin_lt : u z_min < m := lt_of_le_of_lt (hmin_all z₁) hz₁
  have hz_min_compl : z_min ∈ Fᶜ := fun hmem => by linarith [hF_ge z_min hmem]
  -- Consider the connected component W of Fᶜ containing z_min
  let W : Set ℂ := connectedComponentIn Fᶜ z_min
  have hW_sub : W ⊆ Fᶜ := connectedComponentIn_subset Fᶜ z_min
  have hW_open : IsOpen W := hF.isClosed.isOpen_compl.connectedComponentIn
  have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr hz_min_compl
  have hW_mvp : ∀ w ∈ W, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ W ∧ circleAverage u w ρ = u w := by
    intro w hw
    rcases hMVP w (hW_sub hw) with ⟨ρ₀, hρ₀, h1⟩
    refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
    have ⟨hcb, havg⟩ := h1 ρ hρ
    refine ⟨?_, havg⟩
    have hcb_conn : IsConnected (closedBall w ρ) := (convex_closedBall w ρ).isConnected (nonempty_closedBall.mpr hρ.1.le)
    have hw_cb : w ∈ closedBall w ρ := mem_closedBall_self hρ.1.le
    have hcb_sub_comp : closedBall w ρ ⊆ connectedComponentIn Fᶜ w :=
      hcb_conn.isPreconnected.subset_connectedComponentIn hw_cb hcb
    have hcomp_eq : connectedComponentIn Fᶜ w = W := (connectedComponentIn_eq hw).symm
    rwa [← hcomp_eq]
  have hW_const : ∀ w ∈ W, u w = u z_min :=
    strong_min_principle_circleMVP hW_open hW_conn hu_cont.continuousOn hW_mvp
      (fun w _ => hmin_all w) (mem_connectedComponentIn hz_min_compl) rfl
  -- W is bounded (since u(z) ≥ m + 1 for ‖z‖ ≥ R₀)
  have hW_bdd : W ⊆ closedBall (0 : ℂ) R₀ := by
    intro w hw
    by_contra hnot_cb
    have hgt : R₀ < ‖w‖ := by simpa [Metric.mem_closedBall] using hnot_cb
    have h1 := hR₀ w hgt.le
    have h2 := hW_const w hw
    linarith
  -- Therefore frontier W is nonempty (since W is nonempty, open, and ≠ univ)
  have hfr_ne : (frontier W).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclopen : IsClopen W := ⟨by rw [← frontier_subset_iff_isClosed, hemp]; exact empty_subset _, hW_open⟩
    have hW_univ : W = Set.univ :=
      isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨z_min, mem_connectedComponentIn hz_min_compl⟩)
    have hbig : ((max R₀ 0 + 1 : ℝ) : ℂ) ∈ W := by rw [hW_univ]; trivial
    have hcb := hW_bdd hbig
    have hnorm : ‖((max R₀ 0 + 1 : ℝ) : ℂ)‖ = max R₀ 0 + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R₀ 0])]
    have : ‖((max R₀ 0 + 1 : ℝ) : ℂ)‖ ≤ R₀ := by simpa using hcb
    linarith [le_max_left R₀ 0]
  rcases hfr_ne with ⟨a, ha_cl, ha_not_int⟩
  have ha_not_W : a ∉ W := by rwa [hW_open.interior_eq] at ha_not_int
  have ha_F : a ∈ F := by
    by_contra ha_compl
    -- Since a ∈ closure W ∩ Fᶜ and W is a connected component of open Fᶜ, W is closed in Fᶜ!
    rcases Metric.isOpen_iff.mp hF.isClosed.isOpen_compl a ha_compl with ⟨r, hr, hball⟩
    rcases Metric.mem_closure_iff.mp ha_cl r hr with ⟨w, hwW, haw⟩
    have hball_conn : IsConnected (ball a r) := (convex_ball a r).isConnected ⟨a, mem_ball_self hr⟩
    have hball_sub : ball a r ⊆ connectedComponentIn Fᶜ w :=
      hball_conn.isPreconnected.subset_connectedComponentIn (by simpa [Metric.mem_ball, dist_comm] using haw) hball
    rw [← connectedComponentIn_eq hwW] at hball_sub
    exact ha_not_W (hball_sub (mem_ball_self hr))
  -- By continuity of u on closure W, u a = u z_min
  have hua : u a = u z_min := by
    have hmem : a ∈ closure {w : ℂ | u w = u z_min} := closure_mono hW_const ha_cl
    have hclosed : IsClosed {w : ℂ | u w = u z_min} := isClosed_eq hu_cont continuous_const
    rwa [hclosed.closure_eq] at hmem
  linarith [hF_ge a ha_F]

/-! ## Section 4: Evans–Vasilesco Continuity Principle and Global Frostman Lower Bound -/

/-- **Evans–Vasilesco Continuity Principle**: if a finite Borel measure `ν` supported on
compact `F ⊂ ℂ` has `logPotentialEReal ν z ≠ ⊥` for all `z ∈ F` and `ContinuousOn (logPotential ν) F`,
then `logPotential ν` is continuous on all of `ℂ` and equals `logPotentialEReal ν` everywhere. -/
theorem evans_vasilesco {F : Set ℂ} (hF : IsCompact F)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hsuppF : ν Fᶜ = 0)
    (hnb_F : ∀ z ∈ F, logPotentialEReal ν z ≠ ⊥)
    (hcont_F : ContinuousOn (logPotential ν) F) :
    Continuous (logPotential ν) ∧
      ∀ z : ℂ, logPotentialEReal ν z = (logPotential ν z : EReal) := by
  rcases hF.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hFR⟩
  have hsuppR : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hFR) hsuppF
  have hmemF : ∀ᵐ t ∂ν, t ∈ F := by rwa [ae_iff]
  -- First show logPotentialEReal ν z ≠ ⊥ for ALL z : ℂ
  have hnb_all : ∀ z : ℂ, logPotentialEReal ν z ≠ ⊥ := by
    intro z
    by_cases hz : z ∈ F
    · exact hnb_F z hz
    · -- Off compact F, dist(z, F) ≥ r > 0 so logInvPosENN z t is uniformly bounded on F
      rcases Metric.isOpen_iff.mp hF.isClosed.isOpen_compl z hz with ⟨r, hr, hball⟩
      rw [logPotentialEReal_ne_bot_iff ν hsuppR z]
      refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := max 0 (-Real.log r))) (measure_lt_top ν Set.univ)))
      rw [← lintegral_const (ENNReal.ofReal (max 0 (-Real.log r)))]
      refine lintegral_mono_ae ?_
      filter_upwards [hmemF] with t ht
      have hdist : r ≤ ‖z - t‖ := by
        by_contra hlt; push Not at hlt
        exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ht
      have hne : z ≠ t := by intro heq; rw [heq, sub_self, norm_zero] at hdist; linarith
      simp only [logInvPosENN, hne, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (max_le_max_left 0 (neg_le_neg (Real.log_le_log hr hdist)))
  have heq_all : ∀ z : ℂ, logPotentialEReal ν z = (logPotential ν z : EReal) := fun z =>
    (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z)).2.2
  refine ⟨?_, heq_all⟩
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ ∈ F
  · -- At z₀ ∈ F: upper semicontinuity gives limsup ≤, nearest-point trick gives liminf ≥
    rw [Metric.continuousAt_iff]
    intro ε hε
    -- Upper bound from upper semicontinuity
    have husc : ∀ᶠ z in 𝓝 z₀, logPotential ν z < logPotential ν z₀ + ε := by
      have hlt : logPotentialEReal ν z₀ < ((logPotential ν z₀ + ε : ℝ) : EReal) := by
        rw [heq_all z₀, EReal.coe_lt_coe_iff]; linarith
      filter_upwards [logPotentialEReal_upperSemicontinuous ν hsuppR z₀ hlt] with z hz
      rwa [heq_all z, EReal.coe_lt_coe_iff] at hz
    -- Lower bound via nearest point z' ∈ F and small ball B = closedBall z₀ r
    have hsing : ν {z₀} = 0 :=
      (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_F z₀ hz₀)).2.1
    -- Pick r > 0 so (log 2) * (ν (closedBall z₀ r)).toReal < ε / 3
    have hlim_ball : Tendsto (fun n : ℕ => ν (closedBall z₀ (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, closedBall z₀ (1 / ((n : ℝ) + 1))) = {z₀} := by
        ext t
        simp only [Set.mem_iInter, Metric.mem_closedBall, Set.mem_singleton_iff]
        constructor
        · intro h
          refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
          refine le_of_forall_pos_le_add fun δ hδ => ?_
          rw [zero_add]
          obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
          have h1 : 1 / ((N : ℝ) + 1) ≤ δ := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 < δ * (N : ℝ) := (inv_lt_iff_one_lt_mul₀' hδ).mp hN
            nlinarith
          exact (h N).trans h1
        · rintro rfl n; simp; positivity
      have hanti : Antitone (fun n : ℕ => closedBall z₀ (1 / ((n : ℝ) + 1))) := fun m n hmn =>
        closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))
      have h1 := tendsto_measure_iInter_atTop (fun n => (isClosed_closedBall.measurableSet).nullMeasurableSet)
        hanti ⟨0, measure_ne_top ν _⟩
      rwa [hinter, hsing] at h1
    have hlim_toReal : Tendsto (fun n : ℕ => (ν (closedBall z₀ (1 / ((n : ℝ) + 1)))).toReal) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim_ball
      simpa [Function.comp_def] using h
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp hlim_toReal).2 (ε / (3 * Real.log 2)) (by positivity)).exists
    set r := 1 / ((n₀ : ℝ) + 1)
    have hr : 0 < r := by positivity
    set B := closedBall z₀ r
    have hB_small : Real.log 2 * (ν B).toReal < ε / 3 := by
      have := (lt_div_iff₀' (by positivity : 0 < 3 * Real.log 2)).mp hn₀
      nlinarith
    -- Continuity of U_{ν|_{F \ B}} at z₀ (since F \ B ⊆ Bᶜ and z₀ ∈ ball z₀ r)
    let ν_out : Measure ℂ := ν.restrict Bᶜ
    have : IsFiniteMeasure ν_out := inferInstance
    have hF_out_comp : IsCompact (F \ ball z₀ r) := hF.diff isOpen_ball
    have hsupp_out : ν_out (F \ ball z₀ r)ᶜ = 0 := by
      dsimp [ν_out]
      rw [Measure.restrict_apply hF_out_comp.isClosed.isOpen_compl.measurableSet]
      have hsub : (F \ ball z₀ r)ᶜ ∩ Bᶜ ⊆ Fᶜ := by
        intro t ⟨h1, h2⟩ htF
        apply h1
        refine ⟨htF, fun htb => h2 (ball_subset_closedBall htb)⟩
      exact measure_mono_null hsub hsuppF
    have hcont_out : ContinuousAt (logPotential ν_out) z₀ := by
      have hcon := continuousOn_logPotential_compl hF_out_comp ν_out hsupp_out
      exact hcon.continuousAt (hF_out_comp.isClosed.isOpen_compl.mem_nhds (fun h => h.2 (mem_ball_self hr)))
    -- Pick δ > 0 so for ‖z - z₀‖ < δ:
    -- (1) |U_{ν_out}(z) - U_{ν_out}(z₀)| < ε / 6
    -- (2) for any z' ∈ F with ‖z' - z₀‖ < 2 δ: |U_{ν_out}(z') - U_{ν_out}(z₀)| < ε / 6 AND |U_ν(z') - U_ν(z₀)| < ε / 3
    rcases Metric.continuousAt_iff.mp hcont_out (ε / 6) (by positivity) with ⟨δ₁, hδ₁, hball₁⟩
    rcases Metric.continuousWithinAt_iff.mp (hcont_F z₀ hz₀) (ε / 3) (by positivity) with ⟨δ₂, hδ₂, hball₂⟩
    rcases Metric.mem_nhds_iff.mp husc with ⟨δ₃, hδ₃, hball₃⟩
    set δ := min (min (δ₁ / 2) (δ₂ / 2)) δ₃
    have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) hδ₃
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have hz_upper : logPotential ν z < logPotential ν z₀ + ε :=
      hball₃ (ball_subset_ball (min_le_right _ _) hz)
    -- Nearest point z' ∈ F to z
    obtain ⟨z', hz'F, hz'_min⟩ := hF.exists_isMinOn ⟨z₀, hz₀⟩
      ((continuous_id.dist (continuous_const : Continuous fun _ : ℂ => z)).continuousOn)
    have hz'_dist : dist z' z ≤ dist z₀ z := hz'_min hz₀
    have hz'_z₀ : dist z' z₀ < 2 * δ := by
      have h1 : dist z' z₀ ≤ dist z' z + dist z z₀ := dist_triangle z' z z₀
      rw [dist_comm z₀ z] at hz'_dist
      have hzδ : dist z z₀ < δ := by simpa [Metric.mem_ball] using hz
      linarith
    have hz'_δ₁ : dist z' z₀ < δ₁ := lt_of_lt_of_le hz'_z₀ (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2), min_le_left (min (δ₁ / 2) (δ₂ / 2)) δ₃])
    have hz'_δ₂ : dist z' z₀ < δ₂ := lt_of_lt_of_le hz'_z₀ (by linarith [min_le_right (δ₁ / 2) (δ₂ / 2), min_le_left (min (δ₁ / 2) (δ₂ / 2)) δ₃])
    have hz_δ₁ : dist z z₀ < δ₁ := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hz)
      (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2), min_le_left (min (δ₁ / 2) (δ₂ / 2)) δ₃])
    have hout_z : |logPotential ν_out z - logPotential ν_out z₀| < ε / 6 := by
      simpa [Real.dist_eq] using hball₁ hz_δ₁
    have hout_z' : |logPotential ν_out z' - logPotential ν_out z₀| < ε / 6 := by
      simpa [Real.dist_eq] using hball₁ hz'_δ₁
    have hF_z' : |logPotential ν z' - logPotential ν z₀| < ε / 3 := by
      simpa [Real.dist_eq] using hball₂ hz'F hz'_δ₂
    -- Split U_ν(z) and U_ν(z') into B and Bᶜ
    have hint_z : Integrable (fun t : ℂ => Real.log ‖z - t‖) ν :=
      (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z)).1
    have hint_z' : Integrable (fun t : ℂ => Real.log ‖z' - t‖) ν :=
      (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z')).1
    have hsplit : ∀ w : ℂ, Integrable (fun t : ℂ => Real.log ‖w - t‖) ν →
        logPotential ν w = (∫ t in B, Real.log ‖w - t‖ ∂ν) + logPotential ν_out w := fun w hw => by
      unfold logPotential ν_out
      rw [← integral_add_compl isClosed_closedBall.measurableSet hw]
    have hB_cmp : (∫ t in B, Real.log ‖z' - t‖ ∂ν) - Real.log 2 * (ν B).toReal ≤
        ∫ t in B, Real.log ‖z - t‖ ∂ν := by
      have hae_z_ne : ∀ᵐ t ∂(ν.restrict B), z ≠ t := by
        have hsing_z := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z)).2.1
        rw [ae_iff]
        have : {t : ℂ | ¬z ≠ t} = {z} := by ext t; simp [eq_comm]
        rw [this, Measure.restrict_apply (measurableSet_singleton z)]
        exact measure_mono_null Set.inter_subset_left hsing_z
      have hae_z'_ne : ∀ᵐ t ∂(ν.restrict B), z' ≠ t := by
        have hsing_z' := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsuppR (hnb_all z')).2.1
        rw [ae_iff]
        have : {t : ℂ | ¬z' ≠ t} = {z'} := by ext t; simp [eq_comm]
        rw [this, Measure.restrict_apply (measurableSet_singleton z')]
        exact measure_mono_null Set.inter_subset_left hsing_z'
      have hae_F_B : ∀ᵐ t ∂(ν.restrict B), t ∈ F := by
        rw [ae_iff]
        have : {a : ℂ | a ∉ F} = Fᶜ := rfl
        rw [this, Measure.restrict_apply hF.isClosed.isOpen_compl.measurableSet]
        exact measure_mono_null Set.inter_subset_left hsuppF
      have h1 : ∫ t in B, (Real.log ‖z' - t‖ - Real.log 2) ∂ν ≤ ∫ t in B, Real.log ‖z - t‖ ∂ν := by
        refine integral_mono_ae (hint_z'.integrableOn.sub (integrable_const (Real.log 2)))
          hint_z.integrableOn ?_
        filter_upwards [hae_z_ne, hae_z'_ne, hae_F_B] with t hzt hz't htF
        have hmin_t : dist z' z ≤ dist t z := hz'_min htF
        have htri : ‖z' - t‖ ≤ 2 * ‖z - t‖ := by
          have h1' : dist z' t ≤ dist z' z + dist z t := dist_triangle z' z t
          rw [dist_comm t z] at hmin_t
          simp only [dist_eq_norm] at h1' hmin_t
          linarith
        have hpos_z : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
        have hpos_z' : 0 < ‖z' - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz't)
        have hlog := Real.log_le_log hpos_z' htri
        rw [Real.log_mul (by norm_num) hpos_z.ne'] at hlog
        linarith
      rw [integral_sub hint_z'.integrableOn (integrable_const (Real.log 2)),
        setIntegral_const, Measure.real, smul_eq_mul, mul_comm (ν B).toReal] at h1
      exact h1
    have hsp_z := hsplit z hint_z
    have hsp_z' := hsplit z' hint_z'
    rw [Real.dist_eq, abs_lt]
    have h1 := (abs_lt.mp hout_z).1
    have h2 := (abs_lt.mp hout_z').2
    have h3 := (abs_lt.mp hF_z').1
    constructor <;> linarith
  · -- Off F: already continuousOn_logPotential_compl
    exact (continuousOn_logPotential_compl hF ν hsuppF).continuousAt
      (hF.isClosed.isOpen_compl.mem_nhds hz₀)

/-- **Global Frostman Lower Bound**: For any compact `K ⊂ ℂ` with `0 < logCap K` and equilibrium
measure `μ`, `log ‖z - ·‖` is `μ`-integrable and `Real.log (logCap K) ≤ logPotential μC z`
for EVERY `z : ℂ`. -/
theorem frostman_ge_everywhere {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) (z : ℂ) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    logPotentialEReal (toComplexMeasure μ) z ≠ ⊥ ∧
      Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure μ) ∧
      Real.log (logCap K) ≤ logPotential (toComplexMeasure μ) z := by
  intro hne μ
  let μC := toComplexMeasure μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  set D := 2 * max R 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hsuppK : μC Kᶜ = 0 := toComplexMeasure_compl_eq_zero hK.isClosed μ
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) hsuppK
  set c := Real.log (logCap K)
  -- S_eq = {x ∈ K | logPotentialEReal μC x = c} has full μC-measure
  let S_eq : Set ℂ := {x ∈ K | logPotentialEReal μC x = (c : EReal)}
  have hS_meas : MeasurableSet S_eq := by
    have hmeas_pos : Measurable (fun x : ℂ => ∫⁻ t : ℂ, logPosENN x t ∂μC) :=
      measurable_logPosENN.lintegral_prod_right'
    have hmeas_inv : Measurable (fun x : ℂ => ∫⁻ t : ℂ, logInvPosENN x t ∂μC) :=
      measurable_logInvPosENN.lintegral_prod_right'
    have hEq_set : S_eq = K ∩ ({x : ℂ | ∫⁻ t : ℂ, logInvPosENN x t ∂μC ≠ ⊤} ∩
        {x : ℂ | (∫⁻ t : ℂ, logPosENN x t ∂μC).toReal - (∫⁻ t : ℂ, logInvPosENN x t ∂μC).toReal = c}) := by
      ext x
      simp only [S_eq, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hxK, hU⟩
        have hnb : logPotentialEReal μC x ≠ ⊥ := hU ▸ EReal.coe_ne_bot c
        have hinv_nt : ∫⁻ t : ℂ, logInvPosENN x t ∂μC ≠ ⊤ :=
          (logPotentialEReal_ne_bot_iff μC hsuppR x).mp hnb
        have hpos_nt : ∫⁻ t : ℂ, logPosENN x t ∂μC ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μC hsuppR x).ne
        unfold logPotentialEReal at hU
        rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hinv_nt,
          ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hU
        exact ⟨hxK, hinv_nt, hU⟩
      · rintro ⟨hxK, hinv_nt, hdiff⟩
        refine ⟨hxK, ?_⟩
        have hpos_nt : ∫⁻ t : ℂ, logPosENN x t ∂μC ≠ ⊤ := (lintegral_logPosENN_pt_lt_top μC hsuppR x).ne
        unfold logPotentialEReal
        rw [ereal_coe_ennreal_eq_toReal hpos_nt, ereal_coe_ennreal_eq_toReal hinv_nt,
          ← EReal.coe_sub, hdiff]
    rw [hEq_set]
    exact hK.measurableSet.inter
      ((measurableSet_eq_fun hmeas_inv measurable_const).compl.inter
        (measurableSet_eq_fun ((ENNReal.measurable_toReal.comp hmeas_pos).sub
          (ENNReal.measurable_toReal.comp hmeas_inv)) measurable_const))
  have hS_full : μC S_eqᶜ = 0 := by
    have hae := frostman_ae_eq_self hK hcap
    have hmem : ∀ᵐ x ∂μC, x ∈ K := by rwa [ae_iff]
    change μC {x : ℂ | ¬x ∈ S_eq} = 0
    rw [← ae_iff]
    filter_upwards [hmem, hae] with x hxK hxeq
    exact ⟨hxK, hxeq⟩
  have hS_mass : μC S_eq = 1 := by
    have h1 := measure_add_measure_compl hS_meas (μ := μC)
    rw [hS_full, add_zero, measure_univ] at h1
    exact h1
  -- Build an increasing sequence of compact sets F_n ⊆ S_eq with μC (S_eq \ F_n) < 1 / (n + 2)
  have hex_comp : ∀ n : ℕ, ∃ F : Set ℂ, F ⊆ S_eq ∧ IsCompact F ∧
      μC (S_eq \ F) < ((n : ℝ≥0∞) + 2)⁻¹ := by
    intro n
    have hpos : ((n : ℝ≥0∞) + 2)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, by simp⟩)
    exact hS_meas.exists_isCompact_sdiff_lt (measure_ne_top μC S_eq) hpos
  choose G hG_sub hG_comp hG_diff using hex_comp
  let F : ℕ → Set ℂ := fun n => ⋃ k ≤ n, G k
  have hF_mono : Monotone F := fun m n hmn => Set.biUnion_subset_biUnion_left fun k hk => le_trans hk hmn
  have hF_sub : ∀ n : ℕ, F n ⊆ S_eq := fun n => Set.iUnion₂_subset fun k _ => hG_sub k
  have hF_comp : ∀ n : ℕ, IsCompact (F n) := fun n =>
    (Set.finite_le_nat n).isCompact_biUnion fun k _ => hG_comp k
  have hF_diff : ∀ n : ℕ, μC (F n)ᶜ < ((n : ℝ≥0∞) + 2)⁻¹ := fun n => by
    have hsub : (F n)ᶜ ⊆ (S_eq \ G n) ∪ S_eqᶜ := by
      intro x hx
      by_cases hS : x ∈ S_eq
      · left; exact ⟨hS, fun hGn => hx (Set.mem_iUnion₂.mpr ⟨n, le_rfl, hGn⟩)⟩
      · right; exact hS
    calc μC (F n)ᶜ ≤ μC ((S_eq \ G n) ∪ S_eqᶜ) := measure_mono hsub
      _ ≤ μC (S_eq \ G n) + μC S_eqᶜ := measure_union_le _ _
      _ = μC (S_eq \ G n) := by rw [hS_full, add_zero]
      _ < ((n : ℝ≥0∞) + 2)⁻¹ := hG_diff n
  -- Key bound for each n: q_{ν_n}(w) ≤ log D - c for ALL w : ℂ
  have hFn_bound : ∀ n : ℕ,
      let ν := μC.restrict (F n)
      (∀ w : ℂ, Integrable (fun t : ℂ => Real.log ‖w - t‖) ν ∧
        (ν Set.univ).toReal * Real.log D - logPotential ν w ≤ Real.log D - c) := by
    intro n ν
    have hFn_K : F n ⊆ K := fun x hx => (hF_sub n hx).1
    have hsupp_ν : ν (F n)ᶜ = 0 := by
      dsimp [ν]
      rw [Measure.restrict_apply (hF_comp n).isClosed.isOpen_compl.measurableSet,
        Set.compl_inter_self, measure_empty]
    have hsupp_νR : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (hFn_K.trans hKR)) hsupp_ν
    let ν' : Measure ℂ := μC.restrict (F n)ᶜ
    have hsupp_ν'R : ν' (closedBall (0 : ℂ) R)ᶜ = 0 := by
      dsimp [ν']
      rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
      exact measure_mono_null Set.inter_subset_left hsuppR
    have hμ_split : μC = ν + ν' :=
      (Measure.restrict_add_restrict_compl (hF_comp n).measurableSet).symm
    -- For every x ∈ F n, logPotentialEReal ν x + logPotentialEReal ν' x = c, hence both ≠ ⊥
    have hnb_pair : ∀ x ∈ F n,
        logPotentialEReal ν x ≠ ⊥ ∧ logPotentialEReal ν' x ≠ ⊥ ∧
          logPotential ν x + logPotential ν' x = c := by
      intro x hx
      have hsum : logPotentialEReal ν x + logPotentialEReal ν' x = (c : EReal) := by
        rw [← logPotentialEReal_add_measure ν ν' hsupp_νR hsupp_ν'R x, ← hμ_split]
        exact (hF_sub n hx).2
      have hnb1 : logPotentialEReal ν x ≠ ⊥ := by
        intro hbot
        rw [hbot, EReal.bot_add] at hsum
        exact EReal.coe_ne_bot c hsum.symm
      have hnb2 : logPotentialEReal ν' x ≠ ⊥ := by
        intro hbot
        rw [hbot, EReal.add_bot] at hsum
        exact EReal.coe_ne_bot c hsum.symm
      have heq1 := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR hnb1).2.2
      have heq2 := (integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R hnb2).2.2
      rw [heq1, heq2, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsum
      exact ⟨hnb1, hnb2, hsum⟩
    -- ContinuousOn (logPotential ν) (F n): both upper and lower semicontinuous on F n!
    have hcont_Fn : ContinuousOn (logPotential ν) (F n) := by
      intro x hx
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      -- Upper bound from usc of logPotentialEReal ν
      have h1 : ∀ᶠ w in 𝓝 x, logPotentialEReal ν w < ((logPotential ν x + ε : ℝ) : EReal) :=
        logPotentialEReal_upperSemicontinuous ν hsupp_νR x (by
          rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR (hnb_pair x hx).1).2.2,
            EReal.coe_lt_coe_iff]; linarith)
      -- Lower bound from usc of logPotentialEReal ν' and logPotential ν + logPotential ν' = c on F n
      have h2 : ∀ᶠ w in 𝓝 x, logPotentialEReal ν' w < ((logPotential ν' x + ε : ℝ) : EReal) :=
        logPotentialEReal_upperSemicontinuous ν' hsupp_ν'R x (by
          rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair x hx).2.1).2.2,
            EReal.coe_lt_coe_iff]; linarith)
      rcases Metric.mem_nhds_iff.mp (h1.and h2) with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun y hyF hyx => ?_⟩
      have ⟨hy1, hy2⟩ := hball hyx
      rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR (hnb_pair y hyF).1).2.2,
        EReal.coe_lt_coe_iff] at hy1
      rw [(integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair y hyF).2.1).2.2,
        EReal.coe_lt_coe_iff] at hy2
      have hsum_x := (hnb_pair x hx).2.2
      have hsum_y := (hnb_pair y hyF).2.2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    -- Apply Evans–Vasilesco to ν on F n!
    have ⟨hcont_ν, heq_ν⟩ := evans_vasilesco (hF_comp n) ν hsupp_ν (fun x hx => (hnb_pair x hx).1) hcont_Fn
    -- Define u(w) := logPotential ν w - (ν univ).toReal * log D (so u ≥ c - log D on F n!)
    let u : ℂ → ℝ := fun w => logPotential ν w - (ν Set.univ).toReal * Real.log D
    have hu_cont : Continuous u := hcont_ν.sub continuous_const
    have hu_Fn : ∀ x ∈ F n, c - Real.log D ≤ u x := by
      intro x hx
      -- logPotential ν' x ≤ (ν' univ).toReal * log D since x, t ∈ K ⇒ ‖x - t‖ ≤ D
      have hν'_le : logPotential ν' x ≤ (ν' Set.univ).toReal * Real.log D := by
        have hint' := (integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair x hx).2.1).1
        have hmem' : ∀ᵐ t ∂ν', t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
        have hsing' := (integrable_and_eq_of_logPotentialEReal_ne_bot ν' hsupp_ν'R (hnb_pair x hx).2.1).2.1
        have hne' : ∀ᵐ t ∂ν', x ≠ t := by
          rw [ae_iff]; have : {t : ℂ | ¬x ≠ t} = {x} := by ext t; simp [eq_comm]
          rwa [this]
        calc logPotential ν' x = ∫ t : ℂ, Real.log ‖x - t‖ ∂ν' := rfl
          _ ≤ ∫ _t : ℂ, Real.log D ∂ν' := by
              refine integral_mono_ae hint' (integrable_const _) ?_
              filter_upwards [hmem', hne'] with t ht hxt
              have hxR : ‖x‖ ≤ R := by simpa using hKR (hFn_K hx)
              have htR : ‖t‖ ≤ R := by simpa using ht
              have hle : ‖x - t‖ ≤ D := calc
                ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
                _ ≤ R + R := add_le_add hxR htR
                _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
              exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hxt)) hle
          _ = (ν' Set.univ).toReal * Real.log D := by simp [Measure.real]
      have hmass_sum : (ν Set.univ).toReal + (ν' Set.univ).toReal = 1 := by
        have h1 : ν Set.univ + ν' Set.univ = 1 := by
          have := congr_arg (fun m : Measure ℂ => m Set.univ) hμ_split
          simpa using this.symm
        have := congr_arg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν' _), ENNReal.toReal_one] at this
      have hsum_x := (hnb_pair x hx).2.2
      dsimp [u]
      nlinarith
    -- ν Set.univ > 0 since μC (F n)ᶜ < 1 / (n + 2) ≤ 1 / 2
    have hν_pos : 0 < (ν Set.univ).toReal := by
      have hlt1 : μC (F n)ᶜ < 1 := (hF_diff n).trans_le (by
        have : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 2 := by
          have : (1 : ℕ) ≤ n + 2 := by omega
          exact_mod_cast this
        exact ENNReal.inv_le_one.mpr this)
      have hsum1 : ν Set.univ + μC (F n)ᶜ = 1 := by
        dsimp [ν]; rw [Measure.restrict_apply_univ, measure_add_measure_compl (hF_comp n).measurableSet, measure_univ]
      have hν_ne0 : ν Set.univ ≠ 0 := by
        intro h0; rw [h0, zero_add] at hsum1; exact hlt1.ne hsum1
      exact ENNReal.toReal_pos hν_ne0 (measure_ne_top ν _)
    -- u(w) → +∞ as ‖w‖ → ∞
    have hu_inf : ∀ M : ℝ, ∃ R₁ : ℝ, ∀ w : ℂ, R₁ ≤ ‖w‖ → M ≤ u w := by
      intro M
      set K_r := max R 0 + Real.exp ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) + 1
      refine ⟨K_r, fun w hw => ?_⟩
      have hmem : ∀ᵐ t ∂ν, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
      have hint_w := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR
        (heq_ν w ▸ EReal.coe_ne_bot _)).1
      have hge_w : (ν Set.univ).toReal * ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) ≤
          logPotential ν w := by
        calc (ν Set.univ).toReal * ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal)
            = ∫ _t : ℂ, ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) ∂ν := by
                simp [Measure.real]
          _ ≤ ∫ t : ℂ, Real.log ‖w - t‖ ∂ν := by
              refine integral_mono_ae (integrable_const _) hint_w ?_
              filter_upwards [hmem] with t ht
              have htR : ‖t‖ ≤ R := by simpa using ht
              have hsub : Real.exp ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal) ≤ ‖w - t‖ := by
                have h1 := norm_sub_norm_le w t
                dsimp [K_r] at hw
                linarith [htR.trans (le_max_left R 0)]
              rw [← Real.log_exp ((M + (ν Set.univ).toReal * Real.log D) / (ν Set.univ).toReal)]
              exact Real.log_le_log (Real.exp_pos _) hsub
      rw [mul_div_cancel₀ _ hν_pos.ne'] at hge_w
      dsimp [u]; linarith
    -- u satisfies circle MVP on (F n)ᶜ
    have hu_mvp : ∀ w ∈ (F n)ᶜ, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
        closedBall w ρ ⊆ (F n)ᶜ ∧ circleAverage u w ρ = u w := by
      intro w hw
      rcases Metric.isOpen_iff.mp (hF_comp n).isClosed.isOpen_compl w hw with ⟨ρ₀, hρ₀, hball⟩
      refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
      have hcb : closedBall w ρ ⊆ (F n)ᶜ := (closedBall_subset_ball hρ.2).trans hball
      refine ⟨hcb, ?_⟩
      have hca := circleAverage_logPotential_off_support ν (hFn_K.trans hKR) hsupp_ν hρ.1 hcb
      dsimp [u]
      rw [circleAverage_fun_sub (hcont_ν.continuousOn.circleIntegrable hρ.1.le)
        (continuousOn_const.circleIntegrable hρ.1.le), hca, circleAverage_const]
    have hu_all := min_principle_compl_compact (hF_comp n) hu_cont hu_mvp hu_inf hu_Fn
    intro w
    have hint_w := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR
      (heq_ν w ▸ EReal.coe_ne_bot _)).1
    refine ⟨hint_w, ?_⟩
    have := hu_all w
    dsimp [u] at this
    linarith
  -- Pass to limit n → ∞ at our fixed z using monotone convergence on logKernelENN M_z!
  set M_z := 2 * max (max R ‖z‖) 1
  have hMz_ge_D : D ≤ M_z := by
    dsimp [D, M_z]
    gcongr
    exact le_max_left R ‖z‖
  have hlogMz_ge : Real.log D ≤ Real.log M_z := Real.log_le_log (by linarith) hMz_ge_D
  have hlogMz_nn : 0 ≤ Real.log M_z := le_trans hlogD_nn hlogMz_ge
  have hFn_K_bound : ∀ n : ℕ,
      ∫⁻ t in F n, logKernelENN M_z z t ∂μC ≤
        ENNReal.ofReal (Real.log D - c + (Real.log M_z - Real.log D) * (μC (F n)).toReal) := by
    intro n
    let ν := μC.restrict (F n)
    have hFn_K : F n ⊆ K := fun x hx => (hF_sub n hx).1
    have hsupp_νR : ν (closedBall (0 : ℂ) R)ᶜ = 0 := by
      dsimp [ν]
      rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
      exact measure_mono_null Set.inter_subset_left hsuppR
    have hrep := logPotentialEReal_eq_sub_lintegral_logKernelENN ν hsupp_νR (M := ‖z‖) le_rfl
    have ⟨hint_z, hbd_z⟩ := hFn_bound n z
    have hnb_z : logPotentialEReal ν z ≠ ⊥ := by
      rw [logPotentialEReal_ne_bot_iff ν hsupp_νR z]
      -- Wait: directly from hint_z and ν {z} = 0? We know logPotential ν z + ... Actually let's check:
      -- Wait: hFn_bound didn't return logPotentialEReal ν z ≠ ⊥, let's get it from hrep? No, we have:
      -- if z ∈ F n then hnb_F; if z ∉ F n then dist(z, F n) > 0!
      by_cases hz : z ∈ F n
      · intro htop
        have hsum : logPotentialEReal μC z = (c : EReal) := (hF_sub n hz).2
        have hμ_le : ∫⁻ t : ℂ, logInvPosENN z t ∂ν ≤ ∫⁻ t : ℂ, logInvPosENN z t ∂μC :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        rw [htop] at hμ_le
        have hμ_top : ∫⁻ t : ℂ, logInvPosENN z t ∂μC = ⊤ := top_unique hμ_le
        have hbot : logPotentialEReal μC z = ⊥ := by
          by_contra hne; exact ((logPotentialEReal_ne_bot_iff μC hsuppR z).mp hne) hμ_top
        rw [hbot] at hsum; exact EReal.coe_ne_bot c hsum.symm
      · rcases Metric.isOpen_iff.mp (hF_comp n).isClosed.isOpen_compl z hz with ⟨r, hr, hball⟩
        refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := max 0 (-Real.log r))) (measure_lt_top ν Set.univ)))
        rw [← lintegral_const (ENNReal.ofReal (max 0 (-Real.log r)))]
        refine lintegral_mono_ae ?_
        have hmem_Fn : ∀ᵐ t ∂ν, t ∈ F n := ae_restrict_mem (hF_comp n).measurableSet
        filter_upwards [hmem_Fn] with t ht
        have hdist : r ≤ ‖z - t‖ := by
          by_contra hlt; push Not at hlt
          exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) ht
        have hne : z ≠ t := by intro heq; rw [heq, sub_self, norm_zero] at hdist; linarith
        simp only [logInvPosENN, hne, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (max_le_max_left 0 (neg_le_neg (Real.log_le_log hr hdist)))
    have heq_z := (integrable_and_eq_of_logPotentialEReal_ne_bot ν hsupp_νR hnb_z).2.2
    rw [heq_z] at hrep
    set Kval := ∫⁻ t : ℂ, logKernelENN M_z z t ∂ν
    have hK_nt : Kval ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, ereal_coe_sub_top] at hrep
      exact EReal.coe_ne_bot _ hrep
    rw [ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep
    have hK_real : Kval.toReal ≤ Real.log D - c + (Real.log M_z - Real.log D) * (μC (F n)).toReal := by
      have hmass : (ν Set.univ).toReal = (μC (F n)).toReal := by simp [ν]
      rw [hmass] at hrep hbd_z
      linarith
    calc Kval = ENNReal.ofReal Kval.toReal := (ENNReal.ofReal_toReal hK_nt).symm
      _ ≤ ENNReal.ofReal (Real.log D - c + (Real.log M_z - Real.log D) * (μC (F n)).toReal) :=
            ENNReal.ofReal_le_ofReal hK_real
  -- Monotone convergence over F n
  have hunion_full : μC (⋃ n : ℕ, F n)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt (ε : ℝ)⁻¹
    have hN_le : ((N : ℝ≥0∞) + 2)⁻¹ ≤ (ε : ℝ≥0∞) := by
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have h1 : ((N : ℝ) + 2)⁻¹ ≤ (ε : ℝ) := by
        rw [inv_le_comm₀ (by positivity) hε_pos]; linarith
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg N) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat] at h2
      exact h2
    have hsub : (⋃ n : ℕ, F n)ᶜ ⊆ (F N)ᶜ := Set.compl_subset_compl.mpr (Set.subset_iUnion F N)
    exact (measure_mono hsub).trans ((hF_diff N).le.trans hN_le)
  have hK_total : ∫⁻ t : ℂ, logKernelENN M_z z t ∂μC ≤ ENNReal.ofReal (Real.log M_z - c) := by
    have hmeas_ind : ∀ n : ℕ, Measurable (fun t : ℂ => (F n).indicator (fun t => logKernelENN M_z z t) t) :=
      fun n => ((measurable_logKernelENN M_z).comp (measurable_const.prodMk measurable_id)).indicator
        (hF_comp n).measurableSet
    have hmono_ind : Monotone (fun (n : ℕ) (t : ℂ) => (F n).indicator (fun t => logKernelENN M_z z t) t) := by
      intro m n hmn t
      dsimp only
      by_cases hm : t ∈ F m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hF_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hsup_eq : ∀ᵐ t ∂μC, (⨆ n : ℕ, (F n).indicator (fun t => logKernelENN M_z z t) t) =
        logKernelENN M_z z t := by
      have hmem : ∀ᵐ t ∂μC, t ∈ ⋃ n : ℕ, F n := by rwa [ae_iff]
      filter_upwards [hmem] with t ht
      rcases Set.mem_iUnion.mp ht with ⟨n₀, hn₀⟩
      refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ t) ?_
      exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
    calc ∫⁻ t : ℂ, logKernelENN M_z z t ∂μC
        = ∫⁻ t : ℂ, (⨆ n : ℕ, (F n).indicator (fun t => logKernelENN M_z z t) t) ∂μC :=
            (lintegral_congr_ae hsup_eq).symm
      _ = ⨆ n : ℕ, ∫⁻ t : ℂ, (F n).indicator (fun t => logKernelENN M_z z t) t ∂μC :=
            lintegral_iSup hmeas_ind hmono_ind
      _ = ⨆ n : ℕ, ∫⁻ t in F n, logKernelENN M_z z t ∂μC := by
            congr 1; ext n; exact lintegral_indicator (hF_comp n).measurableSet _
      _ ≤ ENNReal.ofReal (Real.log M_z - c) := by
            refine iSup_le fun n => (hFn_K_bound n).trans (ENNReal.ofReal_le_ofReal ?_)
            have hle1 : (μC (F n)).toReal ≤ 1 := by
              have : μC (F n) ≤ 1 := by rw [← measure_univ (μ := μC)]; exact measure_mono (Set.subset_univ _)
              exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr this |>.trans_eq ENNReal.toReal_one
            nlinarith
  -- Deduce logPotentialEReal μC z ≠ ⊥, Integrable, and c ≤ logPotential μC z!
  have hrep_all := logPotentialEReal_eq_sub_lintegral_logKernelENN μC hsuppR (M := ‖z‖) le_rfl
  simp only [measure_univ, ENNReal.toReal_one, one_mul] at hrep_all
  have hK_nt : ∫⁻ t : ℂ, logKernelENN M_z z t ∂μC ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hK_total ENNReal.ofReal_lt_top)
  have hnb : logPotentialEReal μC z ≠ ⊥ := by
    rw [hrep_all, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have ⟨hint, _, heq⟩ := integrable_and_eq_of_logPotentialEReal_ne_bot μC hsuppR hnb
  refine ⟨hnb, hint, ?_⟩
  rw [heq, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep_all
  have htoReal : (∫⁻ t : ℂ, logKernelENN M_z z t ∂μC).toReal ≤ Real.log M_z - c := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_total
    by_cases hsign : 0 ≤ Real.log M_z - c
    · rwa [ENNReal.toReal_ofReal hsign] at h1
    · push Not at hsign
      -- Actually log M_z - c ≥ 0 always since cap(K) ≤ D ≤ M_z, so even simpler:
      have hcap_le_D : logCap K ≤ D := by
        rw [← compactTransfiniteDiam_eq_logCap hK hne]
        refine (compactTransfiniteDiam_le_nthDiam hne le_rfl).trans (csSup_le ?_ ?_)
        · rcases hne with ⟨x₀, hx₀⟩; exact ⟨_, fun _ => x₀, fun _ => hx₀, rfl⟩
        · rintro r ⟨w, hwK, rfl⟩
          have h01 : ‖w 0 - w 1‖ ≤ D := by
            have h1' : ‖w 0‖ ≤ R := by simpa using hKR (hwK 0)
            have h2' : ‖w 1‖ ≤ R := by simpa using hKR (hwK 1)
            calc ‖w 0 - w 1‖ ≤ ‖w 0‖ + ‖w 1‖ := norm_sub_le _ _
              _ ≤ R + R := add_le_add h1' h2'
              _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
          have hvp2 : vandermondeProd w = ‖w 0 - w 1‖ := by
            unfold vandermondeProd; rw [Fin.prod_univ_two]
            have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
            have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
            rw [hf0, hf1]; simp
          rw [hvp2, show (2 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 by norm_num, Real.rpow_one]
          exact h01
      have : c ≤ Real.log M_z := (Real.log_le_log hcap hcap_le_D).trans hlogMz_ge
      linarith
  linarith

/-- Strict Frostman inequality on the exterior domain `extDomain K`:
`Real.log (logCap K) < logPotential μC w` for every `w ∈ extDomain K`. -/
theorem frostman_gt_on_extDomain {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K)
    {w : ℂ} (hw : w ∈ extDomain K) :
    let hne := ((logCap_pos_iff hK).mp hcap).1
    let μ := equilibMeasure hK hne
    Real.log (logCap K) < logPotential (toComplexMeasure μ) w := by
  intro hne μ
  let μC := toComplexMeasure μ
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsuppK : μC Kᶜ = 0 := toComplexMeasure_compl_eq_zero hK.isClosed μ
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) hsuppK
  have hge_all : ∀ z : ℂ, Real.log (logCap K) ≤ logPotential μC z := fun z =>
    (frostman_ge_everywhere hK hcap z).2.2
  by_contra hle
  push Not at hle
  have heq : logPotential μC w = Real.log (logCap K) := le_antisymm hle (hge_all w)
  have hΩ_open : IsOpen (extDomain K) := isOpen_extDomain hK
  have hΩ_conn : IsConnected (extDomain K) := isConnected_extDomain hK.isBounded
  have hΩ_sub : extDomain K ⊆ Kᶜ := fun _ hz => hz.1
  have hcont : ContinuousOn (logPotential μC) (extDomain K) :=
    (continuousOn_logPotential_compl hK μC hsuppK).mono hΩ_sub
  have hmvp : ∀ z ∈ extDomain K, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall z ρ ⊆ extDomain K ∧ circleAverage (logPotential μC) z ρ = logPotential μC z := by
    intro z hz
    rcases Metric.isOpen_iff.mp hΩ_open z hz with ⟨ρ₀, hρ₀, hball⟩
    refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
    have hcb : closedBall z ρ ⊆ extDomain K := (closedBall_subset_ball hρ.2).trans hball
    exact ⟨hcb, circleAverage_logPotential_off_support μC hKR hsuppK hρ.1 (hcb.trans hΩ_sub)⟩
  have hconst := strong_min_principle_circleMVP hΩ_open hΩ_conn hcont hmvp
    (fun z _ => hge_all z) hw heq
  -- Contradiction: logPotential μC z → +∞ for large z ∈ extDomain K!
  set M := max R 0 + Real.exp (Real.log (logCap K) + 1) + 1
  set z_big : ℂ := (M : ℂ)
  have hz_big_norm : ‖z_big‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [M]; positivity)]
  have hz_big_Ω : z_big ∈ extDomain K := by
    have hgtR : R < ‖z_big‖ := by rw [hz_big_norm]; dsimp [M]; linarith [le_max_left R 0, Real.exp_pos (Real.log (logCap K) + 1)]
    have hsub_compl : {z : ℂ | R < ‖z‖} ⊆ Kᶜ := fun z hz hK_mem => by
      have hz' : R < ‖z‖ := hz
      have : ‖z‖ ≤ R := by simpa using hKR hK_mem
      linarith
    refine ⟨hsub_compl hgtR, fun hbdd => ?_⟩
    have hsub_cc : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn Kᶜ z_big :=
      (isConnected_compl_closedBall R).isPreconnected.subset_connectedComponentIn hgtR hsub_compl
    rcases hbdd.subset_closedBall (0 : ℂ) with ⟨B, hB⟩
    set w' : ℂ := ((max R (max B 0) + 1 : ℝ) : ℂ)
    have hw'_pos : 0 < max R (max B 0) + 1 := by
      have h1 : (0 : ℝ) ≤ max B 0 := le_max_right B 0
      have h2 : max B 0 ≤ max R (max B 0) := le_max_right R _
      linarith
    have hw'_norm : ‖w'‖ = max R (max B 0) + 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw'_pos]
    have hw'_mem : w' ∈ {z : ℂ | R < ‖z‖} := by
      change R < ‖w'‖; rw [hw'_norm]; linarith [le_max_left R (max B 0)]
    have hw'_le : ‖w'‖ ≤ B := by simpa using hB (hsub_cc hw'_mem)
    rw [hw'_norm] at hw'_le
    linarith [le_max_left B (0 : ℝ), le_max_right R (max B 0)]
  have hint_big := (frostman_ge_everywhere hK hcap z_big).2.1
  have hmem : ∀ᵐ t ∂μC, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hge_big : Real.log (logCap K) + 1 ≤ logPotential μC z_big := by
    calc Real.log (logCap K) + 1
        = ∫ _t : ℂ, (Real.log (logCap K) + 1) ∂μC := by simp
      _ ≤ ∫ t : ℂ, Real.log ‖z_big - t‖ ∂μC := by
          refine integral_mono_ae (integrable_const _) hint_big ?_
          filter_upwards [hmem] with t ht
          have htR : ‖t‖ ≤ R := by simpa using ht
          have hsub : Real.exp (Real.log (logCap K) + 1) ≤ ‖z_big - t‖ := by
            have := norm_sub_norm_le z_big t
            rw [hz_big_norm] at this
            dsimp [M] at this
            linarith [htR.trans (le_max_left R 0)]
          rw [← Real.log_exp (Real.log (logCap K) + 1)]
          exact Real.log_le_log (Real.exp_pos _) hsub
  have := hconst z_big hz_big_Ω
  linarith

/-! ## Section 5: Support of equilibrium measure of `polyHull K` lies on `frontier H ⊆ K` -/

/-- The equilibrium measure of `H = polyHull K` puts zero mass on `interior H`, hence is
supported on `frontier H ⊆ K`. -/
theorem equilibMeasure_polyHull_interior_eq_zero {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let H := polyHull K
    let hH := isCompact_polyHull hK
    let hHne : H.Nonempty := ((logCap_pos_iff hK).mp hcap).1.mono (subset_polyHull K)
    toComplexMeasure (equilibMeasure hH hHne) (interior H) = 0 := by
  intro H hH hHne
  have hcapH : 0 < logCap H := by
    have hKne := ((logCap_pos_iff hK).mp hcap).1
    have hmono : logCap K ≤ logCap H := by
      rw [← compactTransfiniteDiam_eq_logCap hK hKne, ← compactTransfiniteDiam_eq_logCap hH hHne]
      exact compactTransfiniteDiam_mono (subset_polyHull K) hKne hH.isBounded
    exact lt_of_lt_of_le hcap hmono
  let μ := equilibMeasure hH hHne
  let μC := toComplexMeasure μ
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsuppH : μC Hᶜ = 0 := toComplexMeasure_compl_eq_zero hH.isClosed μ
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) hsuppH
  set c := Real.log (logCap H)
  have hge_all : ∀ z : ℂ, c ≤ logPotential μC z := fun z => (frostman_ge_everywhere hH hcapH z).2.2
  have hae_le : ∀ᵐ z ∂(volume.restrict H), logPotential μC z ≤ c := frostman_ae_le_volume hH hcapH
  -- For any open ball closedBall z₀ ρ₂ ⊆ interior H, show μC (ball z₀ (ρ₂ / 4)) = 0
  have hball_zero : ∀ z₀ ∈ interior H, ∀ ρ₂ > 0, closedBall z₀ ρ₂ ⊆ interior H →
      μC (ball z₀ (ρ₂ / 4)) = 0 := by
    intro z₀ _ ρ₂ hρ₂ hcb
    have hcb_H : closedBall z₀ ρ₂ ⊆ H := hcb.trans interior_subset
    -- Step 1: On ball z₀ ρ₂, logPotential μC z = c for volume-a.e. z
    have hae_eq : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ₂)), logPotential μC z = c := by
      have hae_le_b : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ₂)), logPotential μC z ≤ c :=
        ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hcb_H) hae_le
      filter_upwards [hae_le_b] with z hz
      exact le_antisymm hz (hge_all z)
    -- Step 2: Translate by z₀ and use polar coordinates on ball 0 ρ₂
    let g : ℂ → ℝ := fun w => logPotential μC (z₀ + w) - c
    have hg_ae0 : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) ρ₂)), g w = 0 := by
      have hmap : Measure.map (fun w : ℂ => z₀ + w) (volume.restrict (ball (0 : ℂ) ρ₂)) =
          volume.restrict (ball z₀ ρ₂) := by
        have h1 : Measure.map (fun w : ℂ => z₀ + w) volume = volume := map_add_left_eq_self volume z₀
        have hadd_m : Measurable (fun w : ℂ => z₀ + w) := measurable_const.add measurable_id
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply hadd_m hs, Measure.restrict_apply (hadd_m hs), Measure.restrict_apply hs]
        have hpre : (fun w : ℂ => z₀ + w) ⁻¹' s ∩ ball (0 : ℂ) ρ₂ =
            (fun w : ℂ => z₀ + w) ⁻¹' (s ∩ ball z₀ ρ₂) := by
          ext w; simp [Metric.mem_ball, dist_eq_norm]
        rw [hpre, ← Measure.map_apply hadd_m (hs.inter isOpen_ball.measurableSet), h1]
      have h2 : ∀ᵐ z ∂(Measure.map (fun w : ℂ => z₀ + w) (volume.restrict (ball (0 : ℂ) ρ₂))),
          logPotential μC z - c = 0 := by
        rw [hmap]; filter_upwards [hae_eq] with z hz; linarith
      exact ae_of_ae_map (continuous_const.add continuous_id).aemeasurable h2
    -- Switch to ℝ × ℝ via Complex.measurableEquivRealProd and PolarCoord
    have hmeas_U : Measurable (logPotential μC) :=
      ((by fun_prop : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖).stronglyMeasurable.integral_prod_right').measurable
    have hpolar_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)),
        g (Complex.equivRealProdCLM.symm (polarCoord.symm p)) = 0 := by
      have hmeas_g : Measurable g := (hmeas_U.comp (measurable_const.add measurable_id)).sub measurable_const
      have hmeas_ne : MeasurableSet {a : ℂ | ¬g a = 0} := (measurableSet_eq_fun hmeas_g measurable_const).compl
      have hzero_set : volume {w ∈ ball (0 : ℂ) ρ₂ | g w ≠ 0} = 0 := by
        have h1 := ae_iff.mp hg_ae0
        rw [Measure.restrict_apply hmeas_ne] at h1
        have hEq : {w ∈ ball (0 : ℂ) ρ₂ | g w ≠ 0} = {a : ℂ | ¬g a = 0} ∩ ball (0 : ℂ) ρ₂ := by
          ext w; simp [and_comm]
        rwa [hEq]
      let E_set : Set ℂ := {w ∈ ball (0 : ℂ) ρ₂ | g w ≠ 0}
      have hmeas_E : MeasurableSet E_set := isOpen_ball.measurableSet.inter hmeas_ne
      have hE_ind : ∫⁻ p : ℝ × ℝ in Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * (E_set.indicator (fun _ => (1 : ℝ≥0∞))
            (Complex.equivRealProdCLM.symm (polarCoord.symm p))) ∂volume = 0 := by
        have hsub : Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
          intro p hp; exact ⟨hp.1.1, hp.2⟩
        have hle : ∫⁻ p : ℝ × ℝ in Set.Ioo 0 ρ₂ ×ˢ Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal p.1 * (E_set.indicator (fun _ => (1 : ℝ≥0∞))
              (Complex.equivRealProdCLM.symm (polarCoord.symm p))) ∂volume ≤
            ∫⁻ p : ℝ × ℝ in polarCoord.target,
              ENNReal.ofReal p.1 * (E_set.indicator (fun _ => (1 : ℝ≥0∞))
                (Complex.equivRealProdCLM.symm (polarCoord.symm p))) ∂volume :=
          lintegral_mono_set hsub
        refine le_antisymm (hle.trans ?_) bot_le
        have hpol := lintegral_comp_polarCoord_symm
          (fun q : ℝ × ℝ => E_set.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.equivRealProdCLM.symm q))
        simp_rw [← smul_eq_mul]
        rw [hpol]
        have hmp := Complex.volume_preserving_equiv_real_prod.symm
        change ∫⁻ p : ℝ × ℝ, E_set.indicator (fun _ => (1 : ℝ≥0∞))
          (Complex.measurableEquivRealProd.symm p) ∂volume ≤ 0
        rw [hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
        rw [lintegral_indicator hmeas_E, lintegral_const, Measure.restrict_apply_univ, one_mul, hzero_set]
      have hae_0 := (lintegral_eq_zero_iff (by
        exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
          ((measurable_const.indicator hmeas_E).comp
            (Complex.equivRealProdCLM.symm.continuous.measurable.comp continuous_polarCoord_symm.measurable)))).mp hE_ind
      filter_upwards [hae_0, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hpmem
      have hr_pos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hpmem.1.1).ne'
      have hind0 : E_set.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.equivRealProdCLM.symm (polarCoord.symm p)) = 0 :=
        (mul_eq_zero.mp hp).resolve_left hr_pos
      have hnotE : Complex.equivRealProdCLM.symm (polarCoord.symm p) ∉ E_set := by
        intro hmem; simp at hind0; exact hind0 hmem
      have hin_ball : Complex.equivRealProdCLM.symm (polarCoord.symm p) ∈ ball (0 : ℂ) ρ₂ := by
        rw [mem_ball_zero_iff]
        have hnorm : ‖Complex.equivRealProdCLM.symm (polarCoord.symm p)‖ = p.1 := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]
          simp only [polarCoord_symm_apply, Complex.equivRealProdCLM_symm_apply,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add]
          have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            have := Real.cos_sq_add_sin_sq p.2; nlinarith
          rw [hsq, Real.sqrt_sq hpmem.1.1.le]
        rw [hnorm]; exact hpmem.1.2
      by_contra hne
      exact hnotE ⟨hin_ball, hne⟩
    -- By Fubini on Ioo 0 ρ₂ × Ioo (-π) π, for a.e. r ∈ Ioo 0 ρ₂, circleAverage (logPotential μC) z₀ r = c!
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict] at hpolar_ae
    have hae_r := Measure.ae_ae_of_ae_prod hpolar_ae
    have hcirc_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioo 0 ρ₂)),
        circleAverage (logPotential μC) z₀ r = c := by
      filter_upwards [hae_r, ae_restrict_mem measurableSet_Ioo] with r hr hrmem
      have hmap_eq : ∀ θ : ℝ, z₀ + Complex.equivRealProdCLM.symm (polarCoord.symm (r, θ)) =
          circleMap z₀ r θ := fun θ => by
        apply Complex.ext <;>
          simp [circleMap, polarCoord_symm_apply, Complex.exp_ofReal_mul_I,
            Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have hr_eq : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi)),
          logPotential μC (circleMap z₀ r θ) = c := by
        filter_upwards [hr] with θ hθ
        have : logPotential μC (z₀ + Complex.equivRealProdCLM.symm (polarCoord.symm (r, θ))) - c = 0 := hθ
        rw [hmap_eq θ] at this; linarith
      have hr_ioc : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
          logPotential μC (circleMap z₀ r θ) = c := by
        have hIoo_ae : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume] Set.Ioc (-Real.pi) Real.pi := Ioo_ae_eq_Ioc
        rwa [← Measure.restrict_congr_set hIoo_ae]
      have hper : Function.Periodic (fun θ : ℝ => logPotential μC (circleMap z₀ r θ)) (2 * Real.pi) :=
        fun θ => by
          dsimp only
          have : circleMap z₀ r (θ + 2 * Real.pi) = circleMap z₀ r θ := by
            simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
          rw [this]
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h2, zero_add] at h1
      rw [circleAverage_def, smul_eq_mul, ← h1,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        integral_congr_ae hr_ioc, setIntegral_const, Measure.real, Real.volume_Ioc,
        show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      field_simp [Real.pi_pos.ne']
    -- Pick r₁ ∈ (ρ₂ / 4, ρ₂ / 2) and r₂ ∈ (ρ₂ / 2, ρ₂) with circleAverage = c
    have hex_r1 : ∃ r₁ ∈ Set.Ioo (ρ₂ / 4) (ρ₂ / 2), circleAverage (logPotential μC) z₀ r₁ = c := by
      have hsub : Set.Ioo (ρ₂ / 4) (ρ₂ / 2) ⊆ Set.Ioo 0 ρ₂ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hae1 : ∀ᵐ r ∂(volume.restrict (Set.Ioo (ρ₂ / 4) (ρ₂ / 2))),
          circleAverage (logPotential μC) z₀ r = c :=
        ae_restrict_of_ae_restrict_of_subset hsub hcirc_ae
      have hne1 : (volume.restrict (Set.Ioo (ρ₂ / 4) (ρ₂ / 2))) ≠ 0 := by
        intro h0
        have hvol : volume (Set.Ioo (ρ₂ / 4) (ρ₂ / 2)) = 0 := by
          have := congr_arg (fun m : Measure ℝ => m Set.univ) h0
          simpa using this
        rw [Real.volume_Ioo] at hvol
        have : 0 < ENNReal.ofReal (ρ₂ / 2 - ρ₂ / 4) := ENNReal.ofReal_pos.mpr (by linarith)
        exact this.ne' hvol
      have : NeBot (ae (volume.restrict (Set.Ioo (ρ₂ / 4) (ρ₂ / 2)))) := ae_neBot.mpr hne1
      exact (hae1.and (ae_restrict_mem measurableSet_Ioo)).exists |> fun ⟨r₁, h1, h2⟩ => ⟨r₁, h2, h1⟩
    have hex_r2 : ∃ r₂ ∈ Set.Ioo (ρ₂ / 2) ρ₂, circleAverage (logPotential μC) z₀ r₂ = c := by
      have hsub : Set.Ioo (ρ₂ / 2) ρ₂ ⊆ Set.Ioo 0 ρ₂ := fun r hr => ⟨by linarith [hr.1], hr.2⟩
      have hae2 : ∀ᵐ r ∂(volume.restrict (Set.Ioo (ρ₂ / 2) ρ₂)),
          circleAverage (logPotential μC) z₀ r = c :=
        ae_restrict_of_ae_restrict_of_subset hsub hcirc_ae
      have hne2 : (volume.restrict (Set.Ioo (ρ₂ / 2) ρ₂)) ≠ 0 := by
        intro h0
        have hvol : volume (Set.Ioo (ρ₂ / 2) ρ₂) = 0 := by
          have := congr_arg (fun m : Measure ℝ => m Set.univ) h0
          simpa using this
        rw [Real.volume_Ioo] at hvol
        have : 0 < ENNReal.ofReal (ρ₂ - ρ₂ / 2) := ENNReal.ofReal_pos.mpr (by linarith)
        exact this.ne' hvol
      have : NeBot (ae (volume.restrict (Set.Ioo (ρ₂ / 2) ρ₂))) := ae_neBot.mpr hne2
      exact (hae2.and (ae_restrict_mem measurableSet_Ioo)).exists |> fun ⟨r₂, h1, h2⟩ => ⟨r₂, h2, h1⟩
    rcases hex_r1 with ⟨r₁, ⟨hr1_lo, hr1_hi⟩, hca1⟩
    rcases hex_r2 with ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hca2⟩
    have hr1_pos : 0 < r₁ := by linarith
    have hr2_pos : 0 < r₂ := by linarith
    have hr12 : r₁ < r₂ := by linarith
    rw [circleAverage_logPotential_eq μC hsuppR z₀ hr1_pos] at hca1
    rw [circleAverage_logPotential_eq μC hsuppR z₀ hr2_pos] at hca2
    let f : ℝ → ℂ → ℝ := fun r t => if z₀ = t then Real.log r else max (Real.log r) (Real.log ‖z₀ - t‖)
    have hint_f : ∀ r > 0, Integrable (f r) μC := fun r hr => by
      have hmem : ∀ᵐ t ∂μC, t ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
      set B_r := max |Real.log r| |Real.log (‖z₀‖ + max R 0 + 1)|
      refine Integrable.mono' (integrable_const B_r) ?_ ?_
      · exact (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
          (measurable_const.max (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable))).aestronglyMeasurable
      · filter_upwards [hmem] with t ht
        dsimp [f]
        split_ifs with heq
        · exact le_max_left _ _
        · have hlo : Real.log r ≤ max (Real.log r) (Real.log ‖z₀ - t‖) := le_max_left _ _
          have hhi : Real.log ‖z₀ - t‖ ≤ Real.log (‖z₀‖ + max R 0 + 1) := by
            have htR : ‖t‖ ≤ R := by simpa using ht
            have hle : ‖z₀ - t‖ ≤ ‖z₀‖ + max R 0 + 1 := calc
              ‖z₀ - t‖ ≤ ‖z₀‖ + ‖t‖ := norm_sub_le z₀ t
              _ ≤ ‖z₀‖ + max R 0 := by gcongr; exact htR.trans (le_max_left R 0)
              _ ≤ ‖z₀‖ + max R 0 + 1 := by linarith
            exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) hle
          rw [abs_le]
          constructor
          · exact le_trans (neg_le_neg (le_trans (neg_le_abs _) (le_max_left _ _))) (by linarith)
          · exact max_le ((le_abs_self _).trans (le_max_left _ _))
              (hhi.trans ((le_abs_self _).trans (le_max_right _ _)))
    have hdiff_zero : ∫ t : ℂ, (f r₂ t - f r₁ t) ∂μC = 0 := by
      rw [integral_sub (hint_f r₂ hr2_pos) (hint_f r₁ hr1_pos), hca2, hca1, sub_self]
    have hdiff_nn : ∀ t : ℂ, 0 ≤ f r₂ t - f r₁ t := fun t => by
      dsimp [f]
      have hlog12 : Real.log r₁ ≤ Real.log r₂ := Real.log_le_log hr1_pos hr12.le
      split_ifs
      · linarith
      · linarith [max_le_max_right (Real.log ‖z₀ - t‖) hlog12]
    have hdiff_ball : ∀ t ∈ ball z₀ (ρ₂ / 4), Real.log r₂ - Real.log r₁ ≤ f r₂ t - f r₁ t := by
      intro t ht
      have hdist : ‖z₀ - t‖ < ρ₂ / 4 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
      dsimp [f]
      split_ifs with heq
      · exact le_rfl
      · have hpos : 0 < ‖z₀ - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        rw [max_eq_left (Real.log_le_log hpos (by linarith)),
          max_eq_left (Real.log_le_log hpos (by linarith))]
    have hle_zero : (Real.log r₂ - Real.log r₁) * (μC (ball z₀ (ρ₂ / 4))).toReal ≤ 0 := by
      calc (Real.log r₂ - Real.log r₁) * (μC (ball z₀ (ρ₂ / 4))).toReal
          = ∫ _t in ball z₀ (ρ₂ / 4), (Real.log r₂ - Real.log r₁) ∂μC := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in ball z₀ (ρ₂ / 4), (f r₂ t - f r₁ t) ∂μC :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μC _))
                ((hint_f r₂ hr2_pos).sub (hint_f r₁ hr1_pos)).integrableOn isOpen_ball.measurableSet hdiff_ball
        _ ≤ ∫ t : ℂ, (f r₂ t - f r₁ t) ∂μC :=
              setIntegral_le_integral ((hint_f r₂ hr2_pos).sub (hint_f r₁ hr1_pos))
                (Filter.Eventually.of_forall hdiff_nn)
        _ = 0 := hdiff_zero
    have hlog_pos : 0 < Real.log r₂ - Real.log r₁ := sub_pos.mpr (Real.log_lt_log hr1_pos hr12)
    have htoReal0 : (μC (ball z₀ (ρ₂ / 4))).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle_zero hlog_pos) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top μC _)
  -- Cover interior H by countably many balls ball z₀ (ρ₂ / 4) with closedBall z₀ ρ₂ ⊆ interior H
  let ℬ : Set (Set ℂ) := {U | ∃ z₀ ∈ interior H, ∃ ρ₂ > 0, closedBall z₀ ρ₂ ⊆ interior H ∧ U = ball z₀ (ρ₂ / 4)}
  have hℬ_open : ∀ U ∈ ℬ, IsOpen U := by rintro U ⟨z₀, _, ρ₂, _, _, rfl⟩; exact isOpen_ball
  have hℬ_null : ∀ U ∈ ℬ, μC U = 0 := by
    rintro U ⟨z₀, hz₀, ρ₂, hρ₂, hcb, rfl⟩
    exact hball_zero z₀ hz₀ ρ₂ hρ₂ hcb
  have hcov : interior H ⊆ ⋃₀ ℬ := by
    intro z hz
    rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨r, hr, hball⟩
    refine Set.mem_sUnion.mpr ⟨ball z ((r / 2) / 4), ⟨z, hz, r / 2, by positivity,
      (closedBall_subset_ball (by linarith)).trans hball, rfl⟩, mem_ball_self (by positivity)⟩
  obtain ⟨𝒯, h𝒯_cnt, h𝒯_sub, h𝒯_eq⟩ := TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open
  rw [← h𝒯_eq] at hcov
  exact measure_mono_null hcov (measure_sUnion_null_iff h𝒯_cnt |>.mpr fun U hU => hℬ_null U (h𝒯_sub hU))

/-- The equilibrium measure of `polyHull K` is supported on `frontier (polyHull K) ⊆ K`,
so `robinConst (polyHull K) = robinConst K`, `logCap (polyHull K) = logCap K`, and
`toComplexMeasure (equilibMeasure (polyHull K)) = toComplexMeasure (equilibMeasure K)`. -/
theorem equilibMeasure_polyHull_eq {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    let H := polyHull K
    let hH := isCompact_polyHull hK
    let hKne := ((logCap_pos_iff hK).mp hcap).1
    let hHne : H.Nonempty := hKne.mono (subset_polyHull K)
    toComplexMeasure (equilibMeasure hH hHne) (frontier H)ᶜ = 0 ∧
      toComplexMeasure (equilibMeasure hH hHne) Kᶜ = 0 ∧
      robinConst H = robinConst K ∧
      logCap H = logCap K ∧
      toComplexMeasure (equilibMeasure hH hHne) = toComplexMeasure (equilibMeasure hK hKne) := by
  intro H hH hKne hHne
  let μH := equilibMeasure hH hHne
  let μHC := toComplexMeasure μH
  have hint0 : μHC (interior H) = 0 := equilibMeasure_polyHull_interior_eq_zero hK hcap
  have hsuppH : μHC Hᶜ = 0 := toComplexMeasure_compl_eq_zero hH.isClosed μH
  have hfr_compl : μHC (frontier H)ᶜ = 0 := by
    have hsub : (frontier H)ᶜ ⊆ Hᶜ ∪ interior H := by
      intro z hz
      by_cases hmem : z ∈ H
      · right
        by_contra hnot_int
        exact hz ⟨hH.isClosed.closure_eq ▸ hmem, hnot_int⟩
      · left; exact hmem
    exact measure_mono_null hsub (measure_union_null hsuppH hint0)
  have hK_compl : μHC Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (frontier_polyHull_subset hK)) hfr_compl
  -- Pull back μHC to a ProbabilityMeasure K!
  let μK' : ProbabilityMeasure K :=
    ⟨μHC.comap ((↑) : K → ℂ), by
      constructor
      have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
        hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinj.measurableSet_image.mpr hs)
        _ MeasurableSet.univ]
      simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
      have h1 := measure_add_measure_compl hK.measurableSet (μ := μHC)
      rw [hK_compl, add_zero, measure_univ] at h1
      exact h1⟩
  have hμK'_C : toComplexMeasure μK' = μHC := by
    have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
      hK.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
    refine Measure.ext fun s hs => ?_
    change Measure.map ((↑) : K → ℂ) (μHC.comap ((↑) : K → ℂ)) s = μHC s
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.comap_apply _ Subtype.val_injective (fun t ht => hinj.measurableSet_image.mpr ht)
        _ (continuous_subtype_val.measurable hs)]
    have himg : ((↑) : K → ℂ) '' (((↑) : K → ℂ) ⁻¹' s) = s ∩ K := by ext z; simp [and_comm]
    rw [himg]
    have hdiff : μHC (s \ K) = 0 := measure_mono_null (fun z hz => hz.2) hK_compl
    have hunion : s = (s ∩ K) ∪ (s \ K) := (Set.inter_union_sdiff s K).symm
    have hdisj : Disjoint (s ∩ K) (s \ K) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_rhs => rw [hunion, measure_union hdisj (hs.diff hK.measurableSet), hdiff, add_zero]
  have hV_le : robinConst K ≤ robinConst H := by
    calc robinConst K ≤ logEnergy (toComplexMeasure μK') := iInf_le _ μK'
      _ = logEnergy μHC := by rw [hμK'_C]
      _ = robinConst H := logEnergy_equilibMeasure hH hHne
  have hV_ge : robinConst H ≤ robinConst K := by
    refine le_iInf fun ν => ?_
    -- Push ν : ProbabilityMeasure K forward to ProbabilityMeasure H
    let ι : K → H := fun x => ⟨x.1, subset_polyHull K x.2⟩
    have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
    let νH : ProbabilityMeasure H :=
      ⟨ν.toMeasure.map ι, Measure.isProbabilityMeasure_map hι_cont.aemeasurable⟩
    have hνH_C : toComplexMeasure νH = toComplexMeasure ν := by
      change Measure.map ((↑) : H → ℂ) (ν.toMeasure.map ι) = Measure.map ((↑) : K → ℂ) ν.toMeasure
      rw [Measure.map_map continuous_subtype_val.measurable hι_cont.measurable]
      rfl
    rw [← hνH_C]
    exact iInf_le _ νH
  have hV_eq : robinConst H = robinConst K := le_antisymm hV_ge hV_le
  have hcap_eq : logCap H = logCap K := by
    have hV_nt : robinConst K ≠ ⊤ := ((logCap_pos_iff hK).mp hcap).2
    have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
    unfold logCap
    rw [hV_eq, if_pos ⟨hHne, hV_nt, hV_nb⟩, if_pos ⟨hKne, hV_nt, hV_nb⟩]
  have hμK_eq : μK' = equilibMeasure hK hKne := by
    refine eq_of_isMin_logEnergy hK ((logCap_pos_iff hK).mp hcap).2 ?_ (logEnergy_equilibMeasure hK hKne)
    rw [hμK'_C, ← hV_eq]
    exact logEnergy_equilibMeasure hH hHne
  refine ⟨hfr_compl, hK_compl, hV_eq, hcap_eq, ?_⟩
  rw [← hμK_eq, hμK'_C]

end Jsp0863
