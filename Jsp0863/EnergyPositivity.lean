import Jsp0863.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Positive-Definiteness of Logarithmic Energy

Proves that for compactly supported Borel probability measures `μ₁, μ₂` on `ℂ`
of finite logarithmic energy:
1. Their mutual energy `I(μ₁, μ₂)` is finite and satisfies `2 I(μ₁, μ₂) ≤ I(μ₁) + I(μ₂)`.
2. `I(μ₁) + I(μ₂) - 2 I(μ₁, μ₂) = 0 → μ₁ = μ₂`.
3. Consequently, `logEnergy` is strictly convex on finite-energy probability measures.
-/

open scoped ENNReal NNReal Topology RealInnerProductSpace ComplexConjugate CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

lemma mutualLogEnergy_self (μ : Measure ℂ) : mutualLogEnergy μ μ = logEnergy μ := rfl

/-- Helper: if `ν₁, ν₂` are finite measures supported on `closedBall 0 R`, then `‖p.1 - p.2‖ ≤ 2 * max R 1`
for `(ν₁.prod ν₂)`-a.e. `p`. -/
lemma ae_norm_sub_le_of_support_closedBall
    (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), ‖p.1 - p.2‖ ≤ 2 * max R 1 := by
  have h1 : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.1 ∈ closedBall (0 : ℂ) R :=
    Measure.quasiMeasurePreserving_fst.ae (by rwa [ae_iff])
  have h2 : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.2 ∈ closedBall (0 : ℂ) R :=
    Measure.quasiMeasurePreserving_snd.ae (by rwa [ae_iff])
  filter_upwards [h1, h2] with p hp1 hp2
  have a1 : ‖p.1‖ ≤ R := by simpa using hp1
  have a2 : ‖p.2‖ ≤ R := by simpa using hp2
  calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add a1 a2
    _ ≤ max R 1 + max R 1 := add_le_add (le_max_left _ _) (le_max_left _ _)
    _ = 2 * max R 1 := by ring

/-! ## Elementary exponential and Frullani kernel bounds -/

lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    intro x y hx hxy
    have hstep : 1 - Real.exp (-(y - x)) ≤ y - x := by
      have := Real.add_one_le_exp (-(y - x))
      linarith
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hfactor : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hfactor]
    have hnn : 0 ≤ 1 - Real.exp (-(y - x)) := by
      have : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
        ≤ 1 * (1 - Real.exp (-(y - x))) := mul_le_mul_of_nonneg_right hexp_le hnn
      _ = 1 - Real.exp (-(y - x)) := one_mul _
      _ ≤ y - x := hstep
  rcases le_total a b with hab | hba
  · have hpos : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith), neg_sub]
    exact h1 ha hab
  · have hneg : Real.exp (-a) - Real.exp (-b) ≤ 0 := by
      have : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonpos hneg, neg_sub, abs_of_nonneg (by linarith)]
    exact h1 hb hba

/-- The truncated Frullani/Schwinger kernel `K_M(r) = ∫_0^M (e^{-s r^2} - e^{-s}) / (2 s) ds`. -/
noncomputable def frullaniKernel (M r : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)

lemma frullaniIntegrand_norm_le {r s : ℝ} (hs : 0 < s) :
    ‖(Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)‖ ≤ |r ^ 2 - 1| / 2 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
  have hbound : |Real.exp (-(s * r ^ 2)) - Real.exp (-s)| ≤ |s * r ^ 2 - s| :=
    abs_exp_neg_sub_exp_neg_le (by positivity) hs.le
  have hrew : -s * r ^ 2 = -(s * r ^ 2) := by ring
  rw [hrew]
  calc |Real.exp (-(s * r ^ 2)) - Real.exp (-s)| / (2 * s)
      ≤ |s * r ^ 2 - s| / (2 * s) := div_le_div_of_nonneg_right hbound (by positivity)
    _ = (s * |r ^ 2 - 1|) / (2 * s) := by
        rw [show s * r ^ 2 - s = s * (r ^ 2 - 1) by ring, abs_mul, abs_of_pos hs]
    _ = |r ^ 2 - 1| / 2 := by field_simp [hs.ne']

lemma integrableOn_frullaniIntegrand (M r : ℝ) :
    IntegrableOn (fun s : ℝ => (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s))
      (Set.Ioc 0 M) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |r ^ 2 - 1| / 2))
    ?_ ?_
  · exact (by fun_prop : Measurable fun s : ℝ =>
      (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact frullaniIntegrand_norm_le hs.1

private lemma pos_of_mem_uIcc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Set.uIcc a b) :
    0 < u :=
  lt_of_lt_of_le (lt_min ha hb) hu.1

lemma frullaniKernel_eq_sub_integral {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    frullaniKernel M r =
      -Real.log r - (1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by
  have hcont_exp : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id (fun u hu => ne_of_gt hu)
  have hint_ivl : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume a b := by
    intro a b ha hb
    exact (hcont_exp.mono (fun u hu => pos_of_mem_uIcc ha hb hu)).intervalIntegrable
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < M →
      ∫ s in ε..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s) =
        (1 / 2 : ℝ) * ((∫ u in (r ^ 2 * ε)..ε, Real.exp (-u) / u) -
          (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)) := by
    intro ε hε hεM
    have hsplit : ∫ s in ε..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s) =
        (1 / 2 : ℝ) * ((∫ s in ε..M, Real.exp (-s * r ^ 2) / s) -
          (∫ s in ε..M, Real.exp (-s) / s)) := by
      have h1 : IntervalIntegrable (fun s : ℝ => Real.exp (-s * r ^ 2) / s) volume ε M :=
        (ContinuousOn.div (by fun_prop) continuousOn_id
          (fun s hs => (pos_of_mem_uIcc hε hM hs).ne')).intervalIntegrable
      have h2 : IntervalIntegrable (fun s : ℝ => Real.exp (-s) / s) volume ε M :=
        hint_ivl ε M hε hM
      rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    rw [hsplit]
    congr 1
    have hsubst : ∫ s in ε..M, Real.exp (-s * r ^ 2) / s =
        ∫ u in (r ^ 2 * ε)..(r ^ 2 * M), Real.exp (-u) / u := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun u : ℝ => Real.exp (-u) / u) (a := ε) (b := M) (c := r ^ 2)
        (by positivity : r ^ 2 ≠ 0)
      have hrew : (fun s : ℝ => Real.exp (-s * r ^ 2) / s) =
          fun s : ℝ => r ^ 2 * (Real.exp (-(r ^ 2 * s)) / (r ^ 2 * s)) := by
        ext s
        have hr2 : r ^ 2 ≠ 0 := by positivity
        rw [show -s * r ^ 2 = -(r ^ 2 * s) by ring]
        field_simp [hr2]
      rw [hrew, intervalIntegral.integral_const_mul, hcomp, smul_eq_mul]
      field_simp [show r ^ 2 ≠ 0 by positivity]
    rw [hsubst]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ivl (r ^ 2 * ε) ε (by positivity) hε) (hint_ivl ε M hε hM)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ivl (r ^ 2 * ε) (r ^ 2 * M) (by positivity) (by positivity))
      (hint_ivl (r ^ 2 * M) M (by positivity) hM)
    linarith
  have hLHS : Tendsto (fun n : ℕ =>
      ∫ s in (M / ((n : ℝ) + 2))..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s))
      atTop (𝓝 (frullaniKernel M r)) := by
    have hlim : Tendsto (fun n : ℕ => M / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hEq : ∀ n : ℕ,
        ∫ s in (M / ((n : ℝ) + 2))..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s) =
          ∫ s in Set.Ioc 0 M, (Set.Ioc (M / ((n : ℝ) + 2)) M).indicator
            (fun s : ℝ => (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)) s := by
      intro n
      have hle : M / ((n : ℝ) + 2) ≤ M := div_le_self hM.le (by linarith)
      rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (by positivity))]
    simp_rw [hEq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => |r ^ 2 - 1| / 2) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      exact ((by fun_prop : Measurable fun s : ℝ =>
        (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)).indicator measurableSet_Ioc).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hmem : s ∈ Set.Ioc (M / ((n : ℝ) + 2)) M
      · rw [Set.indicator_of_mem hmem]; exact frullaniIntegrand_norm_le hs.1
      · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hev : ∀ᶠ n : ℕ in atTop, M / ((n : ℝ) + 2) < s :=
        (tendsto_order.mp hlim).2 s hs.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hmem : s ∈ Set.Ioc (M / ((n : ℝ) + 2)) M := ⟨hn, hs.2⟩
      exact (Set.indicator_of_mem hmem
        (fun s : ℝ => (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s))).symm
  have hRHS : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * ((∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)),
        Real.exp (-u) / u) - (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)))
      atTop (𝓝 (-Real.log r - (1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)) := by
    have hlim0 : Tendsto (fun n : ℕ => M / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    suffices h1 : Tendsto (fun n : ℕ =>
        ∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)), Real.exp (-u) / u)
        atTop (𝓝 (-2 * Real.log r)) by
      have h2 := (h1.sub (tendsto_const_nhds (x := ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u))).const_mul (1 / 2 : ℝ)
      have heq_lim : (1 / 2 : ℝ) * (-2 * Real.log r - ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u) =
          -Real.log r - (1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by ring
      rwa [heq_lim] at h2
    have hdiff : ∀ n : ℕ,
        |(∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)), Real.exp (-u) / u) -
          (-2 * Real.log r)| ≤ |1 - r ^ 2| * (M / ((n : ℝ) + 2)) := by
      intro n
      set ε := M / ((n : ℝ) + 2)
      have hε : 0 < ε := by positivity
      have hr2ε : 0 < r ^ 2 * ε := by positivity
      have hlog_eq : ∫ u in (r ^ 2 * ε)..ε, (1 : ℝ) / u = -2 * Real.log r := by
        have hzero : (0 : ℝ) ∉ Set.uIcc (r ^ 2 * ε) ε :=
          fun h0 => (pos_of_mem_uIcc hr2ε hε h0).ne' rfl
        rw [integral_one_div hzero, Real.log_div hε.ne' hr2ε.ne',
          Real.log_mul (by positivity) hε.ne', Real.log_pow]
        ring
      have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume (r ^ 2 * ε) ε :=
        hint_ivl (r ^ 2 * ε) ε hr2ε hε
      have hint2 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume (r ^ 2 * ε) ε :=
        (ContinuousOn.div continuousOn_const continuousOn_id
          (fun u hu => (pos_of_mem_uIcc hr2ε hε hu).ne')).intervalIntegrable
      rw [← hlog_eq, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := r ^ 2 * ε) (b := ε) (f := fun u : ℝ => Real.exp (-u) / u - 1 / u) fun u hu => by
        have hu_pos : 0 < u := pos_of_mem_uIcc hr2ε hε (Set.uIoc_subset_uIcc hu)
        rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hu_pos, div_le_one hu_pos]
        have h1 := abs_exp_neg_sub_exp_neg_le hu_pos.le le_rfl
        simpa [Real.exp_zero, abs_of_pos hu_pos] using h1
      rw [Real.norm_eq_abs] at hnorm
      calc |(∫ u in (r ^ 2 * ε)..ε, (Real.exp (-u) / u - 1 / u))|
          ≤ 1 * |ε - r ^ 2 * ε| := hnorm
        _ = |1 - r ^ 2| * ε := by
            rw [one_mul, show ε - r ^ 2 * ε = (1 - r ^ 2) * ε by ring, abs_mul, abs_of_pos hε]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have h0 : Tendsto (fun n : ℕ => |1 - r ^ 2| * (M / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using hlim0.const_mul |1 - r ^ 2|
    rcases (Metric.tendsto_atTop.mp h0) δ hδ with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hdiff n
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt h1 h2
  have hEq_n : ∀ n : ℕ,
      (∫ s in (M / ((n : ℝ) + 2))..M, (Real.exp (-s * r ^ 2) - Real.exp (-s)) / (2 * s)) =
        (1 / 2 : ℝ) * ((∫ u in (r ^ 2 * (M / ((n : ℝ) + 2)))..(M / ((n : ℝ) + 2)),
          Real.exp (-u) / u) - (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u)) := by
    intro n
    refine h_eps _ (by positivity) ?_
    exact div_lt_self hM (by linarith)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n => (hEq_n n).symm)

lemma frullaniKernel_bounds_of_le_one {M r : ℝ} (hM : 0 < M) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ frullaniKernel M r ∧ frullaniKernel M r ≤ -Real.log r := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  constructor
  · unfold frullaniKernel
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    have hexp : Real.exp (-s) ≤ Real.exp (-s * r ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    exact div_nonneg (by linarith) (by linarith [hs.1])
  · rw [frullaniKernel_eq_sub_integral hM hr0]
    have hle : r ^ 2 * M ≤ M := by nlinarith
    have hnn : 0 ≤ ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by
      refine intervalIntegral.integral_nonneg hle fun u hu => ?_
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      exact div_nonneg (Real.exp_pos _).le hu_pos.le
    linarith

lemma frullaniKernel_bounds_of_one_le {M r : ℝ} (hM : 0 < M) (hr1 : 1 ≤ r) :
    -Real.log r ≤ frullaniKernel M r ∧ frullaniKernel M r ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  constructor
  · rw [frullaniKernel_eq_sub_integral hM hr0, intervalIntegral.integral_symm M (r ^ 2 * M)]
    have hle : M ≤ r ^ 2 * M := by nlinarith
    have hnn : 0 ≤ ∫ u in M..(r ^ 2 * M), Real.exp (-u) / u := by
      refine intervalIntegral.integral_nonneg hle fun u hu => ?_
      have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
      exact div_nonneg (Real.exp_pos _).le hu_pos.le
    linarith
  · unfold frullaniKernel
    refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
    have hexp : Real.exp (-s * r ^ 2) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.1])

lemma abs_frullaniKernel_le_abs_log {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    |frullaniKernel M r| ≤ |Real.log r| := by
  rcases le_total r 1 with hr1 | hr1
  · have ⟨h1, h2⟩ := frullaniKernel_bounds_of_le_one hM hr hr1
    have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
    rw [abs_of_nonneg h1, abs_of_nonpos hlog]
    exact h2
  · have ⟨h1, h2⟩ := frullaniKernel_bounds_of_one_le hM hr1
    have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
    rw [abs_of_nonpos h2, abs_of_nonneg hlog]
    linarith

lemma tendsto_frullaniKernel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun M : ℝ => frullaniKernel M r) atTop (𝓝 (-Real.log r)) := by
  have hbound : ∀ M : ℝ, 0 < M →
      |frullaniKernel M r - (-Real.log r)| ≤ Real.exp (-(min 1 (r ^ 2)) * M) * |Real.log r| := by
    intro M hM
    rw [frullaniKernel_eq_sub_integral hM hr]
    have hsimp : -Real.log r - (1 / 2 : ℝ) * (∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u) -
        -Real.log r = -(1 / 2 : ℝ) * ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u := by ring
    rw [hsimp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rcases le_total r 1 with hr1 | hr1
    · have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hle : r ^ 2 * M ≤ M := by nlinarith
      have hmin : min 1 (r ^ 2) = r ^ 2 := min_eq_right hr2
      rw [hmin]
      have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume (r ^ 2 * M) M :=
        (ContinuousOn.div (by fun_prop) continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc (by positivity) hM hu).ne')).intervalIntegrable
      have hint2 : IntervalIntegrable (fun u : ℝ => Real.exp (-(r ^ 2 * M)) / u) volume (r ^ 2 * M) M :=
        (ContinuousOn.div continuousOn_const continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc (by positivity) hM hu).ne')).intervalIntegrable
      have hnn : 0 ≤ ∫ u in (r ^ 2 * M)..M, Real.exp (-u) / u :=
        intervalIntegral.integral_nonneg hle fun u hu =>
          div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le (by positivity) hu.1).le
      rw [abs_of_nonneg hnn]
      have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 fun u hu => by
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1])) hu_pos.le
      have heval : ∫ u in (r ^ 2 * M)..M, Real.exp (-(r ^ 2 * M)) / u =
          Real.exp (-(r ^ 2 * M)) * (-2 * Real.log r) := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) hM,
          Real.log_div hM.ne' (by positivity), Real.log_mul (by positivity) hM.ne', Real.log_pow]
        ring
      rw [heval] at hmono
      have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
      rw [abs_of_nonpos hlog, show -(r ^ 2) * M = -(r ^ 2 * M) by ring]
      linarith
    · have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have hle : M ≤ r ^ 2 * M := by nlinarith
      have hmin : min 1 (r ^ 2) = 1 := min_eq_left hr2
      rw [hmin, intervalIntegral.integral_symm M (r ^ 2 * M), abs_neg]
      have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume M (r ^ 2 * M) :=
        (ContinuousOn.div (by fun_prop) continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc hM (by positivity) hu).ne')).intervalIntegrable
      have hint2 : IntervalIntegrable (fun u : ℝ => Real.exp (-M) / u) volume M (r ^ 2 * M) :=
        (ContinuousOn.div continuousOn_const continuousOn_id (fun u hu =>
          (pos_of_mem_uIcc hM (by positivity) hu).ne')).intervalIntegrable
      have hnn : 0 ≤ ∫ u in M..(r ^ 2 * M), Real.exp (-u) / u :=
        intervalIntegral.integral_nonneg hle fun u hu =>
          div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le hM hu.1).le
      rw [abs_of_nonneg hnn]
      have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 fun u hu => by
        have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1])) hu_pos.le
      have heval : ∫ u in M..(r ^ 2 * M), Real.exp (-M) / u =
          Real.exp (-M) * (2 * Real.log r) := by
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hM (by positivity),
          Real.log_div (by positivity) hM.ne', Real.log_mul (by positivity) hM.ne', Real.log_pow]
        ring
      rw [heval] at hmono
      have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
      rw [abs_of_nonneg hlog, show -(1 : ℝ) * M = -M by ring]
      linarith
  have hc_pos : 0 < min 1 (r ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hr)
  have hlim : Tendsto (fun M : ℝ => Real.exp (-(min 1 (r ^ 2)) * M) * |Real.log r|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -(min 1 (r ^ 2)) * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const |Real.log r|
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hM)
  have h1 := hbound M hMpos
  have h2 := hM₀ M (le_trans (le_max_left _ _) hM)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 h2

/-! ## Gaussian Fourier representation on `ℂ` -/

/-- The characteristic function `v ↦ ∫ exp (I * ⟪z, v⟫) dμ(z)` of a finite Borel measure on `ℂ`. -/
noncomputable def charFun (μ : Measure ℂ) (v : ℂ) : ℂ :=
  ∫ z : ℂ, Complex.exp (Complex.I * (⟪z, v⟫ : ℂ)) ∂μ

lemma continuous_charFun (μ : Measure ℂ) [IsFiniteMeasure μ] : Continuous (charFun μ) := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro v
    exact (by fun_prop : Continuous fun z : ℂ =>
      Complex.exp (Complex.I * (⟪z, v⟫ : ℂ))).aestronglyMeasurable
  · intro v
    refine Filter.Eventually.of_forall fun z => ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · refine Filter.Eventually.of_forall fun z => by fun_prop

lemma integrable_rexp_neg_mul_sq_norm_complex {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℂ => Real.exp (-a * ‖v‖ ^ 2)) volume := by
  have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (a : ℂ)) (by simp [ha]) 0 (0 : ℂ)
  refine h1.norm.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma gaussian_fourier_complex {s : ℝ} (hs : 0 < s) (w : ℂ) :
    Real.exp (-s * ‖w‖ ^ 2) =
      (4 * Real.pi * s)⁻¹ *
        (∫ v : ℂ, Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
          Complex.I * (⟪w, v⟫ : ℂ))).re := by
  have hb : 0 < ((((4 * s)⁻¹ : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w
  have hdim : (Module.finrank ℝ ℂ / 2 : ℂ) = 1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [hdim, Complex.cpow_one] at h
  have hpi : (Real.pi : ℂ) / (((4 * s)⁻¹ : ℝ) : ℂ) = ((4 * Real.pi * s : ℝ) : ℂ) := by
    push_cast
    field_simp [hs.ne']
  have hexp : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (((4 * s)⁻¹ : ℝ) : ℂ)) =
      ((-s * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.I_sq]
    push_cast
    field_simp [hs.ne']
  rw [hpi, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  rw [h, Complex.ofReal_re]
  field_simp [hs.ne', Real.pi_ne_zero]

/-- The quadratic heat-kernel energy form `∬ e^{-s‖z-t‖²} d(μ₁ - μ₂)²`. -/
noncomputable def heatDiff (μ₁ μ₂ : Measure ℂ) (s : ℝ) : ℝ :=
  (∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) +
  (∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) -
  2 * (∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂))

lemma heatDiff_eq_fourier (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {s : ℝ} (hs : 0 < s) :
    heatDiff μ₁ μ₂ s =
      (4 * Real.pi * s)⁻¹ *
        ∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 := by
  have hgauss : Integrable (fun v : ℂ => Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_complex (by positivity)
  have hpair : ∀ (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂) =
        (4 * Real.pi * s)⁻¹ *
          ∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun ν₁ v * conj (charFun ν₂ v)).re := by
    intro ν₁ ν₂ _ _
    have hrew : ∀ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) =
        (4 * Real.pi * s)⁻¹ *
          ∫ v : ℂ, (Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
            Complex.I * (⟪p.1 - p.2, v⟫ : ℂ))).re := by
      intro p
      rw [gaussian_fourier_complex hs (p.1 - p.2)]
      congr 1
      have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := ℂ) (b := (((4 * s)⁻¹ : ℝ) : ℂ)) (by simp; positivity) Complex.I (p.1 - p.2)
      exact (Complex.reCLM.integral_comp_comm hint).symm
    simp_rw [hrew]
    rw [integral_const_mul]
    congr 1
    let gfun : (ℂ × ℂ) → ℂ → ℝ := fun p v =>
      (Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
        Complex.I * (⟪p.1 - p.2, v⟫ : ℂ))).re
    have hprod_int : Integrable (Function.uncurry gfun) ((ν₁.prod ν₂).prod volume) := by
      have hdom : Integrable (fun q : (ℂ × ℂ) × ℂ => Real.exp (-(4 * s)⁻¹ * ‖q.2‖ ^ 2))
          ((ν₁.prod ν₂).prod volume) := hgauss.comp_snd (ν₁.prod ν₂)
      refine Integrable.mono' hdom ?_ ?_
      · exact (by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ =>
          (Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 +
            Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))).re).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun q => ?_
        simp only [Function.uncurry, gfun]
        calc ‖(Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 +
                Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))).re‖
            ≤ ‖Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * (‖q.2‖ : ℂ) ^ 2 +
                Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))‖ := Complex.abs_re_le_norm _
          _ = Real.exp (-(4 * s)⁻¹ * ‖q.2‖ ^ 2) := by
              rw [Complex.norm_exp]
              congr 1
              rw [Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
                Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
              ring
    change ∫ p : ℂ × ℂ, ∫ v : ℂ, gfun p v ∂volume ∂(ν₁.prod ν₂) = _
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hsplit_v : ∀ p : ℂ × ℂ, gfun p v =
        Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) *
          (Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
            conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))).re := by
      intro p
      dsimp [gfun]
      rw [Complex.exp_add, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.re_ofReal_mul]
      congr 2
      have hsub_inn : (v * conj (p.1 - p.2)).re = (v * conj p.1).re - (v * conj p.2).re := by
        rw [map_sub, mul_sub, Complex.sub_re]
      change Complex.exp (Complex.I * ((v * conj (p.1 - p.2)).re : ℂ)) =
        Complex.exp (Complex.I * ((v * conj p.1).re : ℂ)) *
          conj (Complex.exp (Complex.I * ((v * conj p.2).re : ℂ)))
      rw [hsub_inn, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg]
      congr 1
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp_rw [hsplit_v]
    rw [integral_const_mul]
    congr 1
    have hint_c : Integrable (fun p : ℂ × ℂ =>
        Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
          conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))) (ν₁.prod ν₂) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (by fun_prop : Continuous fun p : ℂ × ℂ =>
          Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
            conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun p => ?_
        rw [norm_mul, RCLike.norm_conj, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre_comm := Complex.reCLM.integral_comp_comm hint_c
    change (∫ p : ℂ × ℂ, (Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
      conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ)))).re ∂(ν₁.prod ν₂)) =
      (∫ p : ℂ × ℂ, Complex.exp (Complex.I * (⟪p.1, v⟫ : ℂ)) *
        conj (Complex.exp (Complex.I * (⟪p.2, v⟫ : ℂ))) ∂(ν₁.prod ν₂)).re at hre_comm
    rw [hre_comm]
    congr 1
    rw [integral_prod_mul (f := fun z : ℂ => Complex.exp (Complex.I * (⟪z, v⟫ : ℂ)))
      (g := fun t : ℂ => conj (Complex.exp (Complex.I * (⟪t, v⟫ : ℂ))))]
    congr 1
    exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (by fun_prop : Continuous fun t : ℂ => Complex.exp (Complex.I * (⟪t, v⟫ : ℂ))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])))
  unfold heatDiff
  rw [hpair μ₁ μ₁, hpair μ₂ μ₂, hpair μ₁ μ₂]
  have hint_g : ∀ (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      Integrable (fun v : ℂ => Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) *
        (charFun ν₁ v * conj (charFun ν₂ v)).re) volume := by
    intro ν₁ ν₂ _ _
    have hcf_bdd : ∀ (ν : Measure ℂ) [IsFiniteMeasure ν] (v : ℂ),
        ‖charFun ν v‖ ≤ (ν Set.univ).toReal := by
      intro ν _ v
      calc ‖charFun ν v‖ ≤ ∫ _z : ℂ, (1 : ℝ) ∂ν := by
            refine norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall fun z => ?_)
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        _ = (ν Set.univ).toReal := by simp [Measure.real]
    refine Integrable.mono' (hgauss.const_mul ((ν₁ Set.univ).toReal * (ν₂ Set.univ).toReal)) ?_ ?_
    · exact ((by fun_prop : Continuous fun v : ℂ => Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2)).mul
        (Complex.continuous_re.comp ((continuous_charFun ν₁).mul
          (Complex.continuous_conj.comp (continuous_charFun ν₂))))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ((ν₁ Set.univ).toReal * _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ‖(charFun ν₁ v * conj (charFun ν₂ v)).re‖
          ≤ ‖charFun ν₁ v * conj (charFun ν₂ v)‖ := Complex.abs_re_le_norm _
        _ = ‖charFun ν₁ v‖ * ‖charFun ν₂ v‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ (ν₁ Set.univ).toReal * (ν₂ Set.univ).toReal :=
            mul_le_mul (hcf_bdd ν₁ v) (hcf_bdd ν₂ v) (norm_nonneg _) ENNReal.toReal_nonneg
  have hcomb : (4 * Real.pi * s)⁻¹ *
      (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₁ v)).re) +
    (4 * Real.pi * s)⁻¹ *
      (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₂ v * conj (charFun μ₂ v)).re) -
    2 * ((4 * Real.pi * s)⁻¹ *
      (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₂ v)).re)) =
    (4 * Real.pi * s)⁻¹ *
      ((∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₁ v)).re) +
       (∫ v : ℂ, Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₂ v * conj (charFun μ₂ v)).re) -
       (∫ v : ℂ, 2 * (Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₂ v)).re))) := by
    rw [integral_const_mul]; ring
  rw [hcomb]
  congr 1
  rw [← integral_add (hint_g μ₁ μ₁) (hint_g μ₂ μ₂)]
  have h12 : Integrable (fun v : ℂ =>
      Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₁ v * conj (charFun μ₁ v)).re +
      Real.exp (-(4 * s)⁻¹ * ‖v‖ ^ 2) * (charFun μ₂ v * conj (charFun μ₂ v)).re) volume :=
    (hint_g μ₁ μ₁).add (hint_g μ₂ μ₂)
  rw [← integral_sub h12 ((hint_g μ₁ μ₂).const_mul 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  have hnorm_sq : ∀ a b : ℂ, ‖a - b‖ ^ 2 =
      (a * conj a).re + (b * conj b).re - 2 * (a * conj b).re := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp [Complex.mul_conj, Complex.normSq_apply]
  rw [hnorm_sq (charFun μ₁ v) (charFun μ₂ v)]
  ring

lemma heatDiff_nonneg (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {s : ℝ} (hs : 0 < s) : 0 ≤ heatDiff μ₁ μ₂ s := by
  rw [heatDiff_eq_fourier μ₁ μ₂ hs]
  refine mul_nonneg (by positivity) ?_
  exact integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-! ## Connection between `frullaniKernel`, `heatDiff`, and `logEnergy` -/

lemma continuous_heatDiff (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ContinuousOn (heatDiff μ₁ μ₂) (Set.Ioi 0) := by
  have hcont_pair : ∀ (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ContinuousOn (fun s : ℝ => ∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂))
        (Set.Ioi 0) := by
    intro ν₁ ν₂ _ _
    refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro s _
      exact (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg _)
    · refine Filter.Eventually.of_forall fun p => ?_
      exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).continuousOn
  unfold heatDiff
  exact ((hcont_pair μ₁ μ₁).add (hcont_pair μ₂ μ₂)).sub ((hcont_pair μ₁ μ₂).const_mul 2)

lemma frullani_quadratic_eq_integral_heatDiff
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {R M : ℝ} (_hM : 0 < M)
    (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    (∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(μ₁.prod μ₁)) +
    (∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(μ₂.prod μ₂)) -
    2 * (∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(μ₁.prod μ₂)) =
      ∫ s in Set.Ioc 0 M, heatDiff μ₁ μ₂ s / (2 * s) := by
  let D : ℝ := 2 * max R 1
  have hpair : ∀ (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      ν₁ (closedBall (0 : ℂ) R)ᶜ = 0 → ν₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
      ∫ p : ℂ × ℂ, frullaniKernel M ‖p.1 - p.2‖ ∂(ν₁.prod ν₂) =
        ∫ s in Set.Ioc 0 M,
          ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s) := by
    intro ν₁ ν₂ _ _ hs₁ hs₂
    have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hs₁ hs₂
    let ffun : (ℂ × ℂ) → ℝ → ℝ := fun p s =>
      (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)
    have hprod_int : Integrable (Function.uncurry ffun)
        ((ν₁.prod ν₂).prod (volume.restrict (Set.Ioc 0 M))) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 M)) :=
        ⟨by simp⟩
      refine Integrable.mono' (integrable_const ((D ^ 2 + 1) / 2)) ?_ ?_
      · exact (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℝ =>
          (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)).aestronglyMeasurable
      · have h1 : ∀ᵐ q : (ℂ × ℂ) × ℝ ∂((ν₁.prod ν₂).prod (volume.restrict (Set.Ioc 0 M))),
            ‖q.1.1 - q.1.2‖ ≤ D := Measure.quasiMeasurePreserving_fst.ae hae
        have h2 : ∀ᵐ q : (ℂ × ℂ) × ℝ ∂((ν₁.prod ν₂).prod (volume.restrict (Set.Ioc 0 M))),
            q.2 ∈ Set.Ioc 0 M := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [h1, h2] with q hp hs
        simp only [Function.uncurry, ffun]
        calc ‖(Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)‖
            ≤ |‖q.1.1 - q.1.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
          _ ≤ (‖q.1.1 - q.1.2‖ ^ 2 + 1) / 2 := by
              gcongr
              exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
          _ ≤ (D ^ 2 + 1) / 2 := by gcongr
    change (∫ p : ℂ × ℂ, (∫ s in Set.Ioc 0 M, ffun p s) ∂(ν₁.prod ν₂)) = _
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    dsimp [ffun]
    rw [integral_div, integral_sub]
    · simp only [integral_const, probReal_univ, one_smul]
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _)
    · exact integrable_const _
  have hint_s : ∀ (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      ν₁ (closedBall (0 : ℂ) R)ᶜ = 0 → ν₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
      IntegrableOn (fun s : ℝ =>
        ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s))
        (Set.Ioc 0 M) volume := by
    intro ν₁ ν₂ _ _ hs₁ hs₂
    have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hs₁ hs₂
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (D ^ 2 + 1) / 2))
      ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ =>
          ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s))
          (Set.Ioi 0) := by
        have hc1 : ContinuousOn (fun s : ℝ =>
            ∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) (Set.Ioi 0) := by
          refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
            (fun s _ => (by fun_prop : Continuous fun p : ℂ × ℂ =>
              Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable)
            (fun s hs => Filter.Eventually.of_forall fun p => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sq_nonneg _))
            (integrable_const 1)
            (Filter.Eventually.of_forall fun p =>
              (by fun_prop : Continuous fun s : ℝ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).continuousOn)
        exact (hc1.sub (by fun_prop)).div (by fun_prop) (fun s hs => by linarith [Set.mem_Ioi.mp hs])
      exact (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hrew : ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s) =
          ∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂) := by
        rw [integral_div, integral_sub]
        · simp only [integral_const, probReal_univ, one_smul]
        · refine Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _))
        · exact integrable_const _
      rw [hrew]
      calc ‖∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂)‖
          ≤ ∫ _p : ℂ × ℂ, (D ^ 2 + 1) / 2 ∂(ν₁.prod ν₂) := by
            refine norm_integral_le_of_norm_le (integrable_const _) ?_
            filter_upwards [hae] with p hp
            calc ‖(Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
                ≤ |‖p.1 - p.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
              _ ≤ (‖p.1 - p.2‖ ^ 2 + 1) / 2 := by
                  gcongr
                  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
              _ ≤ (D ^ 2 + 1) / 2 := by gcongr
        _ = (D ^ 2 + 1) / 2 := by simp
  rw [hpair μ₁ μ₁ hsupp₁ hsupp₁, hpair μ₂ μ₂ hsupp₂ hsupp₂, hpair μ₁ μ₂ hsupp₁ hsupp₂,
    ← integral_const_mul,
    ← integral_add (hint_s μ₁ μ₁ hsupp₁ hsupp₁) (hint_s μ₂ μ₂ hsupp₂ hsupp₂)]
  have h12 : IntegrableOn (fun s : ℝ =>
      ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s) +
      ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s))
      (Set.Ioc 0 M) volume := (hint_s μ₁ μ₁ hsupp₁ hsupp₁).add (hint_s μ₂ μ₂ hsupp₂ hsupp₂)
  rw [← integral_sub h12 ((hint_s μ₁ μ₂ hsupp₁ hsupp₂).const_mul 2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  unfold heatDiff
  ring

/-! ## Bridging `logEnergy` / `mutualLogEnergy` with Bochner integrals -/

lemma lintegral_logPosENN_lt_top (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂) < ⊤ := by
  let D : ℝ := 2 * max R 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hae : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), logPosENN p.1 p.2 ≤ ENNReal.ofReal (Real.log D) := by
    filter_upwards [ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hsupp₁ hsupp₂] with p hdist
    unfold logPosENN
    refine ENNReal.ofReal_le_ofReal (max_le (Real.log_nonneg hD) ?_)
    by_cases h0 : ‖p.1 - p.2‖ = 0
    · rw [h0, Real.log_zero]; exact Real.log_nonneg hD
    · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hdist
  calc ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)
      ≤ ∫⁻ _p : ℂ × ℂ, ENNReal.ofReal (Real.log D) ∂(ν₁.prod ν₂) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.log D) * (ν₁.prod ν₂) Set.univ := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma ereal_coe_ennreal_sub_ne_bot (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) ≠ ⊥ := by
  by_cases ha : a = ⊤
  · subst ha
    have hb_eq : (b : EReal) = ((b.toReal : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_toReal hb]
    rw [EReal.coe_ennreal_top, hb_eq]
    simp
  · have ha_eq : (a : EReal) = ((a.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal ha).symm
    have hb_eq : (b : EReal) = ((b.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hb).symm
    rw [ha_eq, hb_eq, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _

private lemma ereal_coe_ennreal_sub_eq_top_iff (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) = ⊤ ↔ a = ⊤ := by
  have hb_eq : (b : EReal) = ((b.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hb).symm
  by_cases ha : a = ⊤
  · subst ha
    rw [EReal.coe_ennreal_top, hb_eq]
    simp
  · have ha_eq : (a : EReal) = ((a.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal ha).symm
    rw [ha_eq, hb_eq, ← EReal.coe_sub]
    simp [ha]
    exact EReal.coe_ne_top _

lemma mutualLogEnergy_ne_bot (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    mutualLogEnergy ν₁ ν₂ ≠ ⊥ :=
  ereal_coe_ennreal_sub_ne_bot _ (lintegral_logPosENN_lt_top ν₁ ν₂ hsupp₁ hsupp₂).ne

lemma logEnergy_ne_bot (μ : Measure ℂ) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : ℂ) R)ᶜ = 0) :
    logEnergy μ ≠ ⊥ :=
  mutualLogEnergy_ne_bot μ μ hsupp hsupp

lemma integrable_log_norm_of_mutualLogEnergy_ne_top
    (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin : mutualLogEnergy ν₁ ν₂ ≠ ⊤) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν₁.prod ν₂) ∧
    (∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.1 ≠ p.2) ∧
    (mutualLogEnergy ν₁ ν₂).toReal = -∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂(ν₁.prod ν₂) := by
  have hpos_lt := lintegral_logPosENN_lt_top ν₁ ν₂ hsupp₁ hsupp₂
  have hinv_ne_top : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂) ≠ ⊤ := by
    intro htop
    apply hfin
    unfold mutualLogEnergy
    exact (ereal_coe_ennreal_sub_eq_top_iff _ hpos_lt.ne).mpr htop
  have hinv_lt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂) < ⊤ := hinv_ne_top.lt_top
  have hae_ne : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂), p.1 ≠ p.2 := by
    filter_upwards [ae_lt_top measurable_logInvPosENN hinv_ne_top] with p hp
    intro heq
    simp [logInvPosENN, heq] at hp
  have hint_pos : Integrable (fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)) (ν₁.prod ν₂) := by
    refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ p : ℂ × ℂ, ‖max 0 (Real.log ‖p.1 - p.2‖)‖ₑ = logPosENN p.1 p.2 := fun p => by
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]; rfl
    simp_rw [hrew]
    exact hpos_lt
  have hint_neg : Integrable (fun p : ℂ × ℂ => max 0 (-Real.log ‖p.1 - p.2‖)) (ν₁.prod ν₂) := by
    refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => max 0 (-Real.log ‖p.1 - p.2‖)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂),
        ‖max 0 (-Real.log ‖p.1 - p.2‖)‖ₑ = logInvPosENN p.1 p.2 := by
      filter_upwards [hae_ne] with p hp
      rw [Real.enorm_eq_ofReal (le_max_left _ _)]
      simp [logInvPosENN, hp]
    rw [lintegral_congr_ae hrew]
    exact hinv_lt
  have hlog_eq : (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) =
      fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖) - max 0 (-Real.log ‖p.1 - p.2‖) := by
    ext p
    rcases le_total 0 (Real.log ‖p.1 - p.2‖) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  have hint : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν₁.prod ν₂) := by
    rw [hlog_eq]; exact hint_pos.sub hint_neg
  refine ⟨hint, hae_ne, ?_⟩
  unfold mutualLogEnergy
  have h1 : (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)).toReal =
      ∫ p : ℂ × ℂ, max 0 (-Real.log ‖p.1 - p.2‖) ∂(ν₁.prod ν₂) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun p : ℂ × ℂ => max 0 (-Real.log ‖p.1 - p.2‖))
      (Filter.Eventually.of_forall fun _ => le_max_left _ _)
      hint_neg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with p hp
    simp [logInvPosENN, hp]
  have h2 : (∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)).toReal =
      ∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(ν₁.prod ν₂) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖))
      (Filter.Eventually.of_forall fun _ => le_max_left _ _)
      hint_pos.aestronglyMeasurable]
    rfl
  rw [← EReal.coe_ennreal_toReal hinv_ne_top, ← EReal.coe_ennreal_toReal hpos_lt.ne,
    ← EReal.coe_sub, EReal.toReal_coe, h1, h2]
  have hsub := integral_sub hint_pos hint_neg
  change (∫ p : ℂ × ℂ, (max 0 (Real.log ‖p.1 - p.2‖) - max 0 (-Real.log ‖p.1 - p.2‖)) ∂(ν₁.prod ν₂)) = _ at hsub
  rw [← hlog_eq] at hsub
  linarith

lemma tendsto_integral_frullaniKernel
    (ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin : mutualLogEnergy ν₁ ν₂ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(ν₁.prod ν₂))
      atTop (𝓝 (mutualLogEnergy ν₁ ν₂).toReal) := by
  obtain ⟨hint, hae_ne, hval⟩ := integrable_log_norm_of_mutualLogEnergy_ne_top ν₁ ν₂ hsupp₁ hsupp₂ hfin
  rw [hval, ← integral_neg]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p : ℂ × ℂ => |Real.log ‖p.1 - p.2‖|) ?_ hint.norm ?_ ?_
  · intro n
    have hmeas : Measurable (fun p : ℂ × ℂ => frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) := by
      unfold frullaniKernel
      have h1 : Measurable (fun q : (ℂ × ℂ) × ℝ =>
          (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)) := by fun_prop
      exact h1.stronglyMeasurable.integral_prod_right.measurable
    exact hmeas.aestronglyMeasurable
  · intro n
    filter_upwards [hae_ne] with p hp
    rw [Real.norm_eq_abs]
    exact abs_frullaniKernel_le_abs_log (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  · filter_upwards [hae_ne] with p hp
    exact (tendsto_frullaniKernel (norm_pos_iff.mpr (sub_ne_zero.mpr hp))).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ## Main energy positivity and uniqueness theorems -/

/-- If `μ₁, μ₂` are compactly supported probability measures of finite logarithmic energy,
then their mutual energy `I(μ₁, μ₂)` is finite and satisfies `2 I(μ₁, μ₂) ≤ I(μ₁) + I(μ₂)`. -/
theorem mutualLogEnergy_ne_top_and_le
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin₁ : logEnergy μ₁ ≠ ⊤) (hfin₂ : logEnergy μ₂ ≠ ⊤) :
    mutualLogEnergy μ₁ μ₂ ≠ ⊤ ∧
      2 * (mutualLogEnergy μ₁ μ₂).toReal ≤ (logEnergy μ₁).toReal + (logEnergy μ₂).toReal := by
  have hstep : ∀ n : ℕ,
      2 * (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₂)) ≤
        (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁)) +
        (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂)) := by
    intro n
    have hq := frullani_quadratic_eq_integral_heatDiff μ₁ μ₂ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      hsupp₁ hsupp₂
    have hnn : 0 ≤ ∫ s in Set.Ioc 0 ((n : ℝ) + 1), heatDiff μ₁ μ₂ s / (2 * s) :=
      setIntegral_nonneg measurableSet_Ioc fun s hs =>
        div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1])
    linarith
  have hlim₁ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁))
      atTop (𝓝 (logEnergy μ₁).toReal) :=
    tendsto_integral_frullaniKernel μ₁ μ₁ hsupp₁ hsupp₁ hfin₁
  have hlim₂ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂))
      atTop (𝓝 (logEnergy μ₂).toReal) :=
    tendsto_integral_frullaniKernel μ₂ μ₂ hsupp₂ hsupp₂ hfin₂
  have hpos_lt := lintegral_logPosENN_lt_top μ₁ μ₂ hsupp₁ hsupp₂
  have hinv_lt : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ₁.prod μ₂) < ⊤ := by
    have hpos_int : Integrable (fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)) (μ₁.prod μ₂) := by
      refine ⟨(by fun_prop : Measurable fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [Real.enorm_eq_ofReal (le_max_left _ _)]
      exact hpos_lt
    have hpt_le : ∀ n : ℕ, ∀ p : ℂ × ℂ,
        max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) ≤
          frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ + max 0 (Real.log ‖p.1 - p.2‖) := by
      intro n p
      rcases le_total ‖p.1 - p.2‖ 1 with h1 | h1
      · have hnn : 0 ≤ frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ := by
          unfold frullaniKernel
          refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
          have : ‖p.1 - p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.1 - p.2)]
          exact div_nonneg (by linarith [Real.exp_le_exp.mpr (show -s ≤ -s * ‖p.1 - p.2‖ ^ 2 by nlinarith [hs.1])])
            (by linarith [hs.1])
        rw [max_eq_right hnn]
        linarith [le_max_left (0 : ℝ) (Real.log ‖p.1 - p.2‖)]
      · have ⟨hlo, hhi⟩ := frullaniKernel_bounds_of_one_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) h1
        rw [max_eq_left hhi, max_eq_right (Real.log_nonneg h1)]
        linarith
    have hlim_pt : ∀ p : ℂ × ℂ,
        logInvPosENN p.1 p.2 ≤ liminf (fun n : ℕ =>
          ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖))) atTop := by
      intro p
      by_cases heq : p.1 = p.2
      · simp only [logInvPosENN, heq, ↓reduceIte, sub_self, norm_zero]
        suffices htop : Tendsto (fun n : ℕ => frullaniKernel ((n : ℝ) + 1) 0) atTop atTop by
          have h1 : Tendsto (fun n : ℕ =>
              ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) 0))) atTop (𝓝 ⊤) := by
            rw [ENNReal.tendsto_nhds_top_iff_nnreal]
            intro b
            filter_upwards [(tendsto_atTop.mp htop) ((b : ℝ) + 1)] with n hn
            have hlt : (b : ℝ) < max 0 (frullaniKernel ((n : ℝ) + 1) 0) :=
              lt_of_lt_of_le (by linarith) (hn.trans (le_max_right _ _))
            exact (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mpr (by simpa using hlt)
          exact le_of_eq h1.liminf_eq.symm
        have hlb : ∀ n : ℕ, ((1 - Real.exp (-1)) / 2) * Real.log ((n : ℝ) + 1) ≤
            frullaniKernel ((n : ℝ) + 1) 0 := by
          intro n
          unfold frullaniKernel
          have hsub : Set.Ioc (1 : ℝ) ((n : ℝ) + 1) ⊆ Set.Ioc 0 ((n : ℝ) + 1) :=
            Set.Ioc_subset_Ioc_left (by norm_num)
          have hnonneg_on : ∀ s ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
              0 ≤ (Real.exp (-s * 0 ^ 2) - Real.exp (-s)) / (2 * s) := fun s hs => by
            simp only [sq, mul_zero, Real.exp_zero]
            have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
            exact div_nonneg (by linarith) (by linarith [hs.1])
          calc ((1 - Real.exp (-1)) / 2) * Real.log ((n : ℝ) + 1)
              = ∫ s in (1 : ℝ)..((n : ℝ) + 1), ((1 - Real.exp (-1)) / 2) * s⁻¹ := by
                rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by positivity)]
                simp
            _ = ∫ s in Set.Ioc (1 : ℝ) ((n : ℝ) + 1), ((1 - Real.exp (-1)) / 2) * s⁻¹ :=
                intervalIntegral.integral_of_le (by linarith)
            _ ≤ ∫ s in Set.Ioc (1 : ℝ) ((n : ℝ) + 1),
                  (Real.exp (-s * 0 ^ 2) - Real.exp (-s)) / (2 * s) := by
                refine setIntegral_mono_on ?_ ((integrableOn_frullaniIntegrand _ _).mono_set hsub)
                  measurableSet_Ioc fun s hs => ?_
                · have hcont : ContinuousOn (fun s : ℝ => ((1 - Real.exp (-1)) / 2) * s⁻¹)
                      (Set.Icc 1 ((n : ℝ) + 1)) :=
                    continuousOn_const.mul (continuousOn_inv₀.mono fun s hs =>
                      ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
                  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
                · simp only [sq, mul_zero, Real.exp_zero]
                  have hexp : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [hs.1])
                  have hs0 : 0 < s := by linarith [hs.1]
                  rw [div_eq_mul_inv (1 - Real.exp (-s)), mul_inv, ← mul_assoc, div_eq_mul_inv]
                  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hs0.le)
                  exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
            _ ≤ ∫ s in Set.Ioc (0 : ℝ) ((n : ℝ) + 1),
                  (Real.exp (-s * 0 ^ 2) - Real.exp (-s)) / (2 * s) :=
                setIntegral_mono_set (integrableOn_frullaniIntegrand _ _)
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hnonneg_on s hs)
                  (Filter.Eventually.of_forall hsub)
        have hc : 0 < (1 - Real.exp (-1)) / 2 := by
          have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          linarith
        refine tendsto_atTop_mono hlb ?_
        exact Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      · simp only [logInvPosENN, heq, ↓reduceIte]
        have h1 : Tendsto (fun n : ℕ =>
            ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)))
            atTop (𝓝 (ENNReal.ofReal (max 0 (-Real.log ‖p.1 - p.2‖)))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          exact (continuous_const.max continuous_id).continuousAt.tendsto.comp
            ((tendsto_frullaniKernel (norm_pos_iff.mpr (sub_ne_zero.mpr heq))).comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        exact le_of_eq h1.liminf_eq.symm
    have hfatou : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ₁.prod μ₂) ≤
        liminf (fun n : ℕ => ∫⁻ p : ℂ × ℂ,
          ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)) ∂(μ₁.prod μ₂)) atTop := by
      refine le_trans (lintegral_mono hlim_pt) ?_
      refine lintegral_liminf_le fun n => ?_
      have hmeas : Measurable (fun p : ℂ × ℂ => frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) := by
        unfold frullaniKernel
        exact (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℝ =>
          (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)).stronglyMeasurable.integral_prod_right.measurable
      exact ENNReal.measurable_ofReal.comp (measurable_const.max hmeas)
    have hbdd_seq : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖))
          ∂(μ₁.prod μ₂) ≤ ENNReal.ofReal C := by
      set B := ((logEnergy μ₁).toReal + (logEnergy μ₂).toReal) / 2 + 1 +
        ∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(μ₁.prod μ₂)
      refine ⟨B, ?_⟩
      have hev : ∀ᶠ n : ℕ in atTop,
          (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁)) +
          (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂)) ≤
          (logEnergy μ₁).toReal + (logEnergy μ₂).toReal + 2 :=
        ((tendsto_order.mp (hlim₁.add hlim₂)).2 _ (by linarith)).mono fun _ h => h.le
      filter_upwards [hev] with n hn
      have hint_f : Integrable (fun p : ℂ × ℂ => frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)
          (μ₁.prod μ₂) := by
        let D : ℝ := 2 * max R 1
        have hae := ae_norm_sub_le_of_support_closedBall μ₁ μ₂ hsupp₁ hsupp₂
        refine Integrable.mono' (integrable_const (((n : ℝ) + 1) * ((D ^ 2 + 1) / 2))) ?_ ?_
        · unfold frullaniKernel
          exact (by fun_prop : Measurable fun q : (ℂ × ℂ) × ℝ =>
            (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2)) / (2 * q.2)).stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable
        · filter_upwards [hae] with p hp
          unfold frullaniKernel
          calc ‖∫ s in Set.Ioc 0 ((n : ℝ) + 1), (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
              ≤ ∫ _s in Set.Ioc 0 ((n : ℝ) + 1), (D ^ 2 + 1) / 2 := by
                refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                calc ‖(Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
                    ≤ |‖p.1 - p.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
                  _ ≤ (‖p.1 - p.2‖ ^ 2 + 1) / 2 := by
                      gcongr; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
                  _ ≤ (D ^ 2 + 1) / 2 := by gcongr
            _ = ((n : ℝ) + 1) * ((D ^ 2 + 1) / 2) := by
                simp [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hint_max : Integrable (fun p : ℂ × ℂ => max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖))
          (μ₁.prod μ₂) := (integrable_const 0).sup hint_f
      rw [← ofReal_integral_eq_lintegral_ofReal hint_max (Filter.Eventually.of_forall fun _ => le_max_left _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_int : ∫ p : ℂ × ℂ, max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) ∂(μ₁.prod μ₂) ≤
          (∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₂)) +
          (∫ p : ℂ × ℂ, max 0 (Real.log ‖p.1 - p.2‖) ∂(μ₁.prod μ₂)) := by
        rw [← integral_add hint_f hpos_int]
        exact integral_mono hint_max (hint_f.add hpos_int) (hpt_le n)
      have hst := hstep n
      have hle_B : ∫ p : ℂ × ℂ, max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖) ∂(μ₁.prod μ₂) ≤ B := by
        dsimp only [B]; linarith
      exact hle_B
    rcases hbdd_seq with ⟨C, hC⟩
    have hle_C : liminf (fun n : ℕ => ∫⁻ p : ℂ × ℂ,
        ENNReal.ofReal (max 0 (frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖)) ∂(μ₁.prod μ₂)) atTop ≤
        ENNReal.ofReal C :=
      Filter.liminf_le_of_frequently_le' hC.frequently
    exact lt_of_le_of_lt (hfatou.trans hle_C) ENNReal.ofReal_lt_top
  have hmut_ne_top : mutualLogEnergy μ₁ μ₂ ≠ ⊤ := by
    unfold mutualLogEnergy
    intro htop
    exact hinv_lt.ne ((ereal_coe_ennreal_sub_eq_top_iff _ hpos_lt.ne).mp htop)
  refine ⟨hmut_ne_top, ?_⟩
  have hlim₁₂ := tendsto_integral_frullaniKernel μ₁ μ₂ hsupp₁ hsupp₂ hmut_ne_top
  exact le_of_tendsto_of_tendsto (hlim₁₂.const_mul 2) (hlim₁.add hlim₂) (Filter.Eventually.of_forall hstep)

/-- Characteristic function uniqueness on compact subsets of `ℂ` via Stone–Weierstrass. -/
theorem measure_eq_of_charFun_eq
    (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hcf : ∀ v : ℂ, charFun μ₁ v = charFun μ₂ v) :
    μ₁ = μ₂ := by
  let K : Set ℂ := closedBall (0 : ℂ) (max R 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK₁ : μ₁ Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (closedBall_subset_closedBall (le_max_left R 1))) hsupp₁
  have hK₂ : μ₂ Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (closedBall_subset_closedBall (le_max_left R 1))) hsupp₂
  let e : ℂ → C(K, ℂ) := fun v =>
    ⟨fun z => Complex.exp (Complex.I * (⟪(z : ℂ), v⟫ : ℂ)), by fun_prop⟩
  let A : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ (Set.range e)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)
    set v : ℂ := ((‖(x : ℂ) - (y : ℂ)‖ ^ 2)⁻¹ : ℝ) • ((x : ℂ) - (y : ℂ))
    refine ⟨e v, ⟨e v, StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range e) ⟨v, rfl⟩, rfl⟩, ?_⟩
    intro heq
    have hdiff : ⟪(x : ℂ) - (y : ℂ), v⟫ = 1 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hne]
    have hratio : Complex.exp (Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      have h1 : Complex.exp (Complex.I * (⟪(x : ℂ), v⟫ : ℂ)) =
          Complex.exp (Complex.I * (⟪(y : ℂ), v⟫ : ℂ)) := heq
      rw [← hdiff, inner_sub_left, Complex.ofReal_sub, mul_sub, Complex.exp_sub, h1,
        div_self (Complex.exp_ne_zero _)]
    rw [Complex.ofReal_one, mul_one, Complex.exp_eq_one_iff] at hratio
    rcases hratio with ⟨n, hn⟩
    have hre : (1 : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have := congr_arg Complex.im hn
      simp only [Complex.I_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, add_zero, zero_mul,
        Complex.re_ofNat, Complex.im_ofNat] at this
      have h2pi : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by simp [Complex.mul_re]
      rwa [h2pi] at this
    have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
    rcases Int.lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
      nlinarith
    · norm_num at hre
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let intK : Measure ℂ → C(K, ℂ) → ℂ := fun μ g =>
    ∫ z : ℂ, (if h : z ∈ K then g ⟨z, h⟩ else 0) ∂μ
  have hlin_int : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ] (g : C(K, ℂ)),
      Integrable (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) μ := by
    intro μ _ g
    refine Integrable.mono' (integrable_const ‖g‖) ?_ ?_
    · have hmeasK : MeasurableSet K := isClosed_closedBall.measurableSet
      have hcont : ContinuousOn (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) K := by
        intro z hz
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        rcases Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := ⟨z, hz⟩)) ε hε with ⟨δ, hδ, hball⟩
        refine ⟨δ, hδ, fun x hx hxz => ?_⟩
        simp only [hx, hz, ↓reduceDIte]
        exact hball (by simpa [Subtype.dist_eq] using hxz)
      have hEq : (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) =
          K.indicator (fun z : ℂ => if h : z ∈ K then g ⟨z, h⟩ else 0) := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [hEq]
      exact (aestronglyMeasurable_indicator_iff hmeasK).mpr (hcont.aestronglyMeasurable hmeasK)
    · refine Filter.Eventually.of_forall fun z => ?_
      split_ifs with hz
      · exact g.norm_coe_le_norm ⟨z, hz⟩
      · rw [norm_zero]; exact norm_nonneg g
  have hint_eq_on_A : ∀ g : C(K, ℂ), g ∈ A → intK μ₁ g = intK μ₂ g := by
    have hgen : ∀ v : ℂ, intK μ₁ (e v) = intK μ₂ (e v) := by
      intro v
      have h1 : intK μ₁ (e v) = charFun μ₁ v := by
        unfold intK charFun
        refine integral_congr_ae ?_
        have hmem : ∀ᵐ z ∂μ₁, z ∈ K := by rwa [ae_iff]
        filter_upwards [hmem] with z hz
        simp [hz, e]
      have h2 : intK μ₂ (e v) = charFun μ₂ v := by
        unfold intK charFun
        refine integral_congr_ae ?_
        have hmem : ∀ᵐ z ∂μ₂, z ∈ K := by rwa [ae_iff]
        filter_upwards [hmem] with z hz
        simp [hz, e]
      rw [h1, h2, hcf v]
    let S : StarSubalgebra ℂ C(K, ℂ) :=
      { toSubalgebra :=
          { carrier := (Submodule.span ℂ (Set.range e) : Set C(K, ℂ))
            mul_mem' := by
              intro f g hf hg
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
              · rintro _ ⟨v, rfl⟩
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
                · rintro _ ⟨w, rfl⟩
                  have hmul : e v * e w = e (v + w) := by
                    ext z
                    change Complex.exp (Complex.I * (⟪(z : ℂ), v⟫ : ℂ)) *
                        Complex.exp (Complex.I * (⟪(z : ℂ), w⟫ : ℂ)) =
                      Complex.exp (Complex.I * (⟪(z : ℂ), v + w⟫ : ℂ))
                    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
                  rw [hmul]
                  exact Submodule.subset_span ⟨v + w, rfl⟩
                · simp
                · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
                · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
              · simp
              · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
              · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
            one_mem' := by
              have h1 : (1 : C(K, ℂ)) = e 0 := by ext z; simp [e]
              rw [h1]
              exact Submodule.subset_span ⟨0, rfl⟩
            add_mem' := Submodule.add_mem _
            zero_mem' := Submodule.zero_mem _
            algebraMap_mem' := fun c => by
              have hc : algebraMap ℂ C(K, ℂ) c = c • e 0 := by ext z; simp [e]
              rw [hc]
              exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩) }
        star_mem' := by
          intro f hf
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
          · rintro _ ⟨v, rfl⟩
            have hst : star (e v) = e (-v) := by
              ext z
              simp only [ContinuousMap.coe_star, Pi.star_apply, Complex.star_def, e,
                ContinuousMap.coe_mk, ← Complex.exp_conj, map_mul, Complex.conj_I,
                Complex.conj_ofReal, inner_neg_right, Complex.ofReal_neg, mul_neg, neg_mul]
            rw [hst]
            exact Submodule.subset_span ⟨-v, rfl⟩
          · simp
          · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ _ hx }
    have hAS : A ≤ S := StarAlgebra.adjoin_le (fun _ hx => Submodule.subset_span hx)
    intro g hg
    have hgS : g ∈ Submodule.span ℂ (Set.range e) := hAS hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hgS
    · rintro _ ⟨v, rfl⟩; exact hgen v
    · simp [intK]
    · intro x y _ _ hx hy
      have hadd : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], intK μ (x + y) = intK μ x + intK μ y := by
        intro μ _
        unfold intK
        rw [← integral_add (hlin_int μ x) (hlin_int μ y)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs <;> simp
      rw [hadd μ₁, hadd μ₂, hx, hy]
    · intro c x _ hx
      have hsmul : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], intK μ (c • x) = c • intK μ x := by
        intro μ _
        unfold intK
        rw [← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs <;> simp
      rw [hsmul μ₁, hsmul μ₂, hx]
  have hint_eq_all : ∀ g : C(K, ℂ), intK μ₁ g = intK μ₂ g := by
    intro g
    have hg_cl : g ∈ closure (A : Set C(K, ℂ)) := by
      have : g ∈ A.topologicalClosure := by rw [hdense]; trivial
      exact this
    have hlip : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ] (f₁ f₂ : C(K, ℂ)),
        ‖intK μ f₁ - intK μ f₂‖ ≤ (μ Set.univ).toReal * ‖f₁ - f₂‖ := by
      intro μ _ f₁ f₂
      have hdiff : intK μ f₁ - intK μ f₂ =
          ∫ z : ℂ, (if h : z ∈ K then (f₁ - f₂) ⟨z, h⟩ else 0) ∂μ := by
        unfold intK
        rw [← integral_sub (hlin_int μ f₁) (hlin_int μ f₂)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs <;> simp
      rw [hdiff]
      calc ‖∫ z : ℂ, (if h : z ∈ K then (f₁ - f₂) ⟨z, h⟩ else 0) ∂μ‖
          ≤ ∫ _z : ℂ, ‖f₁ - f₂‖ ∂μ := by
            refine norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun z => ?_)
            split_ifs with hz
            · exact (f₁ - f₂).norm_coe_le_norm ⟨z, hz⟩
            · rw [norm_zero]; exact norm_nonneg _
        _ = (μ Set.univ).toReal * ‖f₁ - f₂‖ := by simp [Measure.real]
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    set C := (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal + 1
    have hC : 0 < C := by positivity
    rcases Metric.mem_closure_iff.mp hg_cl (ε / C) (by positivity) with ⟨h, hhA, hdist⟩
    rw [dist_eq_norm] at hdist
    have h1 := hlip μ₁ g h
    have h2 := hlip μ₂ h g
    have heq := hint_eq_on_A h hhA
    calc ‖intK μ₁ g - intK μ₂ g‖
        = ‖(intK μ₁ g - intK μ₁ h) + (intK μ₂ h - intK μ₂ g)‖ := by rw [heq]; ring_nf
      _ ≤ ‖intK μ₁ g - intK μ₁ h‖ + ‖intK μ₂ h - intK μ₂ g‖ := norm_add_le _ _
      _ ≤ (μ₁ Set.univ).toReal * ‖g - h‖ + (μ₂ Set.univ).toReal * ‖h - g‖ := add_le_add h1 h2
      _ = ((μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal) * ‖g - h‖ := by rw [norm_sub_rev h g]; ring
      _ ≤ C * (ε / C) := mul_le_mul (by linarith) hdist.le (norm_nonneg _) hC.le
      _ = ε := mul_div_cancel₀ ε hC.ne'
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  let g : C(K, ℂ) := ⟨fun z => (f (z : ℂ) : ℂ), Complex.continuous_ofReal.comp (f.continuous.comp continuous_subtype_val)⟩
  have hre : ∀ (μ : Measure ℂ) [IsFiniteMeasure μ], μ Kᶜ = 0 →
      (intK μ g).re = ∫ z : ℂ, f z ∂μ := by
    intro μ _ hK
    have hEq : intK μ g = ∫ z : ℂ, (f z : ℂ) ∂μ := by
      unfold intK
      refine integral_congr_ae ?_
      have hmem : ∀ᵐ z ∂μ, z ∈ K := by rwa [ae_iff]
      filter_upwards [hmem] with z hz
      simp [hz, g]
    rw [hEq]
    have hint : Integrable (fun z : ℂ => (f z : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    have := Complex.reCLM.integral_comp_comm hint
    simpa using this.symm
  rw [← hre μ₁ hK₁, ← hre μ₂ hK₂, hint_eq_all g]

/-- Strict positivity / definiteness of logarithmic energy: if two compactly supported
probability measures of finite energy satisfy `I(μ₁) + I(μ₂) = 2 I(μ₁, μ₂)`, then `μ₁ = μ₂`. -/
theorem eq_of_energy_diff_eq_zero
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {R : ℝ} (hsupp₁ : μ₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : μ₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin₁ : logEnergy μ₁ ≠ ⊤) (hfin₂ : logEnergy μ₂ ≠ ⊤)
    (hzero : (logEnergy μ₁).toReal + (logEnergy μ₂).toReal -
      2 * (mutualLogEnergy μ₁ μ₂).toReal = 0) :
    μ₁ = μ₂ := by
  have hmut_ne_top := (mutualLogEnergy_ne_top_and_le μ₁ μ₂ hsupp₁ hsupp₂ hfin₁ hfin₂).1
  have hlim₁ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₁.prod μ₁))
      atTop (𝓝 (logEnergy μ₁).toReal) :=
    tendsto_integral_frullaniKernel μ₁ μ₁ hsupp₁ hsupp₁ hfin₁
  have hlim₂ : Tendsto (fun n : ℕ => ∫ p : ℂ × ℂ, frullaniKernel ((n : ℝ) + 1) ‖p.1 - p.2‖ ∂(μ₂.prod μ₂))
      atTop (𝓝 (logEnergy μ₂).toReal) :=
    tendsto_integral_frullaniKernel μ₂ μ₂ hsupp₂ hsupp₂ hfin₂
  have hlim₁₂ := tendsto_integral_frullaniKernel μ₁ μ₂ hsupp₁ hsupp₂ hmut_ne_top
  have hlim_q : Tendsto (fun n : ℕ => ∫ s in Set.Ioc 0 ((n : ℝ) + 1), heatDiff μ₁ μ₂ s / (2 * s))
      atTop (𝓝 0) := by
    have hcomb := ((hlim₁.add hlim₂).sub (hlim₁₂.const_mul 2)).congr (fun (n : ℕ) =>
      frullani_quadratic_eq_integral_heatDiff μ₁ μ₂ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        hsupp₁ hsupp₂)
    rwa [hzero] at hcomb
  -- Helper: integrability of heatDiff / (2 s) on Ioc 0 M for any M > 0
  have hint_heat : ∀ M : ℝ, 0 < M →
      IntegrableOn (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) (Set.Ioc 0 M) volume := by
    intro M _
    let D : ℝ := 2 * max R 1
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * (D ^ 2 + 1)))
      ((((continuous_heatDiff μ₁ μ₂).div (by fun_prop) (fun s hs => by linarith [Set.mem_Ioi.mp hs])).mono
        Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpair_bd : ∀ (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
        ν₁ (closedBall (0 : ℂ) R)ᶜ = 0 → ν₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
        |((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s)| ≤
          (D ^ 2 + 1) / 2 := by
      intro ν₁ ν₂ _ _ hs₁ hs₂
      have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hs₁ hs₂
      have hrew : ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(ν₁.prod ν₂)) - Real.exp (-s)) / (2 * s) =
          ∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂) := by
        rw [integral_div, integral_sub]
        · simp only [integral_const, probReal_univ, one_smul]
        · refine Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop : Continuous fun p : ℂ × ℂ => Real.exp (-s * ‖p.1 - p.2‖ ^ 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) (sq_nonneg _))
        · exact integrable_const _
      rw [hrew, ← Real.norm_eq_abs]
      calc ‖∫ p : ℂ × ℂ, (Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s) ∂(ν₁.prod ν₂)‖
          ≤ ∫ _p : ℂ × ℂ, (D ^ 2 + 1) / 2 ∂(ν₁.prod ν₂) := by
            refine norm_integral_le_of_norm_le (integrable_const _) ?_
            filter_upwards [hae] with p hp
            calc ‖(Real.exp (-s * ‖p.1 - p.2‖ ^ 2) - Real.exp (-s)) / (2 * s)‖
                ≤ |‖p.1 - p.2‖ ^ 2 - 1| / 2 := frullaniIntegrand_norm_le hs.1
              _ ≤ (‖p.1 - p.2‖ ^ 2 + 1) / 2 := by
                  gcongr; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
              _ ≤ (D ^ 2 + 1) / 2 := by gcongr
        _ = (D ^ 2 + 1) / 2 := by simp
    rw [Real.norm_eq_abs]
    have hrew : heatDiff μ₁ μ₂ s / (2 * s) =
        ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s) +
        ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s) -
        2 * (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂)) - Real.exp (-s)) / (2 * s)) := by
      unfold heatDiff; ring
    rw [hrew]
    have b1 := hpair_bd μ₁ μ₁ hsupp₁ hsupp₁
    have b2 := hpair_bd μ₂ μ₂ hsupp₂ hsupp₂
    have b3 := hpair_bd μ₁ μ₂ hsupp₁ hsupp₂
    have htri := abs_sub_le
      (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s) +
       ((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s))
      0
      (2 * (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂)) - Real.exp (-s)) / (2 * s)))
    have htri2 := abs_add_le
      (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₁)) - Real.exp (-s)) / (2 * s))
      (((∫ p : ℂ × ℂ, Real.exp (-s * ‖p.1 - p.2‖ ^ 2) ∂(μ₂.prod μ₂)) - Real.exp (-s)) / (2 * s))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  have hzero_int : ∫ s in Set.Ioc (0 : ℝ) 2, heatDiff μ₁ μ₂ s / (2 * s) = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun s hs =>
      div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1]))
    refine ge_of_tendsto hlim_q ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    refine setIntegral_mono_set (hint_heat ((n : ℝ) + 1) (by positivity)) ?_
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hle))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1])
  have h1 : heatDiff μ₁ μ₂ 1 = 0 := by
    have hsub : Set.Ioc (1 / 2 : ℝ) 2 ⊆ Set.Ioc (0 : ℝ) 2 := Set.Ioc_subset_Ioc_left (by norm_num)
    have hcont_ivl : ContinuousOn (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) (Set.Icc (1 / 2 : ℝ) 2) :=
      ((continuous_heatDiff μ₁ μ₂).div (by fun_prop) (fun s hs => by linarith [Set.mem_Ioi.mp hs])).mono
        (fun s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hs.1)
    have hint_sub : IntegrableOn (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) (Set.Ioc (1 / 2 : ℝ) 2) volume :=
      hcont_ivl.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hzero_sub : ∫ s in Set.Ioc (1 / 2 : ℝ) 2, heatDiff μ₁ μ₂ s / (2 * s) = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun s hs =>
        div_nonneg (heatDiff_nonneg μ₁ μ₂ (lt_trans (by norm_num) hs.1)) (by linarith [hs.1]))
      rw [← hzero_int]
      refine setIntegral_mono_set (hint_heat 2 (by norm_num)) ?_ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact div_nonneg (heatDiff_nonneg μ₁ μ₂ hs.1) (by linarith [hs.1])
    by_contra hne
    have hpos : 0 < heatDiff μ₁ μ₂ 1 / (2 * 1) :=
      div_pos (lt_of_le_of_ne (heatDiff_nonneg μ₁ μ₂ zero_lt_one) (Ne.symm hne)) (by norm_num)
    have hcont1 : ContinuousAt (fun s : ℝ => heatDiff μ₁ μ₂ s / (2 * s)) 1 :=
      hcont_ivl.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rcases Metric.continuousAt_iff.mp hcont1 (heatDiff μ₁ μ₂ 1 / 4) (by linarith) with ⟨δ, hδ, hball⟩
    set ε := min (δ / 2) (1 / 4 : ℝ)
    have hε : 0 < ε := lt_min (by positivity) (by norm_num)
    have hIoc_sub : Set.Ioc (1 - ε) (1 + ε) ⊆ Set.Ioc (1 / 2 : ℝ) 2 := fun s hs => by
      have : ε ≤ 1 / 4 := min_le_right _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hpos_int : 0 < ∫ s in Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ s / (2 * s) := by
      have hge : ∀ s ∈ Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ 1 / 4 ≤ heatDiff μ₁ μ₂ s / (2 * s) := by
        intro s hs
        have hdist : dist s 1 < δ := by
          rw [Real.dist_eq, abs_lt]
          have : ε ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
        have := hball hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_sub.mono_set hIoc_sub) measurableSet_Ioc hge
      have hconst : ∫ _s in Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ 1 / 4 =
          (2 * ε) * (heatDiff μ₁ μ₂ 1 / 4) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          show 1 + ε - (1 - ε) = 2 * ε by ring,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ε), smul_eq_mul]
      rw [hconst] at hmono
      have : 0 < (2 * ε) * (heatDiff μ₁ μ₂ 1 / 4) := by nlinarith
      linarith
    have hle_zero : ∫ s in Set.Ioc (1 - ε) (1 + ε), heatDiff μ₁ μ₂ s / (2 * s) ≤ 0 := by
      rw [← hzero_sub]
      refine setIntegral_mono_set hint_sub ?_ (Filter.Eventually.of_forall hIoc_sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact div_nonneg (heatDiff_nonneg μ₁ μ₂ (lt_trans (by norm_num) hs.1)) (by linarith [hs.1])
    linarith
  rw [heatDiff_eq_fourier μ₁ μ₂ zero_lt_one] at h1
  have hint_zero : ∫ v : ℂ, Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) *
      ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with hpi | h
    · exfalso; exact inv_ne_zero (by positivity) hpi
    · exact h
  have hcf_eq : ∀ v : ℂ, charFun μ₁ v = charFun μ₂ v := by
    have hcont : Continuous (fun v : ℂ =>
        Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2) :=
      (by fun_prop : Continuous fun v : ℂ => Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2)).mul
        ((continuous_norm.comp ((continuous_charFun μ₁).sub (continuous_charFun μ₂))).pow 2)
    have hint_v : Integrable (fun v : ℂ =>
        Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2) volume := by
      have hgauss : Integrable (fun v : ℂ => Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2)) volume :=
        integrable_rexp_neg_mul_sq_norm_complex (by positivity)
      refine Integrable.mono' (hgauss.const_mul 4) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have h1 : ‖charFun μ₁ v‖ ≤ 1 := by
        calc ‖charFun μ₁ v‖ ≤ ∫ _z : ℂ, (1 : ℝ) ∂μ₁ :=
              norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall fun z => by
                rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
          _ = 1 := by simp
      have h2 : ‖charFun μ₂ v‖ ≤ 1 := by
        calc ‖charFun μ₂ v‖ ≤ ∫ _z : ℂ, (1 : ℝ) ∂μ₂ :=
              norm_integral_le_of_norm_le (integrable_const 1) (Filter.Eventually.of_forall fun z => by
                rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
          _ = 1 := by simp
      have h3 : ‖charFun μ₁ v - charFun μ₂ v‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hsq : ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (charFun μ₁ v - charFun μ₂ v)]
      calc Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2
          ≤ Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) * 4 :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = 4 * Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) := mul_comm _ _
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun v => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hint_v).mp hint_zero
    have hall : ∀ v : ℂ, Real.exp (-(4 * 1)⁻¹ * ‖v‖ ^ 2) *
        ‖charFun μ₁ v - charFun μ₂ v‖ ^ 2 = 0 :=
      fun v => (hcont.ae_eq_iff_eq volume continuous_const).mp hae |> fun h => congr_fun h v
    intro v
    have hv := hall v
    rcases mul_eq_zero.mp hv with hexp | hsq
    · exact absurd hexp (Real.exp_pos _).ne'
    · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
      exact hsq
  exact measure_eq_of_charFun_eq μ₁ μ₂ hsupp₁ hsupp₂ hcf_eq

end Jsp0863
