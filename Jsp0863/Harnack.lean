import Jsp0863.Frostman
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Harmonic Functions from Circle MVP and Harnack Domination at Infinity

Proves two self-contained complex-analytic results:
1. `harmonicOnNhd_of_continuousOn_circleMVP`: a continuous real-valued function on an
   open set `U ⊆ ℂ` satisfying the local circle mean value property is harmonic (`HarmonicOnNhd`).
2. `harnack_at_infinity_of_circleMVP`: a nonnegative continuous function `u` on `{w | r < ‖w‖}`
   satisfying the circle MVP and tending to `L` as `‖w‖ → ∞` satisfies
   `u w ≤ ((‖w‖ + r) / (‖w‖ - r)) * L` for all `‖w‖ > r`.
-/

open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real Complex InnerProductSpace

namespace Jsp0863

/-! ## Section 1: Poisson kernel approximate identity and Dirichlet problem on a disk -/

/-- The Poisson integral of `u` on `ball c R` equals `u` continuously on `sphere c R`. -/
private lemma poissonKernel_pos {c w z : ℂ} {R : ℝ} (hw : w ∈ ball c R) (hz : z ∈ sphere c R) :
    0 < poissonKernel c w z := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hz_norm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hw_norm : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  rw [poissonKernel_def]
  have hnum : 0 < ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 := by
    rw [hz_norm]; nlinarith [norm_nonneg (w - c)]
  have hden : 0 < ‖(z - c) - (w - c)‖ ^ 2 := by
    have hne : (z - c) - (w - c) ≠ 0 := by
      intro h0
      have : z - c = w - c := sub_eq_zero.mp h0
      rw [this] at hz_norm; linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact div_pos hnum hden

private lemma circleAverage_const_mul' (a : ℝ) (f : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ => a * f z) c R = a * circleAverage f c R := by
  simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

private lemma circleAverage_mul_const' (f : ℂ → ℝ) (a : ℝ) (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ => f z * a) c R = circleAverage f c R * a := by
  simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_mul_const]
  ring

/-- The circle average of `poissonKernel c w` on `sphere c R` equals `1` for `w ∈ ball c R`. -/
private lemma circleAverage_poissonKernel_eq_one {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    circleAverage (poissonKernel c w) c R = 1 := by
  have hconst : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball c R) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have h := hconst.circleAverage_poissonKernel_smul hw
  have hre : Complex.reCLM (circleAverage (poissonKernel c w • fun _ : ℂ => (1 : ℂ)) c R) = 1 :=
    (congr_arg Complex.re h).trans Complex.one_re
  have hci : CircleIntegrable (poissonKernel c w • fun _ : ℂ => (1 : ℂ)) c R := by
    have hR : 0 < R := pos_of_mem_ball hw
    refine ContinuousOn.circleIntegrable hR.le ?_
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    have hcont := continuousOn_herglotzRieszKernel_sphere hw
    rw [abs_of_pos hR] at hcont
    exact (Complex.continuous_re.comp_continuousOn hcont).smul continuousOn_const
  rw [← Complex.reCLM.circleAverage_comp_comm hci] at hre
  simpa [Function.comp_def] using hre

/-- Poisson integral on `ball c R` is harmonic on `ball c R`. -/
private lemma harmonicOnNhd_poissonIntegral {c : ℂ} {R : ℝ} (hR : 0 < R)
    {u : ℂ → ℝ} (hu : ContinuousOn u (sphere c R)) :
    HarmonicOnNhd (fun w : ℂ => circleAverage (poissonKernel c w • u) c R) (ball c R) := by
  -- Shift to ball 0 R so we can apply Mathlib's `analyticOnNhd_circleAverage_herglotzRieszKernel_smul`!
  let u₀ : ℂ → ℝ := fun ζ => u (ζ + c)
  have hu₀_cont : ContinuousOn u₀ (sphere 0 R) :=
    hu.comp (continuous_id.add continuous_const).continuousOn
      (fun ζ hζ => by simpa [Metric.mem_sphere, dist_eq_norm] using hζ)
  have hu₀_ci : CircleIntegrable u₀ 0 R := hu₀_cont.circleIntegrable hR.le
  have hu₀_ciC : CircleIntegrable (fun ζ : ℂ => (u₀ ζ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hu₀_ci ⊢
    exact Complex.ofRealCLM.integrable_comp hu₀_ci
  let F : ℂ → ℂ := fun ζ => circleAverage (fun z : ℂ => herglotzRieszKernel 0 ζ z • (u₀ z : ℂ)) 0 R
  have hF_an : AnalyticOnNhd ℂ F (ball 0 R) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hu₀_ciC
  have hF_eq : ∀ w ∈ ball c R,
      circleAverage (poissonKernel c w • u) c R = (F (w - c)).re := by
    intro w hw
    have hw₀ : w - c ∈ ball 0 R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [re_circleAverage_herglotzRieszKernel_smul hu₀_ci hw₀]
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    rw [← circleAverage_map_add_const (f := (Complex.re ∘ herglotzRieszKernel c w) • u)]
    refine circleAverage_congr_sphere fun ζ _ => ?_
    change (herglotzRieszKernel c w (ζ + c)).re * u (ζ + c) =
      (herglotzRieszKernel 0 (w - c) ζ).re * u (ζ + c)
    congr 2
    simp [herglotzRieszKernel]
  intro w hw
  have hsub_an : AnalyticAt ℂ (fun x : ℂ => x - c) w := analyticAt_id.sub analyticAt_const
  have hF_pt : AnalyticAt ℂ F ((fun x : ℂ => x - c) w) :=
    hF_an (w - c) (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have hF_shift : AnalyticAt ℂ (fun x : ℂ => F (x - c)) w :=
    AnalyticAt.comp (g := F) (f := fun x : ℂ => x - c) hF_pt hsub_an
  have hharm : HarmonicAt (fun x : ℂ => (F (x - c)).re) w := hF_shift.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mpr hharm
  filter_upwards [isOpen_ball.mem_nhds hw] with x hx
  exact hF_eq x hx

/-- Boundary convergence of the Poisson integral at every point `z₀ ∈ sphere c R`. -/
private lemma tendsto_poissonIntegral_boundary {c z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {u : ℂ → ℝ} (hu : ContinuousOn u (sphere c R)) (hz₀ : z₀ ∈ sphere c R) :
    Tendsto (fun w : ℂ => circleAverage (poissonKernel c w • u) c R)
      (𝓝[ball c R] z₀) (𝓝 (u z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hu
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (u z₀)) (hM z₀ hz₀)
  rcases Metric.continuousWithinAt_iff.mp (hu z₀ hz₀) (ε / 2) (by positivity) with ⟨δ, hδ, hδ_ball⟩
  -- Pick η > 0 small so for w ∈ ball c R ∩ ball z₀ η and z ∈ sphere c R with dist z z₀ ≥ δ:
  -- poissonKernel c w z * (2 * M + 1) < ε / 2
  have hdenom_pos : 0 < (δ / 2) ^ 2 := by positivity
  set K_bd := 2 * R * (2 * M + 1) / (δ / 2) ^ 2
  set η := min (δ / 2) ((ε / 2) / (K_bd + 1))
  have hη : 0 < η := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hmem : ball z₀ η ∩ ball c R ∈ 𝓝[ball c R] z₀ :=
    Set.inter_comm (ball c R) (ball z₀ η) ▸
      inter_mem_nhdsWithin (ball c R) (isOpen_ball.mem_nhds (mem_ball_self hη))
  filter_upwards [hmem] with w ⟨hw_z₀, hw_ball⟩
  have hP_cont : ContinuousOn (poissonKernel c w) (sphere c R) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    have hcont := continuousOn_herglotzRieszKernel_sphere hw_ball
    rw [abs_of_pos hR] at hcont
    exact Complex.continuous_re.comp_continuousOn hcont
  have hci_Pu : CircleIntegrable (poissonKernel c w • u) c R := (hP_cont.smul hu).circleIntegrable hR.le
  have hci_P : CircleIntegrable (poissonKernel c w) c R := hP_cont.circleIntegrable hR.le
  have hdiff_eq : circleAverage (poissonKernel c w • u) c R - u z₀ =
      circleAverage (fun z : ℂ => poissonKernel c w z * (u z - u z₀)) c R := by
    have h1 : u z₀ = circleAverage (fun z : ℂ => poissonKernel c w z * u z₀) c R := by
      have := circleAverage_mul_const' (poissonKernel c w) (u z₀) c R
      rw [circleAverage_poissonKernel_eq_one hw_ball, one_mul] at this
      exact this.symm
    have hci_Pu0 : CircleIntegrable (fun z : ℂ => poissonKernel c w z * u z₀) c R :=
      (hP_cont.mul continuousOn_const).circleIntegrable hR.le
    conv_lhs => rw [h1, ← circleAverage_fun_sub hci_Pu hci_Pu0]
    refine circleAverage_congr_sphere fun z _ => ?_
    change poissonKernel c w z * u z - poissonKernel c w z * u z₀ = poissonKernel c w z * (u z - u z₀)
    ring
  rw [Real.dist_eq, hdiff_eq]
  have hbound : ∀ z ∈ sphere c R,
      |poissonKernel c w z * (u z - u z₀)| ≤
        poissonKernel c w z * (ε / 2) + (ε / 2) * (K_bd / (K_bd + 1)) := by
    intro z hz
    have hP_pos := poissonKernel_pos hw_ball hz
    rw [abs_mul, abs_of_pos hP_pos]
    by_cases hnear : dist z z₀ < δ
    · have h1 : |u z - u z₀| < ε / 2 := by simpa [Real.dist_eq] using hδ_ball hz hnear
      have h2 : poissonKernel c w z * |u z - u z₀| ≤ poissonKernel c w z * (ε / 2) :=
        mul_le_mul_of_nonneg_left h1.le hP_pos.le
      linarith [show 0 ≤ (ε / 2) * (K_bd / (K_bd + 1)) by positivity]
    · push Not at hnear
      have hzw : δ / 2 ≤ ‖z - w‖ := by
        have h1 : dist z z₀ ≤ dist z w + dist w z₀ := dist_triangle z w z₀
        have h2 : dist w z₀ < δ / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hw_z₀) (min_le_left _ _)
        rw [dist_eq_norm, dist_eq_norm] at h1
        rw [dist_eq_norm] at hnear
        linarith
      have hR_sub : ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 ≤ 2 * R * η := by
        have hz_norm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hw_norm : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
        have hz₀_norm : ‖z₀ - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz₀
        have hdiff_r : R - ‖w - c‖ ≤ η := by
          have h1 : ‖z₀ - c‖ - ‖w - c‖ ≤ ‖(z₀ - c) - (w - c)‖ := norm_sub_norm_le _ _
          have h2 : (z₀ - c) - (w - c) = z₀ - w := by ring
          rw [hz₀_norm, h2, norm_sub_rev z₀ w] at h1
          have h3 : ‖w - z₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw_z₀
          linarith
        rw [hz_norm]
        nlinarith [norm_nonneg (w - c)]
      have hP_le : poissonKernel c w z ≤ (2 * R * η) / (δ / 2) ^ 2 := by
        rw [poissonKernel_def]
        have hsub_eq : (z - c) - (w - c) = z - w := by ring
        rw [hsub_eq]
        exact div_le_div₀ (by positivity) hR_sub hdenom_pos (sq_le_sq' (by linarith [norm_nonneg (z - w)]) hzw)
      have hu_diff : |u z - u z₀| ≤ 2 * M + 1 := by
        have h1 : |u z| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz
        have h2 : |u z₀| ≤ M := by simpa [Real.norm_eq_abs] using hM z₀ hz₀
        exact (abs_sub _ _).trans (by linarith)
      have hprod : poissonKernel c w z * |u z - u z₀| ≤ K_bd * η := by
        calc poissonKernel c w z * |u z - u z₀|
            ≤ ((2 * R * η) / (δ / 2) ^ 2) * (2 * M + 1) :=
              mul_le_mul hP_le hu_diff (abs_nonneg _) (by positivity)
          _ = K_bd * η := by dsimp [K_bd]; ring
      have hKη : K_bd * η ≤ (ε / 2) * (K_bd / (K_bd + 1)) := by
        calc K_bd * η ≤ K_bd * ((ε / 2) / (K_bd + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = (ε / 2) * (K_bd / (K_bd + 1)) := by ring
      linarith [mul_nonneg hP_pos.le (by positivity : 0 ≤ ε / 2)]
  -- Integrate the bound over sphere c R
  have habs_le : |circleAverage (fun z : ℂ => poissonKernel c w z * (u z - u z₀)) c R| ≤
      circleAverage (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R := by
    rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    gcongr
    exact intervalIntegral.abs_integral_le_integral_abs (by positivity)
  have havg_le : circleAverage (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R ≤
      (ε / 2) + (ε / 2) * (K_bd / (K_bd + 1)) := by
    have hci1 : CircleIntegrable (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R :=
      ((hP_cont.mul (hu.sub continuousOn_const)).abs).circleIntegrable hR.le
    have hci2 : CircleIntegrable (fun z : ℂ => poissonKernel c w z * (ε / 2) +
        (ε / 2) * (K_bd / (K_bd + 1))) c R :=
      ((hP_cont.mul continuousOn_const).add continuousOn_const).circleIntegrable hR.le
    have hmono : circleAverage (fun z : ℂ => |poissonKernel c w z * (u z - u z₀)|) c R ≤
        circleAverage (fun z : ℂ => poissonKernel c w z * (ε / 2) + (ε / 2) * (K_bd / (K_bd + 1))) c R := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
      gcongr
      refine intervalIntegral.integral_mono_on (by positivity) hci1 hci2 fun θ _ => ?_
      exact hbound (circleMap c R θ) (circleMap_mem_sphere c hR.le θ)
    have hci_Pe : CircleIntegrable (fun z : ℂ => poissonKernel c w z * (ε / 2)) c R :=
      (hP_cont.mul continuousOn_const).circleIntegrable hR.le
    rw [circleAverage_fun_add hci_Pe (continuousOn_const.circleIntegrable hR.le),
      circleAverage_mul_const', circleAverage_poissonKernel_eq_one hw_ball, one_mul,
      circleAverage_const] at hmono
    exact hmono
  have hlt1 : K_bd / (K_bd + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith

/-- Minimum principle on a closed disk for a continuous function satisfying the circle MVP on the open ball. -/
private lemma min_principle_closedBall_circleMVP {c : ℂ} {R : ℝ} (hR : 0 < R)
    {d : ℂ → ℝ} (hd_cont : ContinuousOn d (closedBall c R))
    (hd_mvp : ∀ w ∈ ball c R, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ ball c R ∧ circleAverage d w ρ = d w)
    {m : ℝ} (hsph : ∀ z ∈ sphere c R, m ≤ d z) :
    ∀ w ∈ closedBall c R, m ≤ d w := by
  obtain ⟨w_min, hw_min_cb, hmin⟩ :=
    (isCompact_closedBall c R).exists_isMinOn (nonempty_closedBall.mpr hR.le) hd_cont
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨w₁, hw₁_cb, hw₁_lt⟩
  have hmin_lt : d w_min < m := lt_of_le_of_lt (hmin hw₁_cb) hw₁_lt
  have hw_min_ball : w_min ∈ ball c R := by
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hw_min_cb) with heq | hlt
    · exfalso; linarith [hsph w_min (Metric.mem_sphere.mpr heq)]
    · exact Metric.mem_ball.mpr hlt
  have hconst := strong_min_principle_circleMVP isOpen_ball
    ((convex_ball c R).isConnected ⟨c, mem_ball_self hR⟩)
    (hd_cont.mono ball_subset_closedBall) hd_mvp
    (fun w hw => hmin (ball_subset_closedBall hw)) hw_min_ball rfl
  -- Approach a boundary point z₀ = c + R ∈ sphere c R along the segment from c to c + R
  set z₀ : ℂ := c + (R : ℂ)
  have hz₀_sph : z₀ ∈ sphere c R := by
    simp [z₀, abs_of_pos hR]
  have hz₀_cb : z₀ ∈ closedBall c R := sphere_subset_closedBall hz₀_sph
  have hseq : Tendsto (fun n : ℕ => c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ)) atTop (𝓝 z₀) := by
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * R) atTop (𝓝 ((1 - 0) * R)) := by
      refine (tendsto_const_nhds.sub ?_).mul_const R
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [sub_zero, one_mul] at h1
    exact tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
  have hmem_ball : ∀ n : ℕ, c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ) ∈ ball c R := fun n => by
    have hpos : 0 < (1 - 1 / ((n : ℝ) + 2)) * R := by
      have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hlt : (1 - 1 / ((n : ℝ) + 2)) * R < R := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
    exact hlt
  have hlim_d : Tendsto (fun n : ℕ => d (c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ))) atTop (𝓝 (d z₀)) :=
    (hd_cont z₀ hz₀_cb).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hseq (Filter.Eventually.of_forall fun n => ball_subset_closedBall (hmem_ball n)))
  have hlim_const : Tendsto (fun n : ℕ => d (c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ))) atTop (𝓝 (d w_min)) := by
    have heq : (fun n : ℕ => d (c + (((1 - 1 / ((n : ℝ) + 2)) * R : ℝ) : ℂ))) = fun _ => d w_min := by
      ext n; exact hconst _ (hmem_ball n)
    rw [heq]; exact tendsto_const_nhds
  have hdz₀ : d z₀ = d w_min := tendsto_nhds_unique hlim_d hlim_const
  linarith [hsph z₀ hz₀_sph]

/-- **Continuous + local circle MVP implies harmonic (`HarmonicOnNhd`)**. -/
theorem harmonicOnNhd_of_continuousOn_circleMVP {U : Set ℂ} (hU : IsOpen U)
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u U)
    (hMVP : ∀ w ∈ U, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ U ∧ circleAverage u w ρ = u w) :
    HarmonicOnNhd u U := by
  intro c hc
  rcases Metric.isOpen_iff.mp hU c hc with ⟨r, hr, hball⟩
  set R := r / 2
  have hR : 0 < R := by positivity
  have hcb_sub : closedBall c R ⊆ U := (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  let P : ℂ → ℝ := fun w => if w ∈ ball c R then circleAverage (poissonKernel c w • u) c R else u w
  have hP_harm : HarmonicOnNhd P (ball c R) := by
    have h1 := harmonicOnNhd_poissonIntegral hR (hu_cont.mono (sphere_subset_closedBall.trans hcb_sub))
    intro w hw
    refine (harmonicAt_congr_nhds ?_).mpr (h1 w hw)
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp only [P, hz, ↓reduceIte]
  have hP_cont : ContinuousOn P (closedBall c R) := by
    intro w hw
    by_cases hwb : w ∈ ball c R
    · exact ((hP_harm w hwb).1.continuousAt).continuousWithinAt
    · have hws : w ∈ sphere c R := by
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball, not_lt] at hwb
        exact Metric.mem_sphere.mpr (le_antisymm hw hwb)
      have hPw : P w = u w := by simp only [P, hwb, ↓reduceIte]
      rw [ContinuousWithinAt, hPw, Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp (tendsto_poissonIntegral_boundary hR
        (hu_cont.mono (sphere_subset_closedBall.trans hcb_sub)) hws) ε hε
      have h2 := Metric.tendsto_nhds.mp ((hu_cont w (hcb_sub hw)).tendsto) ε hε
      rcases mem_nhdsWithin_iff.mp h1 with ⟨δ₁, hδ₁, hsub₁⟩
      rcases mem_nhdsWithin_iff.mp h2 with ⟨δ₂, hδ₂, hsub₂⟩
      refine mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ⟨hz_b, hz_cb⟩ => ?_⟩
      change dist (P z) (u w) < ε
      by_cases hzb : z ∈ ball c R
      · have hPz : P z = circleAverage (poissonKernel c z • u) c R := by simp only [P, hzb, ↓reduceIte]
        rw [hPz]
        exact hsub₁ ⟨ball_subset_ball (min_le_left _ _) hz_b, hzb⟩
      · have hPz : P z = u z := by simp only [P, hzb, ↓reduceIte]
        rw [hPz]
        exact hsub₂ ⟨ball_subset_ball (min_le_right _ _) hz_b, hcb_sub hz_cb⟩
  -- Compare d := u - P on closedBall c R: continuous, vanishes on sphere c R, satisfies circle MVP on ball c R!
  have hd_mvp : ∀ (s : ℝ) (w : ℂ), w ∈ ball c R → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      closedBall w ρ ⊆ ball c R ∧
        circleAverage (fun z => s * (u z - P z)) w ρ = s * (u w - P w) := by
    intro s w hw
    rcases hMVP w (hcb_sub (ball_subset_closedBall hw)) with ⟨ρ₁, hρ₁, h1⟩
    rcases Metric.isOpen_iff.mp isOpen_ball w hw with ⟨ρ₂, hρ₂, h2⟩
    refine ⟨min ρ₁ (ρ₂ / 2), lt_min hρ₁ (by positivity), fun ρ hρ => ?_⟩
    have hcb : closedBall w ρ ⊆ ball c R :=
      (closedBall_subset_ball (lt_of_lt_of_le hρ.2 ((min_le_right _ _).trans (by linarith)))).trans h2
    refine ⟨hcb, ?_⟩
    have hcu : CircleIntegrable u w ρ :=
      (hu_cont.mono (sphere_subset_closedBall.trans (hcb.trans (ball_subset_closedBall.trans hcb_sub)))).circleIntegrable hρ.1.le
    have hcP : CircleIntegrable P w ρ :=
      (hP_cont.mono (sphere_subset_closedBall.trans (hcb.trans ball_subset_closedBall))).circleIntegrable hρ.1.le
    have hP_ca : circleAverage P w ρ = P w := by
      have hcb_abs : closedBall w |ρ| ⊆ ball c R := by rwa [abs_of_pos hρ.1]
      exact (hP_harm.mono hcb_abs).circleAverage_eq
    have hu_ca : circleAverage u w ρ = u w := (h1 ρ ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_left _ _)⟩).2
    rw [circleAverage_const_mul', circleAverage_fun_sub hcu hcP, hu_ca, hP_ca]
  have hge0 := min_principle_closedBall_circleMVP (d := fun z => (1 : ℝ) * (u z - P z)) (m := 0) hR
    (continuousOn_const.mul ((hu_cont.mono hcb_sub).sub hP_cont))
    (fun w hw => hd_mvp 1 w hw)
    (fun z hz => by
      have hnb : z ∉ ball c R := by
        rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball]; linarith
      simp only [P, hnb, ↓reduceIte, sub_self, mul_zero, le_rfl])
  have hle0 := min_principle_closedBall_circleMVP (d := fun z => (-1 : ℝ) * (u z - P z)) (m := 0) hR
    (continuousOn_const.mul ((hu_cont.mono hcb_sub).sub hP_cont))
    (fun w hw => hd_mvp (-1) w hw)
    (fun z hz => by
      have hnb : z ∉ ball c R := by
        rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball]; linarith
      simp only [P, hnb, ↓reduceIte, sub_self, mul_zero, le_rfl])
  have heq : ∀ w ∈ ball c R, u w = P w := fun w hw => by
    have h1 := hge0 w (ball_subset_closedBall hw)
    have h2 := hle0 w (ball_subset_closedBall hw)
    linarith
  refine (harmonicAt_congr_nhds ?_).mpr (hP_harm c (mem_ball_self hR))
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw
  exact heq w hw

/-! ## Section 2: Removable singularity at `0` and Harnack domination at infinity -/

/-- **Harnack Domination at Infinity**: if `u : ℂ → ℝ` is continuous and nonnegative on
`{w | r < ‖w‖}` (`r > 0`), satisfies the circle MVP on `{w | r < ‖w‖}`, and tends to `L` as
`‖w‖ → ∞`, then for every `w : ℂ` with `r < ‖w‖`,
`u w ≤ ((‖w‖ + r) / (‖w‖ - r)) * L`. -/
theorem harnack_at_infinity_of_circleMVP {r L : ℝ} (hr : 0 < r)
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u {w : ℂ | r < ‖w‖})
    (hu_nn : ∀ w : ℂ, r < ‖w‖ → 0 ≤ u w)
    (hu_mvp : ∀ w : ℂ, r < ‖w‖ → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      (∀ z ∈ closedBall w ρ, r < ‖z‖) ∧ circleAverage u w ρ = u w)
    (hu_lim : ∀ ε > 0, ∃ M : ℝ, ∀ w : ℂ, M < ‖w‖ → |u w - L| < ε)
    {w : ℂ} (hw : r < ‖w‖) :
    u w ≤ ((‖w‖ + r) / (‖w‖ - r)) * L := by
  have hU_open : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hu_harm : HarmonicOnNhd u {z : ℂ | r < ‖z‖} :=
    harmonicOnNhd_of_continuousOn_circleMVP hU_open hu_cont hu_mvp
  -- Pull back to the punctured unit disk via ζ ↦ r / ζ
  let v : ℂ → ℝ := fun ζ => if ζ = 0 then L else u ((r : ℂ) / ζ)
  have hv_nn : ∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ v ζ := by
    intro ζ hζ
    dsimp [v]
    split_ifs with h0
    · -- L ≥ 0 since u ≥ 0 for large ‖w‖
      by_contra hneg
      push Not at hneg
      obtain ⟨M, hM⟩ := hu_lim (-L / 2) (by linarith)
      set w' : ℂ := ((max (max M r) 0 + 1 : ℝ) : ℂ)
      have hw'_pos : 0 < max (max M r) 0 + 1 := by linarith [le_max_right (max M r) 0]
      have hw'_norm : ‖w'‖ = max (max M r) 0 + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw'_pos]
      have hw'_r : r < ‖w'‖ := by
        rw [hw'_norm]
        have : r ≤ max (max M r) 0 := (le_max_right M r).trans (le_max_left _ _)
        linarith
      have hw'_M : M < ‖w'‖ := by
        rw [hw'_norm]
        have : M ≤ max (max M r) 0 := (le_max_left M r).trans (le_max_left _ _)
        linarith
      have h1 := (abs_lt.mp (hM w' hw'_M)).2
      have h2 := hu_nn w' hw'_r
      linarith
    · have hζ_lt : ‖ζ‖ < 1 := by simpa using hζ
      have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
      have hgt : r < ‖(r : ℂ) / ζ‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ_pos]
        nlinarith
      exact hu_nn _ hgt
  have hv_cont : ContinuousOn v (ball (0 : ℂ) 1) := by
    intro ζ₀ hζ₀
    by_cases h0 : ζ₀ = 0
    · subst h0
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := hu_lim ε hε
      set δ := min (1 : ℝ) (r / (max M r + 1))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr (by linarith [le_max_right M r]))
      refine mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun ζ ⟨hζ_δ, _⟩ => ?_⟩
      change dist (v ζ) (v 0) < ε
      simp only [v, ↓reduceIte]
      split_ifs with hζ0
      · simp [hε]
      · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have hζ_norm_δ : ‖ζ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hζ_δ
        have hζ_lt : ‖ζ‖ < r / (max M r + 1) := lt_of_lt_of_le hζ_norm_δ (min_le_right _ _)
        have hM_lt : M < ‖(r : ℂ) / ζ‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ_pos]
          have h1 : ‖ζ‖ * (max M r + 1) < r := (lt_div_iff₀ (by linarith [le_max_right M r])).mp hζ_lt
          nlinarith [le_max_left M r]
        simpa [Real.dist_eq] using hM _ hM_lt
    · have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr h0
      have hζ₀_lt : ‖ζ₀‖ < 1 := by simpa using hζ₀
      have hgt : r < ‖(r : ℂ) / ζ₀‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ₀_pos]
        nlinarith
      have hcont_div : ContinuousAt (fun ζ : ℂ => (r : ℂ) / ζ) ζ₀ :=
        continuousAt_const.div continuousAt_id h0
      have hcomp : ContinuousAt (fun ζ : ℂ => u ((r : ℂ) / ζ)) ζ₀ :=
        (hu_cont.continuousAt (hU_open.mem_nhds hgt)).comp hcont_div
      have hev : v =ᶠ[𝓝 ζ₀] (fun ζ : ℂ => u ((r : ℂ) / ζ)) := by
        filter_upwards [isOpen_ne.mem_nhds h0] with ζ hζ
        simp [v, hζ]
      exact (hcomp.congr hev.symm).continuousWithinAt
  -- v is harmonic on ball 0 1 \ {0} (pullback of harmonic u by holomorphic ζ ↦ r / ζ)
  have hv_harm : HarmonicOnNhd v (ball (0 : ℂ) 1 \ {0}) := by
    intro ζ₀ ⟨hζ₀_ball, hζ₀_ne⟩
    have h0 : ζ₀ ≠ 0 := by simpa using hζ₀_ne
    have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr h0
    have hζ₀_lt : ‖ζ₀‖ < 1 := by simpa using hζ₀_ball
    set w₀ : ℂ := (r : ℂ) / ζ₀
    have hw₀_gt : r < ‖w₀‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, lt_div_iff₀ hζ₀_pos]
      nlinarith
    rcases Metric.isOpen_iff.mp hU_open w₀ hw₀_gt with ⟨ρ, hρ, hball_w₀⟩
    obtain ⟨F, hF_an, hF_re⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu_harm.mono hball_w₀)
    have hdiv_an : AnalyticAt ℂ (fun ζ : ℂ => (r : ℂ) / ζ) ζ₀ :=
      analyticAt_const.div analyticAt_id h0
    have hF_w₀ : AnalyticAt ℂ F ((r : ℂ) / ζ₀) := hF_an w₀ (mem_ball_self hρ)
    have hcomp_an : AnalyticAt ℂ (fun ζ : ℂ => F ((r : ℂ) / ζ)) ζ₀ :=
      hF_w₀.comp hdiv_an
    have hharm_re : HarmonicAt (fun ζ : ℂ => (F ((r : ℂ) / ζ)).re) ζ₀ := hcomp_an.harmonicAt_re
    refine (harmonicAt_congr_nhds ?_).mpr hharm_re
    have hpre : (fun ζ : ℂ => (r : ℂ) / ζ) ⁻¹' ball w₀ ρ ∈ 𝓝 ζ₀ :=
      hdiv_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ))
    filter_upwards [isOpen_ne.mem_nhds h0, hpre] with ζ hζ hζ_pre
    simp only [v, hζ, ↓reduceIte]
    exact (hF_re hζ_pre).symm
  -- Removable singularity at 0: for every ρ₀ ∈ (‖r / w‖, 1), v equals its Poisson integral on ball 0 ρ₀!
  set ζ_w : ℂ := (r : ℂ) / w
  have hw_pos : 0 < ‖w‖ := lt_trans hr hw
  have hζw_norm : ‖ζ_w‖ = r / ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hζw_lt1 : ‖ζ_w‖ < 1 := by rw [hζw_norm, div_lt_one hw_pos]; exact hw
  have hbound_ρ₀ : ∀ ρ₀ : ℝ, ‖ζ_w‖ < ρ₀ → ρ₀ < 1 →
      v ζ_w ≤ ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * L := by
    intro ρ₀ hρ₀_gt hρ₀_lt
    have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_lt (norm_nonneg _) hρ₀_gt
    have hcb_sub : closedBall (0 : ℂ) ρ₀ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hρ₀_lt
    let P : ℂ → ℝ := fun ζ => if ζ ∈ ball 0 ρ₀ then circleAverage (poissonKernel 0 ζ • v) 0 ρ₀ else v ζ
    have hv_sph : ContinuousOn v (sphere 0 ρ₀) := hv_cont.mono (sphere_subset_closedBall.trans hcb_sub)
    have hP_harm : HarmonicOnNhd P (ball 0 ρ₀) := by
      have h1 := harmonicOnNhd_poissonIntegral hρ₀_pos hv_sph
      intro ζ hζ
      refine (harmonicAt_congr_nhds ?_).mpr (h1 ζ hζ)
      filter_upwards [isOpen_ball.mem_nhds hζ] with x hx
      simp only [P, hx, ↓reduceIte]
    have hP_cont : ContinuousOn P (closedBall 0 ρ₀) := by
      intro ζ hζ
      by_cases hζb : ζ ∈ ball 0 ρ₀
      · exact ((hP_harm ζ hζb).1.continuousAt).continuousWithinAt
      · have hζs : ζ ∈ sphere 0 ρ₀ := by
          rw [Metric.mem_closedBall] at hζ; rw [Metric.mem_ball, not_lt] at hζb
          exact Metric.mem_sphere.mpr (le_antisymm hζ hζb)
        have hPζ : P ζ = v ζ := by simp only [P, hζb, ↓reduceIte]
        rw [ContinuousWithinAt, hPζ, Metric.tendsto_nhds]
        intro ε hε
        have h1 := Metric.tendsto_nhds.mp (tendsto_poissonIntegral_boundary hρ₀_pos hv_sph hζs) ε hε
        have h2 := Metric.tendsto_nhds.mp ((hv_cont ζ (hcb_sub hζ)).tendsto) ε hε
        rcases mem_nhdsWithin_iff.mp h1 with ⟨δ₁, hδ₁, hsub₁⟩
        rcases mem_nhdsWithin_iff.mp h2 with ⟨δ₂, hδ₂, hsub₂⟩
        refine mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hx_b, hx_cb⟩ => ?_⟩
        change dist (P x) (v ζ) < ε
        by_cases hxb : x ∈ ball 0 ρ₀
        · have hPx : P x = circleAverage (poissonKernel 0 x • v) 0 ρ₀ := by simp only [P, hxb, ↓reduceIte]
          rw [hPx]; exact hsub₁ ⟨ball_subset_ball (min_le_left _ _) hx_b, hxb⟩
        · have hPx : P x = v x := by simp only [P, hxb, ↓reduceIte]
          rw [hPx]; exact hsub₂ ⟨ball_subset_ball (min_le_right _ _) hx_b, hcb_sub hx_cb⟩
    -- Prove v = P on ball 0 ρ₀ via the ε * log (ρ₀ / ‖ζ‖) barrier!
    have hv_eq_P : ∀ ζ ∈ ball (0 : ℂ) ρ₀, v ζ = P ζ := by
      have hge_barrier : ∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ ζ ∈ ball (0 : ℂ) ρ₀ \ {0},
          0 ≤ s * (v ζ - P ζ) := by
        intro s _ ζ₀ ⟨hζ₀_ball, hζ₀_ne⟩
        have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr (by simpa using hζ₀_ne)
        have hζ₀_lt : ‖ζ₀‖ < ρ₀ := by simpa using hζ₀_ball
        refine le_of_forall_pos_le_add fun ε hε => ?_
        -- Barrier g(ζ) = s * (v ζ - P ζ) + c * log (ρ₀ / ‖ζ‖) with c > 0 small
        have hlog_pos : 0 < Real.log (ρ₀ / ‖ζ₀‖) := Real.log_pos ((one_lt_div hζ₀_pos).mpr hζ₀_lt)
        set c := ε / Real.log (ρ₀ / ‖ζ₀‖)
        have hc_pos : 0 < c := div_pos hε hlog_pos
        let g : ℂ → ℝ := fun ζ => s * (v ζ - P ζ) + c * Real.log (ρ₀ / ‖ζ‖)
        obtain ⟨B_d, hBd⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
          ((continuousOn_const (c := s)).mul ((hv_cont.mono hcb_sub).sub hP_cont))
        -- Choose δ > 0 small so δ < ‖ζ₀‖ and g(ζ) ≥ 0 on sphere 0 δ
        set δ := min (‖ζ₀‖ / 2) (ρ₀ * Real.exp (-(|B_d| + 1) / c))
        have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
        have hδ_lt : δ < ‖ζ₀‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ_lt_ρ₀ : δ < ρ₀ := lt_trans hδ_lt hζ₀_lt
        let Ann : Set ℂ := closedBall 0 ρ₀ \ ball 0 δ
        have hAnn_comp : IsCompact Ann := (isCompact_closedBall 0 ρ₀).diff isOpen_ball
        have hAnn_ne : Ann.Nonempty := ⟨ζ₀, ball_subset_closedBall hζ₀_ball, by
          simp [Metric.mem_ball]; linarith⟩
        have hg_cont : ContinuousOn g Ann := by
          have hlog_cont : ContinuousOn (fun ζ : ℂ => Real.log (ρ₀ / ‖ζ‖)) Ann := by
            intro ζ hζ
            have hζ_ge : δ ≤ ‖ζ‖ := by simpa [Ann, Metric.mem_ball] using hζ.2
            have hne : ρ₀ / ‖ζ‖ ≠ 0 := div_ne_zero hρ₀_pos.ne' (by linarith)
            have hdiv_cont : ContinuousAt (fun x : ℂ => ρ₀ / ‖x‖) ζ :=
              continuousAt_const.div continuous_norm.continuousAt (by linarith)
            exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ρ₀ / ‖x‖)
              (Real.continuousAt_log hne) hdiv_cont).continuousWithinAt
          exact (continuousOn_const.mul ((hv_cont.mono (Set.sdiff_subset.trans hcb_sub)).sub
            (hP_cont.mono Set.sdiff_subset))).add (continuousOn_const.mul hlog_cont)
        obtain ⟨ζ_min, hζ_min_Ann, hmin⟩ := hAnn_comp.exists_isMinOn hAnn_ne hg_cont
        -- On boundary of Ann (sphere 0 ρ₀ ∪ sphere 0 δ), g ≥ 0
        have hg_bdry : ∀ ζ ∈ Ann, (‖ζ‖ = ρ₀ ∨ ‖ζ‖ = δ) → 0 ≤ g ζ := by
          intro ζ hζ hbd
          rcases hbd with hρ | hδ_eq
          · have hnb : ζ ∉ ball 0 ρ₀ := by simp [Metric.mem_ball, hρ]
            have hPζ : P ζ = v ζ := by simp only [P, hnb, ↓reduceIte]
            simp [g, hPζ, hρ, div_self hρ₀_pos.ne']
          · have h1 : -|B_d| ≤ s * (v ζ - P ζ) := by
              have hb := hBd ζ hζ.1
              rw [Real.norm_eq_abs] at hb
              dsimp only [Pi.mul_apply, Pi.sub_apply] at hb
              linarith [neg_abs_le (s * (v ζ - P ζ)), le_abs_self B_d]
            have h2 : |B_d| + 1 ≤ c * Real.log (ρ₀ / ‖ζ‖) := by
              have hle : ‖ζ‖ ≤ ρ₀ * Real.exp (-(|B_d| + 1) / c) := hδ_eq ▸ min_le_right _ _
              have hdiv : Real.exp ((|B_d| + 1) / c) ≤ ρ₀ / ‖ζ‖ := by
                rw [le_div_iff₀ (by linarith : 0 < ‖ζ‖)]
                have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos ((|B_d| + 1) / c)).le
                have hexp : Real.exp ((|B_d| + 1) / c) * (ρ₀ * Real.exp (-(|B_d| + 1) / c)) = ρ₀ := by
                  rw [mul_left_comm, ← Real.exp_add, show (|B_d| + 1) / c + -(|B_d| + 1) / c = 0 by ring,
                    Real.exp_zero, mul_one]
                linarith
              have hlog := Real.log_le_log (Real.exp_pos _) hdiv
              rw [Real.log_exp] at hlog
              have hmul := mul_le_mul_of_nonneg_left hlog hc_pos.le
              rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul
            dsimp [g]; linarith
        -- Show 0 ≤ g ζ_min (cannot attain strictly negative minimum in interior of Ann by strong min principle!)
        have hg_min_nn : 0 ≤ g ζ_min := by
          by_contra hneg
          push Not at hneg
          have hnot_bd : ¬(‖ζ_min‖ = ρ₀ ∨ ‖ζ_min‖ = δ) := fun h => by linarith [hg_bdry ζ_min hζ_min_Ann h]
          have hnorm_lt : ‖ζ_min‖ < ρ₀ := lt_of_le_of_ne (by simpa using hζ_min_Ann.1) (fun h => hnot_bd (Or.inl h))
          have hnorm_gt : δ < ‖ζ_min‖ := lt_of_le_of_ne (by simpa [Metric.mem_ball] using hζ_min_Ann.2)
            (fun h => hnot_bd (Or.inr h.symm))
          -- g is harmonic on the open annulus U_ann = {ζ | δ < ‖ζ‖ ∧ ‖ζ‖ < ρ₀}
          let U_ann : Set ℂ := {ζ : ℂ | δ < ‖ζ‖ ∧ ‖ζ‖ < ρ₀}
          have hU_open : IsOpen U_ann :=
            (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
          have hg_harm : HarmonicOnNhd g U_ann := by
            intro ζ ⟨hζ_gt, hζ_lt⟩
            have hζ_ne0 : ζ ≠ 0 := norm_pos_iff.mp (lt_trans hδ_pos hζ_gt)
            have h1 : HarmonicAt v ζ := hv_harm ζ ⟨ball_subset_ball hρ₀_lt.le (by simpa using hζ_lt), by simpa using hζ_ne0⟩
            have h2 : HarmonicAt P ζ := hP_harm ζ (by simpa using hζ_lt)
            have h3 : HarmonicAt (fun x : ℂ => Real.log ‖x‖) ζ := analyticAt_id.harmonicAt_log_norm hζ_ne0
            have h4 : HarmonicAt (fun x : ℂ => c * Real.log ρ₀ - c * Real.log ‖x‖) ζ :=
              (harmonicAt_const (c * Real.log ρ₀)).sub (h3.const_smul (c := c))
            have h5 : HarmonicAt (fun x : ℂ => s * (v x - P x) + (c * Real.log ρ₀ - c * Real.log ‖x‖)) ζ :=
              ((h1.sub h2).const_smul (c := s)).add h4
            refine (harmonicAt_congr_nhds ?_).mpr h5
            filter_upwards [isOpen_ne.mem_nhds hζ_ne0] with x hx
            dsimp [g]
            rw [Real.log_div hρ₀_pos.ne' (norm_pos_iff.mpr hx).ne']; ring
          -- Open ball inside U_ann around ζ_min? Even better, U_ann is connected? Wait: just use ball ζ_min r₁ ⊆ U_ann
          -- and strong_min_principle on connected component W of U_ann containing ζ_min!
          let W := connectedComponentIn U_ann ζ_min
          have hW_sub : W ⊆ U_ann := connectedComponentIn_subset U_ann ζ_min
          have hW_open : IsOpen W := hU_open.connectedComponentIn
          have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr ⟨hnorm_gt, hnorm_lt⟩
          have hW_mvp : ∀ x ∈ W, ∃ r₀ > 0, ∀ r₁ ∈ Set.Ioo 0 r₀,
              closedBall x r₁ ⊆ W ∧ circleAverage g x r₁ = g x := by
            intro x hx
            rcases Metric.isOpen_iff.mp hW_open x hx with ⟨r₀, hr₀, hbx⟩
            refine ⟨r₀, hr₀, fun r₁ hr₁ => ?_⟩
            have hcb : closedBall x r₁ ⊆ W := (closedBall_subset_ball hr₁.2).trans hbx
            have hcb_abs : closedBall x |r₁| ⊆ U_ann := by
              rw [abs_of_pos hr₁.1]; exact hcb.trans hW_sub
            exact ⟨hcb, (hg_harm.mono hcb_abs).circleAverage_eq⟩
          have hW_const := strong_min_principle_circleMVP hW_open hW_conn
            (hg_cont.mono (hW_sub.trans fun x hx => ⟨by simp [hx.2.le], by simp [Metric.mem_ball]; linarith [hx.1]⟩))
            hW_mvp (fun x hx => hmin ⟨by simp [(hW_sub hx).2.le], by simp [Metric.mem_ball]; linarith [(hW_sub hx).1]⟩)
            (mem_connectedComponentIn ⟨hnorm_gt, hnorm_lt⟩) rfl
          -- Approach the boundary of W along a ray from 0 through ζ_min:
          have hfr_ne : (frontier W).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have hclopen : IsClopen W := ⟨by rw [← frontier_subset_iff_isClosed, hemp]; exact empty_subset _, hW_open⟩
            have hW_univ : W = Set.univ :=
              isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨ζ_min, mem_connectedComponentIn ⟨hnorm_gt, hnorm_lt⟩⟩)
            have h0_mem : (0 : ℂ) ∈ W := by rw [hW_univ]; trivial
            have := (hW_sub h0_mem).1
            rw [norm_zero] at this; linarith
          rcases hfr_ne with ⟨a, ha_cl, ha_not_int⟩
          have ha_not_W : a ∉ W := by rwa [hW_open.interior_eq] at ha_not_int
          have ha_Ann : a ∈ Ann := by
            have hW_sub_Ann : W ⊆ Ann := hW_sub.trans fun x hx => ⟨by simp [hx.2.le], by simp [Metric.mem_ball]; linarith [hx.1]⟩
            exact hAnn_comp.isClosed.closure_subset_iff.mpr hW_sub_Ann ha_cl
          have ha_not_U : a ∉ U_ann := by
            intro haU
            rcases Metric.isOpen_iff.mp hU_open a haU with ⟨r₁, hr₁, hba⟩
            rcases Metric.mem_closure_iff.mp ha_cl r₁ hr₁ with ⟨x, hxW, hax⟩
            have hsub := ((convex_ball a r₁).isConnected ⟨a, mem_ball_self hr₁⟩).isPreconnected.subset_connectedComponentIn
              (by simpa [Metric.mem_ball, dist_comm] using hax) hba
            rw [← connectedComponentIn_eq hxW] at hsub
            exact ha_not_W (hsub (mem_ball_self hr₁))
          have ha_bd : ‖a‖ = ρ₀ ∨ ‖a‖ = δ := by
            have h1 : ‖a‖ ≤ ρ₀ := by simpa using ha_Ann.1
            have h2 : δ ≤ ‖a‖ := by simpa [Metric.mem_ball] using ha_Ann.2
            by_contra hneither
            push Not at hneither
            exact ha_not_U ⟨lt_of_le_of_ne h2 (Ne.symm hneither.2), lt_of_le_of_ne h1 hneither.1⟩
          -- By continuity of g on Ann, g a = g ζ_min < 0, contradicting hg_bdry!
          have hga : g a = g ζ_min := by
            have hW_sub_Ann : W ⊆ Ann := hW_sub.trans fun x hx => ⟨by simp [hx.2.le], by simp [Metric.mem_ball]; linarith [hx.1]⟩
            have h1 : a ∈ closure {x ∈ Ann | g x = g ζ_min} :=
              closure_mono (s := W) (t := {x ∈ Ann | g x = g ζ_min})
                (fun x hx => ⟨hW_sub_Ann hx, hW_const x hx⟩) ha_cl
            have hclosed : IsClosed {x ∈ Ann | g x = g ζ_min} := by
              have hcont_sub := continuousOn_iff_continuous_domRestrict.mp hg_cont
              have hcl_pre : IsClosed ((Ann.domRestrict g) ⁻¹' {g ζ_min}) :=
                isClosed_singleton.preimage hcont_sub
              rw [isClosed_induced_iff] at hcl_pre
              rcases hcl_pre with ⟨C, hC_cl, hC_eq⟩
              have heq : {x ∈ Ann | g x = g ζ_min} = Ann ∩ C := by
                ext x
                constructor
                · rintro ⟨hxA, hxg⟩
                  have : (⟨x, hxA⟩ : Ann) ∈ (Ann.domRestrict g) ⁻¹' {g ζ_min} := hxg
                  rw [← hC_eq] at this
                  exact ⟨hxA, this⟩
                · rintro ⟨hxA, hxC⟩
                  have : (⟨x, hxA⟩ : Ann) ∈ ((↑) : Ann → ℂ) ⁻¹' C := hxC
                  rw [hC_eq] at this
                  exact ⟨hxA, this⟩
              rw [heq]
              exact hAnn_comp.isClosed.inter hC_cl
            exact (hclosed.closure_eq ▸ h1).2
          linarith [hg_bdry a ha_Ann ha_bd]
        have hle_ζ₀ : g ζ_min ≤ g ζ₀ := hmin ⟨ball_subset_closedBall hζ₀_ball, by simp [Metric.mem_ball]; linarith⟩
        have hc_eq : c * Real.log (ρ₀ / ‖ζ₀‖) = ε := div_mul_cancel₀ ε hlog_pos.ne'
        dsimp [g] at hle_ζ₀
        linarith
      intro ζ hζ
      by_cases h0 : ζ = 0
      · subst h0
        -- Continuity at 0 from punctured ball!
        have hseq : Tendsto (fun n : ℕ => ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ρ₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          rw [← Complex.ofReal_zero]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        have hmem_punc : ∀ n : ℕ, ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ₀ \ {0} := fun n => by
          have hpos : 0 < ρ₀ / ((n : ℝ) + 2) := by positivity
          have hlt : ρ₀ / ((n : ℝ) + 2) < ρ₀ := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          refine ⟨by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
            exact hlt, ?_⟩
          intro h0'
          have : ρ₀ / ((n : ℝ) + 2) = 0 := Complex.ofReal_eq_zero.mp h0'
          linarith
        have hv_lim := (hv_cont 0 (hcb_sub (mem_closedBall_self hρ₀_pos.le))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Filter.Eventually.of_forall fun n => hcb_sub (ball_subset_closedBall (hmem_punc n).1)))
        have hP_lim := (hP_cont 0 (mem_closedBall_self hρ₀_pos.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Filter.Eventually.of_forall fun n => ball_subset_closedBall (hmem_punc n).1))
        have heq_n : ∀ n : ℕ, v ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ) = P ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ) := fun n => by
          have h1 := hge_barrier 1 (Or.inl rfl) _ (hmem_punc n)
          have h2 := hge_barrier (-1) (Or.inr rfl) _ (hmem_punc n)
          linarith
        have hv_lim' : Tendsto (fun n : ℕ => P ((ρ₀ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (v 0)) :=
          hv_lim.congr heq_n
        exact tendsto_nhds_unique hv_lim' hP_lim
      · have h1 := hge_barrier 1 (Or.inl rfl) ζ ⟨hζ, by simpa using h0⟩
        have h2 := hge_barrier (-1) (Or.inr rfl) ζ ⟨hζ, by simpa using h0⟩
        linarith
    -- Now read off the Harnack bound at ζ_w from the Poisson integral formula!
    have hζw_ball : ζ_w ∈ ball (0 : ℂ) ρ₀ := by simpa using hρ₀_gt
    have hv_ζw : v ζ_w = circleAverage (poissonKernel 0 ζ_w • v) 0 ρ₀ := by
      have := hv_eq_P ζ_w hζw_ball
      simpa only [P, hζw_ball, ↓reduceIte] using this
    have hv_0 : L = circleAverage v 0 ρ₀ := by
      have h0_eq := hv_eq_P 0 (mem_ball_self hρ₀_pos)
      have hP0 : P 0 = circleAverage (poissonKernel 0 0 • v) 0 ρ₀ := by
        simp only [P, mem_ball_self hρ₀_pos, ↓reduceIte]
      rw [hP0] at h0_eq
      have hv0 : v 0 = L := by simp [v]
      rw [hv0] at h0_eq
      rw [h0_eq]
      refine circleAverage_congr_sphere fun z hz => ?_
      have hz_ne : z ≠ 0 := by
        intro h0; rw [h0, Metric.mem_sphere, dist_zero_left, norm_zero, abs_of_pos hρ₀_pos] at hz; linarith
      simp [poissonKernel_def, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne))]
    rw [hv_ζw, hv_0]
    have hP_cont_w : ContinuousOn (poissonKernel 0 ζ_w) (sphere 0 ρ₀) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      have hcont := continuousOn_herglotzRieszKernel_sphere hζw_ball
      rw [abs_of_pos hρ₀_pos] at hcont
      exact Complex.continuous_re.comp_continuousOn hcont
    have hci_lhs : CircleIntegrable (poissonKernel 0 ζ_w • v) 0 ρ₀ :=
      (hP_cont_w.smul hv_sph).circleIntegrable hρ₀_pos.le
    have hci_rhs : CircleIntegrable (fun z : ℂ => ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * v z) 0 ρ₀ :=
      (continuousOn_const.mul hv_sph).circleIntegrable hρ₀_pos.le
    have hmono : circleAverage (poissonKernel 0 ζ_w • v) 0 ρ₀ ≤
        circleAverage (fun z : ℂ => ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * v z) 0 ρ₀ := by
      rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine intervalIntegral.integral_mono_on (by positivity) hci_lhs hci_rhs fun θ _ => ?_
      have hz_sph : circleMap 0 ρ₀ θ ∈ sphere (0 : ℂ) ρ₀ := circleMap_mem_sphere 0 hρ₀_pos.le θ
      have hkernel := re_herglotzRieszKernel_le hz_sph hζw_ball
      have hkeq : poissonKernel 0 ζ_w (circleMap 0 ρ₀ θ) =
          ((circleMap 0 ρ₀ θ - 0 + (ζ_w - 0)) / ((circleMap 0 ρ₀ θ - 0) - (ζ_w - 0))).re := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]; rfl
      change poissonKernel 0 ζ_w (circleMap 0 ρ₀ θ) * v (circleMap 0 ρ₀ θ) ≤
        ((ρ₀ + ‖ζ_w‖) / (ρ₀ - ‖ζ_w‖)) * v (circleMap 0 ρ₀ θ)
      rw [hkeq]
      have hv_ge : 0 ≤ v (circleMap 0 ρ₀ θ) := hv_nn _ (hcb_sub (sphere_subset_closedBall hz_sph))
      simpa using mul_le_mul_of_nonneg_right hkernel hv_ge
    rwa [circleAverage_const_mul'] at hmono
  -- Let ρ₀ → 1⁻!
  have hv_ζw_eq : v ζ_w = u w := by
    have hζw_ne : ζ_w ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (norm_pos_iff.mp hw_pos)
    have hinv : (r : ℂ) / ζ_w = w := by dsimp [ζ_w]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne', norm_pos_iff.mp hw_pos]
    simp [v, hζw_ne, hinv]
  have hfinal : v ζ_w ≤ ((1 + ‖ζ_w‖) / (1 - ‖ζ_w‖)) * L := by
    have hlim : Tendsto (fun n : ℕ =>
        (((1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) + ‖ζ_w‖) /
          ((1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) - ‖ζ_w‖)) * L)
        atTop (𝓝 (((1 + ‖ζ_w‖) / (1 - ‖ζ_w‖)) * L)) := by
      have hρ : Tendsto (fun n : ℕ => 1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      exact ((hρ.add tendsto_const_nhds).div (hρ.sub tendsto_const_nhds) (by linarith)).mul_const L
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    have h1 : 0 < 1 - ‖ζ_w‖ := sub_pos.mpr hζw_lt1
    have h2 : (1 - ‖ζ_w‖) / ((n : ℝ) + 2) < 1 - ‖ζ_w‖ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h3 : 0 < (1 - ‖ζ_w‖) / ((n : ℝ) + 2) := by positivity
    exact hbound_ρ₀ (1 - (1 - ‖ζ_w‖) / ((n : ℝ) + 2)) (by linarith) (by linarith)
  rw [hv_ζw_eq, hζw_norm] at hfinal
  have hrew : (1 + r / ‖w‖) / (1 - r / ‖w‖) = (‖w‖ + r) / (‖w‖ - r) := by
    have hsub_ne : ‖w‖ - r ≠ 0 := by linarith
    field_simp [hw_pos.ne', hsub_ne]
  rwa [hrew] at hfinal

end Jsp0863
