import Jsp0863.Defs
import Jsp0863.EnergyPositivity
import Jsp0863.Discretization
import Jsp0863.Corridor
import Jsp0863.PotentialTheory
import Jsp0863.Frostman
import Jsp0863.Balayage
import Jsp0863.Realization

/-!
# Resolution of Erdős Problem #1040 (JSP-000863)

Combines all components of Ioannis Tzachristas (2026, arXiv:2609.06050v1) to resolve
Erdős Problem #1040 (Erdős–Herzog–Piranian 1958) completely and unconditionally:

1. **Proposition 7.1** (`infLemniscateArea_eq_zero_of_one_lt_logCap`):
   For every compact `K ⊂ ℂ` with `logCap K > 1`, `infLemniscateArea K = 0`.
2. **Theorem 1.1** (`infLemniscateArea_eq_zero_of_logCap_eq_one`):
   For every compact `K ⊂ ℂ` with `logCap K = 1`, `infLemniscateArea K = 0`.
3. **Corollary 7.3** (`erdos_1040_vanishing`):
   For every closed infinite `F ⊂ ℂ` with `transfiniteDiam F ≥ 1`, `infLemniscateArea F = 0`.
4. **Disproof of Question 1** (`erdos_1040_not_determined_by_transfiniteDiam`):
   There exist compact infinite sets `F₁, F₂ ⊂ ℂ` with equal transfinite diameter
   (`transfiniteDiam F₁ = transfiniteDiam F₂ = 0`) and strictly different infimal lemniscate areas
   (`infLemniscateArea F₁ ≠ infLemniscateArea F₂`).
-/

open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Proposition 7.1: Supercritical capacity (`logCap K > 1`) -/

/-- **Proposition 7.1** of Tzachristas (2026):
For any compact `K ⊂ ℂ` with `1 < logCap K`, `infLemniscateArea K = 0`. -/
theorem infLemniscateArea_eq_zero_of_one_lt_logCap {K : Set ℂ} (hK : IsCompact K)
    (h1 : 1 < logCap K) :
    infLemniscateArea K = 0 := by
  have hcap : 0 < logCap K := lt_trans zero_lt_one h1
  have hne : K.Nonempty := ((logCap_pos_iff hK).mp hcap).1
  let μ := equilibMeasure hK hne
  have hle := infLemniscateArea_le_volume_sublevel hK hne μ
  have hemp : {z : ℂ | logPotential (toComplexMeasure μ) z ≤ 0} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hlog_pos : 0 < Real.log (logCap K) := Real.log_pos h1
    exact lt_of_lt_of_le hlog_pos (frostman_ge_everywhere hK hcap z).2.2
  rw [hemp, measure_empty] at hle
  exact le_antisymm hle bot_le

/-! ## Theorem 1.1: Critical capacity (`logCap K = 1`) -/

/-- **Theorem 1.1** of Tzachristas (2026):
For any compact `K ⊂ ℂ` with `logCap K = 1`, `infLemniscateArea K = 0`. -/
theorem infLemniscateArea_eq_zero_of_logCap_eq_one {K : Set ℂ} (hK : IsCompact K)
    (h1 : logCap K = 1) :
    infLemniscateArea K = 0 := by
  have hcap : 0 < logCap K := by rw [h1]; exact zero_lt_one
  have hne : K.Nonempty := ((logCap_pos_iff hK).mp hcap).1
  let H := polyHull K
  have hH : IsCompact H := isCompact_polyHull hK
  have hHne : H.Nonempty := hne.mono (subset_polyHull K)
  have hpoly := equilibMeasure_polyHull_eq hK hcap
  have hcapH : logCap H = 1 := by rw [hpoly.2.2.2.1, h1]
  have hcapH_pos : 0 < logCap H := by rw [hcapH]; exact zero_lt_one
  let μH := equilibMeasure hH hHne
  let μK := equilibMeasure hK hne
  have hμ_eq : toComplexMeasure μH = toComplexMeasure μK := hpoly.2.2.2.2
  have hHc_eq : Hᶜ = extDomain K := compl_compl (extDomain K)
  -- Split on whether volume H = 0 or 0 < volume H!
  by_cases hvol0 : volume H = 0
  · have hle := infLemniscateArea_le_volume_sublevel hK hne μK
    have hsub : {z : ℂ | logPotential (toComplexMeasure μK) z ≤ 0} ⊆ H := by
      intro z hz
      by_contra hnotH
      have hz_ext : z ∈ extDomain K := by rwa [← hHc_eq]
      have hgt : 0 < logPotential (toComplexMeasure μK) z :=
        (show (0 : ℝ) = Real.log (logCap K) by rw [h1, Real.log_one]).trans_lt
          (frostman_gt_on_extDomain hK hcap hz_ext)
      have hz' : logPotential (toComplexMeasure μK) z ≤ 0 := hz
      linarith
    exact le_antisymm (hle.trans ((measure_mono hsub).trans (by rw [hvol0]))) bot_le
  · have hvol_pos : 0 < volume H := pos_iff_ne_zero.mpr hvol0
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    -- Step 1: Apply Lemma 3.1 (Corridor polynomial) on H with η = ε / 3!
    have hfull : IsConnected Hᶜ := by rw [hHc_eq]; exact isConnected_extDomain hK.isBounded
    obtain ⟨E, P, hE_comp, hE_sub, _, hHE_vol, hP_int, hP_small⟩ :=
      exists_corridor_poly hH hfull hvol_pos μH (η := (ε : ℝ) / 3) (by positivity)
    -- Step 2: Apply Lemma 4.1 (Balayage perturbation realization) to P!
    obtain ⟨C, hC_nn, hpert⟩ := exists_realizing_perturbation hK hcap P hP_int
    -- Step 3: Fix an enclosing ball B outside which EVERY probability measure on K has U > 0!
    rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R_K, hKR⟩
    set R_B := max R_K 0 + 1
    let B : Set ℂ := closedBall (0 : ℂ) R_B
    have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
    -- Step 4: Choose a sequence t_n → 0⁺ with t_n * (C + 1) < 1 and corresponding measures ρ_n on K!
    let t_seq : ℕ → ℝ := fun n => (2 * (C + 1) * ((n : ℝ) + 2))⁻¹
    have ht_pos : ∀ n : ℕ, 0 < t_seq n := fun n => by dsimp [t_seq]; positivity
    have ht_lt : ∀ n : ℕ, t_seq n * (C + 1) < 1 := fun n => by
      dsimp [t_seq]
      have hden : 0 < 2 * (C + 1) * ((n : ℝ) + 2) := by positivity
      rw [inv_mul_eq_div, div_lt_one hden]
      nlinarith
    have hρ_ex : ∀ n : ℕ, ∃ ρ : ProbabilityMeasure K,
        (∀ᵐ z ∂(volume.restrict H),
          logPotential (toComplexMeasure ρ) z =
            logPotential (toComplexMeasure μH) z + t_seq n * (1 - P.eval z).re) ∧
        (∀ w ∈ Hᶜ,
          |logPotential (toComplexMeasure ρ) w - logPotential (toComplexMeasure μH) w| ≤
            t_seq n * (2 * C) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂(toComplexMeasure μH)) :=
      fun n => hpert (t_seq n) (ht_pos n) (ht_lt n)
    choose ρ_seq hρ_H hρ_ext using hρ_ex
    -- Step 5: Show volume (Hᶜ ∩ B ∩ {w | logPotential (ρ_seq n) w ≤ 0}) → 0 as n → ∞ by DCT!
    let ΩB : Set ℂ := Hᶜ ∩ B
    have hΩB_meas : MeasurableSet ΩB := hH.isClosed.isOpen_compl.measurableSet.inter measurableSet_closedBall
    have hΩB_fin : volume ΩB < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hB_fin
    have hmeas_Uρ : ∀ n : ℕ, Measurable (logPotential (toComplexMeasure (ρ_seq n))) := fun n =>
      ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).stronglyMeasurable.integral_prod_right').measurable
    have hbad_meas : ∀ n : ℕ, MeasurableSet {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} :=
      fun n => measurableSet_le (hmeas_Uρ n) measurable_const
    let ind_n : ℕ → ℂ → ℝ := fun n => ({w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}).indicator (fun _ => 1)
    have hpt_lim : ∀ w ∈ ΩB, Tendsto (fun n : ℕ => ind_n n w) atTop (𝓝 0) := by
      intro w hw
      have hw_ext : w ∈ extDomain K := by rw [← hHc_eq]; exact hw.1
      have hUμ_pos : 0 < logPotential (toComplexMeasure μH) w := by
        rw [hμ_eq]
        exact (show (0 : ℝ) = Real.log (logCap K) by rw [h1, Real.log_one]).trans_lt
          (frostman_gt_on_extDomain hK hcap hw_ext)
      have ht_tend0 : Tendsto t_seq atTop (𝓝 0) := by
        dsimp [t_seq]
        have hmul : Tendsto (fun n : ℕ => (2 * (C + 1)) * ((n : ℝ) + 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
        exact tendsto_inv_atTop_zero.comp hmul
      set M_w := (2 * C) * ∫ s : ℂ, |Real.log ‖w - s‖| ∂(toComplexMeasure μH)
      have hM_nn : 0 ≤ M_w := mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
      have herr_tend0 : Tendsto (fun n : ℕ => t_seq n * M_w) atTop (𝓝 0) := by
        simpa using ht_tend0.mul_const M_w
      rcases ((tendsto_order.mp herr_tend0).2 (logPotential (toComplexMeasure μH) w / 2)
        (by positivity)).exists_forall_of_atTop with ⟨N, hN⟩
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hdiff := hρ_ext n w hw.1
      have hlt := hN n hn
      have hpos_n : 0 < logPotential (toComplexMeasure (ρ_seq n)) w := by
        have h1' : |logPotential (toComplexMeasure (ρ_seq n)) w - logPotential (toComplexMeasure μH) w| ≤
            t_seq n * M_w := by dsimp [M_w]; linarith
        have h2' := (abs_le.mp h1').1
        linarith
      dsimp [ind_n]
      exact Set.indicator_of_notMem (show w ∉ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} from not_le.mpr hpos_n) _
    have hint_lim : Tendsto (fun n : ℕ => ∫ w in ΩB, ind_n n w ∂volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ∫ w in ΩB, ind_n n w ∂volume) atTop
          (𝓝 (∫ _w in ΩB, (0 : ℝ) ∂volume)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => (measurable_const.indicator (hbad_meas n)).aestronglyMeasurable)
          (integrableOn_const (hs := hΩB_fin.ne))
          (fun n => Filter.Eventually.of_forall fun w => by
            dsimp [ind_n]
            by_cases hmem : w ∈ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}
            · rw [Set.indicator_of_mem hmem]; norm_num
            · rw [Set.indicator_of_notMem hmem]; norm_num)
          ((ae_restrict_mem hΩB_meas).mono hpt_lim)
      simpa using h1
    rcases ((tendsto_order.mp hint_lim).2 ((ε : ℝ) / 3) (by positivity)).exists with ⟨n, hn⟩
    have hΩB_vol : volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) <
        ENNReal.ofReal ((ε : ℝ) / 3) := by
      have heq_int : ∫ w in ΩB, ind_n n w ∂volume =
          (volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0})).toReal := by
        dsimp [ind_n]
        rw [integral_indicator (hbad_meas n), Measure.restrict_restrict (hbad_meas n),
          setIntegral_const, Measure.real, smul_eq_mul, mul_one, Set.inter_comm]
      rw [heq_int] at hn
      have hfin_int : volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hΩB_fin).ne
      rw [← ENNReal.ofReal_toReal hfin_int]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hn
    -- Step 6: On E, logPotential (ρ_seq n) > 0 volume-a.e.!
    have hE_null : volume (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) = 0 := by
      have hae_E : ∀ᵐ z ∂(volume.restrict E),
          0 < logPotential (toComplexMeasure (ρ_seq n)) z := by
        have hae_H := ae_restrict_of_ae_restrict_of_subset hE_sub (hρ_H n)
        filter_upwards [hae_H, ae_restrict_mem hE_comp.measurableSet] with z hz_eq hzE
        have hμ_ge : 0 ≤ logPotential (toComplexMeasure μH) z :=
          (show (0 : ℝ) = Real.log (logCap H) by rw [hcapH, Real.log_one]).trans_le
            (frostman_ge_everywhere hH hcapH_pos z).2.2
        have hre_gt : (1 / 2 : ℝ) < (1 - P.eval z).re := by
          have hP_lt : ‖P.eval z‖ < 1 / 2 := hP_small z hzE
          have hre_le : (P.eval z).re ≤ ‖P.eval z‖ := Complex.re_le_norm _
          simp only [Complex.sub_re, Complex.one_re]
          linarith
        have ht_pos_n := ht_pos n
        nlinarith
      have h0 := ae_iff.mp hae_E
      rw [Measure.restrict_apply' hE_comp.measurableSet] at h0
      have hEq : E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} =
          {a : ℂ | ¬0 < logPotential (toComplexMeasure (ρ_seq n)) a} ∩ E := by
        ext z; simp [and_comm]
      rwa [hEq]
    -- Step 7: Combine the three pieces and apply Discretization (Proposition 5.2)!
    have hsub_all : {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} ⊆
        (H \ E) ∪ (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) ∪
          (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) := by
      intro w hw
      have hwB : w ∈ B := by
        by_contra hnotB
        simp only [B, mem_closedBall_zero_iff, not_le] at hnotB
        have hpos := logPotential_pos_of_norm_gt hKR (ρ_seq n) hnotB
        have hw' : logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0 := hw
        linarith
      by_cases hwH : w ∈ H
      · by_cases hwE : w ∈ E
        · exact Or.inl (Or.inr ⟨hwE, hw⟩)
        · exact Or.inl (Or.inl ⟨hwH, hwE⟩)
      · exact Or.inr ⟨⟨hwH, hwB⟩, hw⟩
    have hvol_total : volume {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0} ≤ (ε : ℝ≥0∞) := by
      calc volume {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}
          ≤ volume ((H \ E) ∪ (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) ∪
              (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0})) := measure_mono hsub_all
        _ ≤ volume (H \ E) + volume (E ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) +
              volume (ΩB ∩ {w : ℂ | logPotential (toComplexMeasure (ρ_seq n)) w ≤ 0}) :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ ENNReal.ofReal ((ε : ℝ) / 3) + 0 + ENNReal.ofReal ((ε : ℝ) / 3) := by
            rw [hE_null]
            exact add_le_add (add_le_add hHE_vol.le le_rfl) hΩB_vol.le
        _ = ENNReal.ofReal (2 * (ε : ℝ) / 3) := by
            rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    exact (infLemniscateArea_le_volume_sublevel hK hne (ρ_seq n)).trans hvol_total

/-! ## Corollary 7.3: Complete vanishing for all closed infinite sets with `transfiniteDiam F ≥ 1` -/

/-- **Corollary 7.3** of Tzachristas (2026) — **Erdős Problem #1040 (Vanishing Theorem)**:
For every closed infinite set `F ⊂ ℂ` with transfinite diameter `≥ 1`, the infimal lemniscate
area `infLemniscateArea F` equals `0`. -/
theorem erdos_1040_vanishing {F : Set ℂ} (hF_closed : IsClosed F) (hF_inf : F.Infinite)
    (hdiam : 1 ≤ transfiniteDiam F) :
    infLemniscateArea F = 0 := by
  by_cases hbdd : Bornology.IsBounded F
  · have hK : IsCompact F := Metric.isCompact_of_isClosed_isBounded hF_closed hbdd
    have hne : F.Nonempty := hF_inf.nonempty
    rw [transfiniteDiam_eq_logCap hK hne] at hdiam
    rcases eq_or_lt_of_le hdiam with h1 | hgt
    · exact infLemniscateArea_eq_zero_of_logCap_eq_one hK h1.symm
    · exact infLemniscateArea_eq_zero_of_one_lt_logCap hK hgt
  · exact infLemniscateArea_eq_zero_of_not_isBounded hbdd

/-! ## Disproof of Question 1: `infLemniscateArea F` is not determined by `transfiniteDiam F` -/

/-- Every compact countable subset of `ℂ` has logarithmic capacity `0`. -/
lemma logCap_eq_zero_of_countable {K : Set ℂ} (hK : IsCompact K) (hcnt : K.Countable) :
    logCap K = 0 := by
  by_contra hne0
  have hcap_pos : 0 < logCap K := lt_of_le_of_ne (logCap_nonneg K) (Ne.symm hne0)
  obtain ⟨hne, hV_nt⟩ := (logCap_pos_iff hK).mp hcap_pos
  let μ := equilibMeasure hK hne
  let μC := toComplexMeasure μ
  have hμ_nt : logEnergy μC ≠ ⊤ := by
    rw [logEnergy_equilibMeasure hK hne]; exact hV_nt
  -- Since K is countable and μC K = 1, μC must have an atom x₀ ∈ K!
  have hμK : μC K = 1 := by
    have h1 := measure_add_measure_compl hK.measurableSet (μ := μC)
    rw [toComplexMeasure_compl_eq_zero hK.isClosed μ, add_zero, measure_univ] at h1
    exact h1
  have hex_atom : ∃ x₀ ∈ K, 0 < μC {x₀} := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ K, μC {x} = 0 := fun x hx => le_antisymm (hall x hx) bot_le
    have hK_eq : K = ⋃ x ∈ K, ({x} : Set ℂ) := by ext z; simp
    have hK0 : μC K = 0 := by
      rw [hK_eq]
      exact (measure_biUnion_null_iff hcnt).mpr hzero
    rw [hK0] at hμK
    exact zero_ne_one hμK
  rcases hex_atom with ⟨x₀, _, hpos⟩
  -- An atom forces ∫⁻ logInvPosENN ∂(μC × μC) = ⊤, contradicting hμ_nt!
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
  have hinv_top : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μC.prod μC) = ⊤ := by
    have h1 : (⊤ : ℝ≥0∞) * (μC.prod μC) {(x₀, x₀)} ≤
        ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μC.prod μC) := by
      calc (⊤ : ℝ≥0∞) * (μC.prod μC) {(x₀, x₀)}
          = ∫⁻ _p in {(x₀, x₀)}, (⊤ : ℝ≥0∞) ∂(μC.prod μC) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ∫⁻ p in {(x₀, x₀)}, logInvPosENN p.1 p.2 ∂(μC.prod μC) := by
              refine setLIntegral_congr_fun (measurableSet_singleton _) fun p hp => ?_
              have hp' : p = (x₀, x₀) := hp
              rw [hp']; simp [logInvPosENN]
        _ ≤ ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μC.prod μC) := setLIntegral_le_lintegral _ _
    have hpair_pos : 0 < (μC.prod μC) {(x₀, x₀)} := by
      have heq : ({(x₀, x₀)} : Set (ℂ × ℂ)) = ({x₀} : Set ℂ) ×ˢ ({x₀} : Set ℂ) := by
        ext ⟨a, b⟩; simp [Prod.ext_iff]
      rw [heq, Measure.prod_prod]
      exact ENNReal.mul_pos hpos.ne' hpos.ne'
    rw [ENNReal.top_mul hpair_pos.ne'] at h1
    exact top_unique h1
  have hpos_nt : ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μC.prod μC) ≠ ⊤ :=
    (lintegral_logPosENN_lt_top μC μC hsuppR hsuppR).ne
  apply hμ_nt
  unfold logEnergy
  rw [hinv_top, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, EReal.top_sub_coe]

/-- **Disproof of Question 1 of Erdős Problem #1040**:
The infimal lemniscate area `infLemniscateArea F` is **not** determined by the transfinite
diameter `transfiniteDiam F` alone: there exist compact infinite sets `F₁, F₂ ⊂ ℂ` with
`transfiniteDiam F₁ = transfiniteDiam F₂ = 0` yet `infLemniscateArea F₁ ≠ infLemniscateArea F₂`. -/
theorem erdos_1040_not_determined_by_transfiniteDiam :
    ∃ F₁ F₂ : Set ℂ,
      IsCompact F₁ ∧ F₁.Infinite ∧
      IsCompact F₂ ∧ F₂.Infinite ∧
      transfiniteDiam F₁ = transfiniteDiam F₂ ∧
      infLemniscateArea F₁ ≠ infLemniscateArea F₂ := by
  let seq : ℕ → ℂ := fun n => ((((n : ℝ) + 4)⁻¹ : ℝ) : ℂ)
  let F₁ : Set ℂ := {(0 : ℂ)} ∪ Set.range seq
  let F₂ : Set ℂ := F₁ ∪ {(100 : ℂ)}
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hseq_inj : Function.Injective seq := by
    intro m n h
    have h1 : ((m : ℝ) + 4)⁻¹ = ((n : ℝ) + 4)⁻¹ := Complex.ofReal_injective h
    have h2 : (m : ℝ) + 4 = (n : ℝ) + 4 := inv_injective h1
    have h3 : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective h3
  have hF₁_bdd : F₁ ⊆ closedBall (0 : ℂ) (1 / 4) := by
    rintro z (rfl | ⟨n, rfl⟩)
    · simp
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 4)⁻¹)]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF₁_closed : IsClosed F₁ := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hlim
    by_cases hz0 : z = 0
    · left; exact hz0
    · -- Since u_k → z ≠ 0 and seq n → 0, u_k must eventually hit a finite subset of seq, hence constant value!
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hseq_tend (‖z‖ / 2) (by positivity))
      obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim (‖z‖ / 2) (by positivity))
      -- Every u_k for k ≥ K₀ must belong to {seq n | n < N₀} (a finite set!)
      let Sfin : Set ℂ := seq '' (Finset.range N₀ : Set ℕ)
      have hSfin_closed : IsClosed Sfin := ((Finset.range N₀).finite_toSet.image seq).isClosed
      have hmem_Sfin : ∀ k ≥ K₀, u k ∈ Sfin := fun k hk => by
        rcases hu k with h0 | ⟨n, hn⟩
        · exfalso
          have h1 := hK₀ k hk
          rw [h0, dist_zero_left] at h1
          linarith
        · have hn_lt : n < N₀ := by
            by_contra hge
            push Not at hge
            have h1 := hN₀ n hge
            have h2 := hK₀ k hk
            rw [dist_zero_right] at h1
            rw [← hn, dist_eq_norm] at h2
            have htri : ‖z‖ ≤ ‖seq n - z‖ + ‖seq n‖ := by
              calc ‖z‖ = ‖(z - seq n) + seq n‖ := by ring_nf
                _ ≤ ‖z - seq n‖ + ‖seq n‖ := norm_add_le _ _
                _ = ‖seq n - z‖ + ‖seq n‖ := by rw [norm_sub_rev]
            linarith
          exact ⟨n, Finset.mem_range.mpr hn_lt, hn⟩
      have hz_Sfin : z ∈ Sfin :=
        hSfin_closed.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨K₀, hmem_Sfin⟩)
      rcases hz_Sfin with ⟨n, _, rfl⟩
      exact Or.inr ⟨n, rfl⟩
  have hF₁_comp : IsCompact F₁ :=
    Metric.isCompact_of_isClosed_isBounded hF₁_closed (isBounded_closedBall.subset hF₁_bdd)
  have hF₁_inf : F₁.Infinite := (Set.infinite_range_of_injective hseq_inj).mono Set.subset_union_right
  have hF₁_cnt : F₁.Countable := (Set.countable_singleton 0).union (Set.countable_range seq)
  have hF₂_comp : IsCompact F₂ := hF₁_comp.union isCompact_singleton
  have hF₂_inf : F₂.Infinite := hF₁_inf.mono Set.subset_union_left
  have hF₂_cnt : F₂.Countable := hF₁_cnt.union (Set.countable_singleton 100)
  refine ⟨F₁, F₂, hF₁_comp, hF₁_inf, hF₂_comp, hF₂_inf, ?_, ?_⟩
  · rw [transfiniteDiam_eq_logCap hF₁_comp hF₁_inf.nonempty,
      transfiniteDiam_eq_logCap hF₂_comp hF₂_inf.nonempty,
      logCap_eq_zero_of_countable hF₁_comp hF₁_cnt,
      logCap_eq_zero_of_countable hF₂_comp hF₂_cnt]
  · -- Lower bound: infLemniscateArea F₁ ≥ ENNReal.ofReal (π / 4)
    have hF₁_ge : ENNReal.ofReal (Real.pi / 4) ≤ infLemniscateArea F₁ := by
      unfold infLemniscateArea
      refine le_iInf fun n => le_iInf fun hn => le_iInf fun roots => le_iInf fun hroots => ?_
      have hsub : ball (0 : ℂ) (1 / 2) ⊆ lemniscate roots := by
        intro z hz
        simp only [lemniscate, Set.mem_ofPred_eq]
        have hz_lt : ‖z‖ < 1 / 2 := by simpa using hz
        have hfac : ∀ j : Fin n, ‖z - roots j‖ ≤ 3 / 4 := fun j => by
          have hr : ‖roots j‖ ≤ 1 / 4 := by simpa using hF₁_bdd (hroots j)
          calc ‖z - roots j‖ ≤ ‖z‖ + ‖roots j‖ := norm_sub_le _ _
            _ ≤ 3 / 4 := by linarith
        have hprod : ∏ j : Fin n, ‖z - roots j‖ ≤ (3 / 4 : ℝ) ^ n := by
          calc ∏ j : Fin n, ‖z - roots j‖
              ≤ ∏ _j : Fin n, (3 / 4 : ℝ) := Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hfac j)
            _ = (3 / 4 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow_lt : (3 / 4 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        rw [norm_prod]
        linarith
      calc ENNReal.ofReal (Real.pi / 4)
          = ENNReal.ofReal (Real.pi * (1 / 2 : ℝ) ^ 2) := by congr 1; ring
        _ = volume (ball (0 : ℂ) (1 / 2)) := (volume_ball_complex 0 (1 / 2) (by norm_num)).symm
        _ ≤ volume (lemniscate roots) := measure_mono hsub
    -- Upper bound: infLemniscateArea F₂ ≤ ENNReal.ofReal (π / 1250) < ENNReal.ofReal (π / 4)
    have hF₂_le : infLemniscateArea F₂ ≤ ENNReal.ofReal (Real.pi / 1250) := by
      let roots : Fin 2 → ℂ := ![(0 : ℂ), (100 : ℂ)]
      have hroots : ∀ j : Fin 2, roots j ∈ F₂ := fun j => by
        fin_cases j
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr rfl
      have hsub : lemniscate roots ⊆ ball (0 : ℂ) (1 / 50) ∪ ball (100 : ℂ) (1 / 50) := by
        intro z hz
        simp only [lemniscate, Set.mem_ofPred_eq, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero, roots, norm_mul] at hz
        have htri : (100 : ℝ) ≤ ‖z‖ + ‖z - 100‖ := by
          have h1 : (100 : ℝ) = ‖(100 : ℂ)‖ := by norm_num
          rw [h1]
          calc ‖(100 : ℂ)‖ = ‖z - (z - 100)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖z - 100‖ := norm_sub_le _ _
        by_cases hle : ‖z‖ ≤ ‖z - 100‖
        · left
          rw [mem_ball_zero_iff]
          have hge50 : (50 : ℝ) ≤ ‖z - 100‖ := by linarith
          nlinarith [norm_nonneg z]
        · right
          rw [Metric.mem_ball, dist_eq_norm]
          have hge50 : (50 : ℝ) ≤ ‖z‖ := by linarith
          nlinarith [norm_nonneg (z - 100)]
      calc infLemniscateArea F₂
          ≤ volume (lemniscate roots) := infLemniscateArea_le (by norm_num) roots hroots
        _ ≤ volume (ball (0 : ℂ) (1 / 50) ∪ ball (100 : ℂ) (1 / 50)) := measure_mono hsub
        _ ≤ volume (ball (0 : ℂ) (1 / 50)) + volume (ball (100 : ℂ) (1 / 50)) := measure_union_le _ _
        _ = ENNReal.ofReal (Real.pi * (1 / 50 : ℝ) ^ 2) + ENNReal.ofReal (Real.pi * (1 / 50 : ℝ) ^ 2) := by
            rw [volume_ball_complex 0 (1 / 50) (by norm_num),
              volume_ball_complex 100 (1 / 50) (by norm_num)]
        _ = ENNReal.ofReal (Real.pi / 1250) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hlt : ENNReal.ofReal (Real.pi / 1250) < ENNReal.ofReal (Real.pi / 4) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.pi_pos])
    exact ne_of_gt (lt_of_le_of_lt hF₂_le (lt_of_lt_of_le hlt hF₁_ge))

end Jsp0863
