import Jsp0863.Defs
import Jsp0863.EnergyPositivity
import Jsp0863.PotentialTheory
import Jsp0863.Frostman
import Jsp0863.Harnack
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Balayage Measures and Harnack Domination (Section 2 of Tzachristas 2026)

Constructs the balayage measure `ν_w` of `δ_w` onto a compact set `H ⊂ ℂ` with `logCap H > 0`
via Möbius inversion `z ↦ (z - w)⁻¹` (pushing forward the equilibrium measure of `(H - w)⁻¹`),
establishes its potential identities, continuity, limit at infinity, harmonicity (circle MVP),
and proves **Lemma 2.1 (Harnack Domination)**:
for `H ⊆ ball 0 r`, `0 < r < ‖w‖`, and nonnegative `f ∈ C(H, ℝ)`:
`∫ f dν_w ≤ ((‖w‖ + r) / (‖w‖ - r)) * ∫ f dμ_H`.
-/

open scoped ENNReal NNReal Topology CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Section 1: Möbius inversion and energy transformation -/

/-- Inversion centered at `w`: `z ↦ (z - w)⁻¹`. -/
noncomputable def invMap (w z : ℂ) : ℂ := (z - w)⁻¹

/-- Inverse of `invMap w`: `ζ ↦ w + ζ⁻¹`. -/
noncomputable def invMapSymm (w ζ : ℂ) : ℂ := w + ζ⁻¹

lemma invMap_continuousOn {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) : ContinuousOn (invMap w) H := by
  intro z hz
  have hne : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz))
  exact (continuousAt_id.sub continuousAt_const).inv₀ hne |>.continuousWithinAt

lemma isCompact_invImage {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ) :
    IsCompact (invMap w '' H) :=
  hH.image_of_continuousOn (invMap_continuousOn hw)

/-- Homeomorphism between `H` and `invMap w '' H` for `w ∈ Hᶜ`. -/
noncomputable def invHomeomorph {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) : H ≃ₜ (invMap w '' H) where
  toFun z := ⟨invMap w z.1, ⟨z.1, z.2, rfl⟩⟩
  invFun ζ := ⟨invMapSymm w ζ.1, by
    rcases ζ.2 with ⟨z, hz, hzeq⟩
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz))
    have : invMapSymm w ζ.1 = z := by
      rw [← hzeq, invMapSymm, invMap, inv_inv, add_sub_cancel]
    rwa [this]⟩
  left_inv z := by
    apply Subtype.ext
    have hne : z.1 - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ z.2))
    simp [invMapSymm, invMap]
  right_inv ζ := by
    apply Subtype.ext
    rcases ζ.2 with ⟨z, hz, hzeq⟩
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (fun h => hw (h ▸ hz))
    simp [invMapSymm, ← hzeq, invMap]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (invMap_continuousOn hw).comp_continuous continuous_subtype_val (fun z => z.2)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.add (Continuous.inv₀ continuous_subtype_val fun ζ => ?_)
    rcases ζ.2 with ⟨z, hz, hzeq⟩
    rw [← hzeq, invMap]
    exact inv_ne_zero (sub_ne_zero.mpr fun h => hw (h ▸ hz))

/-- Pushforward of a probability measure on `H` to `invMap w '' H`. -/
noncomputable def pushInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    ProbabilityMeasure (invMap w '' H) :=
  ⟨ρ.toMeasure.map (invHomeomorph hw),
    Measure.isProbabilityMeasure_map (invHomeomorph hw).continuous.aemeasurable⟩

/-- Pullback of a probability measure on `invMap w '' H` to `H`. -/
noncomputable def pullInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ' : ProbabilityMeasure (invMap w '' H)) : ProbabilityMeasure H :=
  ⟨ρ'.toMeasure.map (invHomeomorph hw).symm,
    Measure.isProbabilityMeasure_map (invHomeomorph hw).symm.continuous.aemeasurable⟩

lemma pushInv_pullInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ' : ProbabilityMeasure (invMap w '' H)) :
    pushInv hw (pullInv hw ρ') = ρ' := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ'.toMeasure.map (invHomeomorph hw).symm).map (invHomeomorph hw) = ρ'.toMeasure
  rw [Measure.map_map (invHomeomorph hw).continuous.measurable (invHomeomorph hw).symm.continuous.measurable]
  simp

lemma pullInv_pushInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    pullInv hw (pushInv hw ρ) = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ.toMeasure.map (invHomeomorph hw)).map (invHomeomorph hw).symm = ρ.toMeasure
  rw [Measure.map_map (invHomeomorph hw).symm.continuous.measurable (invHomeomorph hw).continuous.measurable]
  simp

lemma toComplexMeasure_pushInv {H : Set ℂ} {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    toComplexMeasure (pushInv hw ρ) = (toComplexMeasure ρ).map (invMap w) := by
  change (ρ.toMeasure.map (invHomeomorph hw)).map ((↑) : (invMap w '' H) → ℂ) =
    (ρ.toMeasure.map ((↑) : H → ℂ)).map (invMap w)
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  rw [Measure.map_map continuous_subtype_val.measurable (invHomeomorph hw).continuous.measurable,
    Measure.map_map hmeas_inv continuous_subtype_val.measurable]
  rfl

lemma norm_invMap_sub {w z₁ z₂ : ℂ} (h1 : z₁ ≠ w) (h2 : z₂ ≠ w) :
    ‖invMap w z₁ - invMap w z₂‖ = ‖z₁ - z₂‖ / (‖z₁ - w‖ * ‖z₂ - w‖) := by
  have h1' : z₁ - w ≠ 0 := sub_ne_zero.mpr h1
  have h2' : z₂ - w ≠ 0 := sub_ne_zero.mpr h2
  have hsub : invMap w z₁ - invMap w z₂ = (z₂ - z₁) / ((z₁ - w) * (z₂ - w)) := by
    unfold invMap
    field_simp [h1', h2']
    ring
  rw [hsub, norm_div, norm_mul, norm_sub_rev]

lemma integrable_log_norm_sub_of_compl {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ : ProbabilityMeasure H) :
    Integrable (fun z : ℂ => Real.log ‖z - w‖) (toComplexMeasure ρ) := by
  have hcont : ContinuousOn (fun z : ℂ => Real.log ‖z - w‖) H := fun z hz => by
    have hne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw (h ▸ hz))
    have hnorm : ContinuousAt (fun x : ℂ => ‖x - w‖) z := (continuousAt_id.sub continuousAt_const).norm
    exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ‖x - w‖) (Real.continuousAt_log hne) hnorm).continuousWithinAt
  obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn hcont
  have hmem : ∀ᵐ z ∂(toComplexMeasure ρ), z ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ρ
  refine Integrable.mono' (integrable_const M)
    (Real.measurable_log.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable ?_
  filter_upwards [hmem] with z hz
  exact hM z hz

/-- **Energy transformation under Möbius inversion** `z ↦ (z - w)⁻¹`. -/
theorem logEnergy_pushInv {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ : ProbabilityMeasure H) :
    logEnergy (toComplexMeasure (pushInv hw ρ)) =
      logEnergy (toComplexMeasure ρ) +
        ((2 * ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure ρ) : ℝ) : EReal) := by
  let H' := invMap w '' H
  have hH' : IsCompact H' := isCompact_invImage hH hw
  let ν := toComplexMeasure ρ
  let ν' := toComplexMeasure (pushInv hw ρ)
  have hν'_eq : ν' = ν.map (invMap w) := toComplexMeasure_pushInv hw ρ
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  rcases hH'.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hH'R'⟩
  have hsupp_ν : ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ρ)
  have hsupp_ν' : ν' (closedBall (0 : ℂ) R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hH'R')
      (toComplexMeasure_compl_eq_zero hH'.isClosed (pushInv hw ρ))
  have hcont_log : ContinuousOn (fun z : ℂ => Real.log ‖z - w‖) H := fun z hz => by
    have hne : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw (h ▸ hz))
    have hnorm : ContinuousAt (fun x : ℂ => ‖x - w‖) z := (continuousAt_id.sub continuousAt_const).norm
    exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℂ => ‖x - w‖) (Real.continuousAt_log hne) hnorm).continuousWithinAt
  obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn hcont_log
  have hM_nn : 0 ≤ M := by
    by_cases hne : H.Nonempty
    · rcases hne with ⟨z₀, hz₀⟩; exact le_trans (norm_nonneg _) (hM z₀ hz₀)
    · exfalso
      have h0 : H = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have h1 : ν Hᶜ = 0 := toComplexMeasure_compl_eq_zero hH.isClosed ρ
      rw [h0, Set.compl_empty, measure_univ] at h1
      exact one_ne_zero h1
  have hmem_prod : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν), p.1 ∈ H ∧ p.2 ∈ H := by
    have hmem : ∀ᵐ z ∂ν, z ∈ H := by rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ρ
    have h1 : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν), p.1 ∈ H := Measure.quasiMeasurePreserving_fst.ae hmem
    have h2 : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν), p.2 ∈ H := Measure.quasiMeasurePreserving_snd.ae hmem
    exact h1.and h2
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hprod_map : ν'.prod ν' = (ν.prod ν).map (Prod.map (invMap w) (invMap w)) := by
    rw [hν'_eq]; exact Measure.map_prod_map ν ν hmeas_inv hmeas_inv
  -- Compare ∫⁻ logInvPosENN for ν' and ν: differ by at most 2 * M
  have hinv_diff : ∀ p : ℂ × ℂ, p.1 ∈ H → p.2 ∈ H →
      logInvPosENN (invMap w p.1) (invMap w p.2) ≤ logInvPosENN p.1 p.2 + ENNReal.ofReal (2 * M) ∧
      logInvPosENN p.1 p.2 ≤ logInvPosENN (invMap w p.1) (invMap w p.2) + ENNReal.ofReal (2 * M) := by
    intro p h1 h2
    have hne1 : p.1 ≠ w := fun h => hw (h ▸ h1)
    have hne2 : p.2 ≠ w := fun h => hw (h ▸ h2)
    by_cases heq : p.1 = p.2
    · simp [logInvPosENN, heq]
    · have hne' : invMap w p.1 ≠ invMap w p.2 := by
        intro h
        have hinv := congr_arg (invMapSymm w) h
        simp [invMapSymm, invMap] at hinv
        exact heq hinv
      have hnorm := norm_invMap_sub hne1 hne2
      have hpos12 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hpos1 : 0 < ‖p.1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
      have hpos2 : 0 < ‖p.2 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
      have hlog_eq : Real.log ‖invMap w p.1 - invMap w p.2‖ =
          Real.log ‖p.1 - p.2‖ - Real.log ‖p.1 - w‖ - Real.log ‖p.2 - w‖ := by
        rw [hnorm, Real.log_div hpos12.ne' (mul_pos hpos1 hpos2).ne', Real.log_mul hpos1.ne' hpos2.ne']
        ring
      have hb1 : |Real.log ‖p.1 - w‖| ≤ M := by simpa [Real.norm_eq_abs] using hM p.1 h1
      have hb2 : |Real.log ‖p.2 - w‖| ≤ M := by simpa [Real.norm_eq_abs] using hM p.2 h2
      have habs : |Real.log ‖p.1 - w‖ + Real.log ‖p.2 - w‖| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith)
      simp only [logInvPosENN, heq, hne', ↓reduceIte]
      rw [← ENNReal.ofReal_add (le_max_left _ _) (by linarith),
        ← ENNReal.ofReal_add (le_max_left _ _) (by linarith)]
      constructor
      · refine ENNReal.ofReal_le_ofReal (max_le (by linarith [le_max_left (0 : ℝ) (-Real.log ‖p.1 - p.2‖)]) ?_)
        have := (abs_le.mp habs).2
        linarith [le_max_right (0 : ℝ) (-Real.log ‖p.1 - p.2‖)]
      · refine ENNReal.ofReal_le_ofReal (max_le (by linarith [le_max_left (0 : ℝ) (-Real.log ‖invMap w p.1 - invMap w p.2‖)]) ?_)
        have := (abs_le.mp habs).1
        linarith [le_max_right (0 : ℝ) (-Real.log ‖invMap w p.1 - invMap w p.2‖)]
  -- Deduce finiteness equivalence
  have hfin_iff : logEnergy ν' = ⊤ ↔ logEnergy ν = ⊤ := by
    have hinv_eq_top : ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] {R₀ : ℝ},
        μ (closedBall (0 : ℂ) R₀)ᶜ = 0 →
        (logEnergy μ = ⊤ ↔ ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(μ.prod μ) = ⊤) := by
      intro μ _ R₀ hsupp
      unfold logEnergy
      have hpos_nt : ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(μ.prod μ) ≠ ⊤ :=
        (lintegral_logPosENN_lt_top μ μ hsupp hsupp).ne
      constructor
      · intro htop
        by_contra hnt
        rw [ereal_coe_ennreal_eq_toReal hnt, ereal_coe_ennreal_eq_toReal hpos_nt, ← EReal.coe_sub] at htop
        exact EReal.coe_ne_top _ htop
      · intro htop
        rw [htop, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_nt, EReal.top_sub_coe]
    rw [hinv_eq_top ν' hsupp_ν', hinv_eq_top ν hsupp_ν, hprod_map,
      lintegral_map measurable_logInvPosENN (hmeas_inv.prodMap hmeas_inv)]
    constructor
    · intro htop
      have htop' : ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν) = ⊤ := htop
      by_contra hnt
      have hle : ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν) ≤
          (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
        calc ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν)
            ≤ ∫⁻ p : ℂ × ℂ, (logInvPosENN p.1 p.2 + ENNReal.ofReal (2 * M)) ∂(ν.prod ν) :=
              lintegral_mono_ae (hmem_prod.mono fun p hp => (hinv_diff p hp.1 hp.2).1)
          _ = (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [htop'] at hle
      exact ENNReal.add_ne_top.mpr ⟨hnt, ENNReal.ofReal_ne_top⟩ (top_unique hle)
    · intro htop
      change ∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν) = ⊤
      by_contra hnt
      have hle : ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν) ≤
          (∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
        calc ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν.prod ν)
            ≤ ∫⁻ p : ℂ × ℂ, (logInvPosENN (invMap w p.1) (invMap w p.2) + ENNReal.ofReal (2 * M)) ∂(ν.prod ν) :=
              lintegral_mono_ae (hmem_prod.mono fun p hp => (hinv_diff p hp.1 hp.2).2)
          _ = (∫⁻ p : ℂ × ℂ, logInvPosENN (invMap w p.1) (invMap w p.2) ∂(ν.prod ν)) + ENNReal.ofReal (2 * M) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [htop] at hle
      exact ENNReal.add_ne_top.mpr ⟨hnt, ENNReal.ofReal_ne_top⟩ (top_unique hle)
  -- Case split on whether logEnergy ν = ⊤
  by_cases htop : logEnergy ν = ⊤
  · rw [hfin_iff.mpr htop, htop, EReal.top_add_coe]
  · have htop' : logEnergy ν' ≠ ⊤ := fun h => htop (hfin_iff.mp h)
    have hnb : logEnergy ν ≠ ⊥ := logEnergy_ne_bot ν hsupp_ν
    have hnb' : logEnergy ν' ≠ ⊥ := logEnergy_ne_bot ν' hsupp_ν'
    have hp := integrable_log_norm_of_mutualLogEnergy_ne_top ν ν hsupp_ν hsupp_ν
      (by rwa [mutualLogEnergy_self])
    have hp' := integrable_log_norm_of_mutualLogEnergy_ne_top ν' ν' hsupp_ν' hsupp_ν'
      (by rwa [mutualLogEnergy_self])
    rw [mutualLogEnergy_self] at hp hp'
    rw [← EReal.coe_toReal htop' hnb', ← EReal.coe_toReal htop hnb, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, hp'.2.2, hp.2.2]
    -- Compute ∫ log ‖ζ₁ - ζ₂‖ d(ν' × ν') via map
    have hmap_int : ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂(ν'.prod ν') =
        ∫ p : ℂ × ℂ, Real.log ‖invMap w p.1 - invMap w p.2‖ ∂(ν.prod ν) := by
      rw [hprod_map]
      exact integral_map (hmeas_inv.prodMap hmeas_inv).aemeasurable
        (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).aestronglyMeasurable
    rw [hmap_int]
    have hint_w : Integrable (fun z : ℂ => Real.log ‖z - w‖) ν :=
      integrable_log_norm_sub_of_compl hH hw ρ
    have hint_fst : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - w‖) (ν.prod ν) :=
      hint_w.comp_fst ν
    have hint_snd : Integrable (fun p : ℂ × ℂ => Real.log ‖p.2 - w‖) (ν.prod ν) :=
      hint_w.comp_snd ν
    have hae_eq : ∀ᵐ p : ℂ × ℂ ∂(ν.prod ν),
        Real.log ‖invMap w p.1 - invMap w p.2‖ =
          Real.log ‖p.1 - p.2‖ - Real.log ‖p.1 - w‖ - Real.log ‖p.2 - w‖ := by
      filter_upwards [hmem_prod, hp.2.1] with p ⟨h1, h2⟩ hne
      have hne1 : p.1 ≠ w := fun h => hw (h ▸ h1)
      have hne2 : p.2 ≠ w := fun h => hw (h ▸ h2)
      have hpos12 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hpos1 : 0 < ‖p.1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
      have hpos2 : 0 < ‖p.2 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
      rw [norm_invMap_sub hne1 hne2, Real.log_div hpos12.ne' (mul_pos hpos1 hpos2).ne',
        Real.log_mul hpos1.ne' hpos2.ne']
      ring
    have hsub1 : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖ - Real.log ‖p.1 - w‖) (ν.prod ν) :=
      hp.1.sub hint_fst
    rw [integral_congr_ae hae_eq, integral_sub hsub1 hint_snd, integral_sub hp.1 hint_fst]
    have hf1 : ∫ p : ℂ × ℂ, Real.log ‖p.1 - w‖ ∂(ν.prod ν) = ∫ z : ℂ, Real.log ‖z - w‖ ∂ν := by
      rw [integral_prod _ hint_fst]; simp
    have hf2 : ∫ p : ℂ × ℂ, Real.log ‖p.2 - w‖ ∂(ν.prod ν) = ∫ z : ℂ, Real.log ‖z - w‖ ∂ν := by
      rw [integral_prod _ hint_snd]; simp
    rw [hf1, hf2]
    ring

lemma logCap_invImage_pos {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    0 < logCap (invMap w '' H) := by
  have hH' := isCompact_invImage hH hw
  obtain ⟨hne, hV_nt⟩ := (logCap_pos_iff hH).mp hcap
  rw [logCap_pos_iff hH']
  refine ⟨hne.image _, ?_⟩
  let μ := equilibMeasure hH hne
  have hμ_nt : logEnergy (toComplexMeasure μ) ≠ ⊤ := by
    rw [logEnergy_equilibMeasure hH hne]; exact hV_nt
  have hpush_nt : logEnergy (toComplexMeasure (pushInv hw μ)) ≠ ⊤ := by
    rw [logEnergy_pushInv hH hw μ]
    exact EReal.add_ne_top hμ_nt (EReal.coe_ne_top _)
  intro htop
  have hle : robinConst (invMap w '' H) ≤ logEnergy (toComplexMeasure (pushInv hw μ)) :=
    iInf_le _ (pushInv hw μ)
  rw [htop] at hle
  exact hpush_nt (top_unique hle)

/-! ## Section 2: Definition of balayage measure and weighted energy minimality -/

/-- The balayage measure `ν_w` of `δ_w` onto `H` (`w ∈ Hᶜ`), defined as the pullback of the
equilibrium measure of `(H - w)⁻¹` along `z ↦ (z - w)⁻¹`. -/
noncomputable def balayageMeasure {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) : ProbabilityMeasure H :=
  pullInv hw (equilibMeasure (isCompact_invImage hH hw)
    (((logCap_pos_iff hH).mp hcap).1.image _))

/-- Weighted energy `J_w(ρ) = I(ρ) + 2 ∫ log ‖z - w‖ dρ(z)`. -/
noncomputable def balayageEnergy {H : Set ℂ} (w : ℂ) (ρ : ProbabilityMeasure H) : EReal :=
  logEnergy (toComplexMeasure ρ) +
    ((2 * ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure ρ) : ℝ) : EReal)

lemma balayageEnergy_eq_logEnergy_pushInv {H : Set ℂ} (hH : IsCompact H) {w : ℂ} (hw : w ∈ Hᶜ)
    (ρ : ProbabilityMeasure H) :
    balayageEnergy w ρ = logEnergy (toComplexMeasure (pushInv hw ρ)) :=
  (logEnergy_pushInv hH hw ρ).symm

lemma pushInv_balayageMeasure {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    pushInv hw (balayageMeasure hH hcap hw) =
      equilibMeasure (isCompact_invImage hH hw) (((logCap_pos_iff hH).mp hcap).1.image _) :=
  pushInv_pullInv hw _

lemma logEnergy_balayageMeasure_ne_top {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    logEnergy (toComplexMeasure (balayageMeasure hH hcap hw)) ≠ ⊤ := by
  have hcap' := logCap_invImage_pos hH hcap hw
  have hH' := isCompact_invImage hH hw
  have hV'_nt := ((logCap_pos_iff hH').mp hcap').2
  have hpush : logEnergy (toComplexMeasure (pushInv hw (balayageMeasure hH hcap hw))) =
      robinConst (invMap w '' H) := by
    rw [pushInv_balayageMeasure]
    exact logEnergy_equilibMeasure hH' _
  intro htop
  rw [logEnergy_pushInv hH hw, htop, EReal.top_add_coe] at hpush
  exact hV'_nt hpush.symm

lemma balayageMeasure_isMin {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) (ρ : ProbabilityMeasure H) :
    balayageEnergy w (balayageMeasure hH hcap hw) ≤ balayageEnergy w ρ := by
  rw [balayageEnergy_eq_logEnergy_pushInv hH hw, balayageEnergy_eq_logEnergy_pushInv hH hw,
    pushInv_balayageMeasure, logEnergy_equilibMeasure (isCompact_invImage hH hw)]
  exact iInf_le _ (pushInv hw ρ)

lemma eq_balayageMeasure_of_isMin {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) {ρ : ProbabilityMeasure H}
    (hmin : balayageEnergy w ρ ≤ balayageEnergy w (balayageMeasure hH hcap hw)) :
    ρ = balayageMeasure hH hcap hw := by
  have hH' := isCompact_invImage hH hw
  have hcap' := logCap_invImage_pos hH hcap hw
  have hV'_nt := ((logCap_pos_iff hH').mp hcap').2
  rw [balayageEnergy_eq_logEnergy_pushInv hH hw, balayageEnergy_eq_logEnergy_pushInv hH hw,
    pushInv_balayageMeasure, logEnergy_equilibMeasure hH'] at hmin
  have h1 : logEnergy (toComplexMeasure (pushInv hw ρ)) = robinConst (invMap w '' H) :=
    le_antisymm hmin (iInf_le _ _)
  have h2 : logEnergy (toComplexMeasure (equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _))) =
      robinConst (invMap w '' H) := logEnergy_equilibMeasure hH' _
  have heq' : pushInv hw ρ = equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _) :=
    eq_of_isMin_logEnergy hH' hV'_nt h1 h2
  have := congr_arg (pullInv hw) heq'
  rwa [pullInv_pushInv] at this

/-! ## Section 3: Green function and potential identities for balayage -/

/-- Green function of `Hᶜ` with pole at infinity: `g_H(w) = U_{μ_H}(w) - log (logCap H)`. -/
noncomputable def greenFunc {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H) (w : ℂ) : ℝ :=
  logPotential (toComplexMeasure (equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1)) w -
    Real.log (logCap H)

/-- Relation between potentials of `ν_w` and its pushforward `μ'_w` at any `z ≠ w`. -/
lemma logPotential_balayage_eq_inv {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) {z : ℂ} (hzw : z ≠ w) :
    let hH' := isCompact_invImage hH hw
    let μ' := equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _)
    let ν := balayageMeasure hH hcap hw
    logPotentialEReal (toComplexMeasure ν) z ≠ ⊥ ∧
      Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure ν) ∧
      logPotential (toComplexMeasure ν) z =
        logPotential (toComplexMeasure μ') (invMap w z) + Real.log ‖z - w‖ +
          ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure ν) := by
  intro hH' μ' ν
  have hcap' := logCap_invImage_pos hH hcap hw
  have hμ'_eq : toComplexMeasure μ' = (toComplexMeasure ν).map (invMap w) := by
    have := toComplexMeasure_pushInv hw ν
    rwa [pushInv_balayageMeasure] at this
  have hfr' := frostman_ge_everywhere hH' hcap' (invMap w z)
  have hint_μ' : Integrable (fun τ : ℂ => Real.log ‖invMap w z - τ‖) (toComplexMeasure μ') := hfr'.2.1
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hint_comp : Integrable (fun t : ℂ => Real.log ‖invMap w z - invMap w t‖) (toComplexMeasure ν) := by
    rw [hμ'_eq] at hint_μ'
    exact hint_μ'.comp_measurable hmeas_inv
  have hint_w : Integrable (fun t : ℂ => Real.log ‖t - w‖) (toComplexMeasure ν) :=
    integrable_log_norm_sub_of_compl hH hw ν
  have hmem : ∀ᵐ t ∂(toComplexMeasure ν), t ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ν
  rcases hH'.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hH'R'⟩
  have hsupp_μ' : toComplexMeasure μ' (closedBall (0 : ℂ) R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hH'R') (toComplexMeasure_compl_eq_zero hH'.isClosed μ')
  have hsing_μ' : toComplexMeasure μ' {invMap w z} = 0 :=
    (integrable_and_eq_of_logPotentialEReal_ne_bot (toComplexMeasure μ') hsupp_μ' hfr'.1).2.1
  have hae_ne : ∀ᵐ t ∂(toComplexMeasure ν), z ≠ t := by
    rw [ae_iff]
    have hsub : {t : ℂ | ¬z ≠ t} ⊆ Hᶜ ∪ invMap w ⁻¹' {invMap w z} := by
      intro t ht
      have htz : z = t := not_not.mp ht
      right; simp [htz]
    have hpre0 : toComplexMeasure ν (invMap w ⁻¹' {invMap w z}) = 0 := by
      rw [← Measure.map_apply hmeas_inv (measurableSet_singleton _), ← hμ'_eq, hsing_μ']
    exact measure_mono_null hsub (measure_union_null (toComplexMeasure_compl_eq_zero hH.isClosed ν) hpre0)
  have hae_log : ∀ᵐ t ∂(toComplexMeasure ν),
      Real.log ‖z - t‖ = Real.log ‖invMap w z - invMap w t‖ + Real.log ‖z - w‖ + Real.log ‖t - w‖ := by
    filter_upwards [hmem, hae_ne] with t ht hne
    have htw : t ≠ w := fun h => hw (h ▸ ht)
    have hpos_zt : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_zw : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hpos_tw : 0 < ‖t - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htw)
    rw [norm_invMap_sub hzw htw, Real.log_div hpos_zt.ne' (mul_pos hpos_zw hpos_tw).ne',
      Real.log_mul hpos_zw.ne' hpos_tw.ne']
    ring
  have hint_z : Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure ν) :=
    ((hint_comp.add (integrable_const _)).add hint_w).congr (hae_log.mono fun _ h => h.symm)
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsupp_ν : toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hnb : logPotentialEReal (toComplexMeasure ν) z ≠ ⊥ := by
    rw [logPotentialEReal_ne_bot_iff _ hsupp_ν z]
    have hle : ∫⁻ t : ℂ, logInvPosENN z t ∂(toComplexMeasure ν) ≤
        ∫⁻ t : ℂ, ‖Real.log ‖z - t‖‖ₑ ∂(toComplexMeasure ν) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne] with t ht
      simp only [logInvPosENN, ht, ↓reduceIte]
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
    exact ne_of_lt (lt_of_le_of_lt hle hint_z.2)
  refine ⟨hnb, hint_z, ?_⟩
  have hint_map : logPotential (toComplexMeasure μ') (invMap w z) =
      ∫ t : ℂ, Real.log ‖invMap w z - invMap w t‖ ∂(toComplexMeasure ν) := by
    unfold logPotential
    rw [hμ'_eq]
    exact integral_map hmeas_inv.aemeasurable
      (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable
  have hadd1 : Integrable (fun t : ℂ => Real.log ‖invMap w z - invMap w t‖ + Real.log ‖z - w‖)
      (toComplexMeasure ν) := hint_comp.add (integrable_const _)
  rw [hint_map]
  unfold logPotential
  rw [integral_congr_ae hae_log, integral_add hadd1 hint_w,
    integral_add hint_comp (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Evaluation of the constant `log (logCap H') + ∫ log ‖t - w‖ dν_w = -greenFunc H w`. -/
lemma balayage_const_eq_neg_greenFunc {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    Real.log (logCap (invMap w '' H)) +
      ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure (balayageMeasure hH hcap hw)) =
      -greenFunc hH hcap w := by
  let H' := invMap w '' H
  have hH' := isCompact_invImage hH hw
  have hcap' := logCap_invImage_pos hH hcap hw
  let hHne := ((logCap_pos_iff hH).mp hcap).1
  let μ := equilibMeasure hH hHne
  let ν := balayageMeasure hH hcap hw
  let μ' := equilibMeasure hH' (hHne.image _)
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsupp_μ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed μ)
  have hsupp_ν : toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hμ_fin : logEnergy (toComplexMeasure μ) ≠ ⊤ := by
    rw [logEnergy_equilibMeasure hH hHne]; exact ((logCap_pos_iff hH).mp hcap).2
  have hν_fin : logEnergy (toComplexMeasure ν) ≠ ⊤ := logEnergy_balayageMeasure_ne_top hH hcap hw
  -- μ's pushforward has finite energy on H', so U_{μ'}(invMap w z) = log (logCap H') for μ-a.e. z
  have hpush_μ_fin : logEnergy (toComplexMeasure (pushInv hw μ)) ≠ ⊤ := by
    rw [logEnergy_pushInv hH hw μ]
    exact EReal.add_ne_top hμ_fin (EReal.coe_ne_top _)
  have hae_μ' := frostman_ae_le_of_finite_energy hH' hcap' (pushInv hw μ) hpush_μ_fin
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hae_μ_inv : ∀ᵐ z ∂(toComplexMeasure μ),
      logPotential (toComplexMeasure μ') (invMap w z) ≤ Real.log (logCap H') := by
    have h1 : ∀ᵐ ζ ∂((toComplexMeasure μ).map (invMap w)),
        logPotential (toComplexMeasure μ') ζ ≤ Real.log (logCap H') := by
      rw [← toComplexMeasure_pushInv hw μ]; exact hae_μ'.mono fun _ h => h.2
    exact ae_of_ae_map hmeas_inv.aemeasurable h1
  have hmem_μ : ∀ᵐ z ∂(toComplexMeasure μ), z ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed μ
  have hae_ν_eq : ∀ᵐ z ∂(toComplexMeasure μ),
      logPotential (toComplexMeasure ν) z =
        Real.log (logCap H') + Real.log ‖z - w‖ +
          ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure ν) := by
    filter_upwards [hmem_μ, hae_μ_inv] with z hz hle
    have hzw : z ≠ w := fun h => hw (h ▸ hz)
    have hge := (frostman_ge_everywhere hH' hcap' (invMap w z)).2.2
    have heq := (logPotential_balayage_eq_inv hH hcap hw hzw).2.2
    have hval : logPotential (toComplexMeasure μ') (invMap w z) = Real.log (logCap H') :=
      le_antisymm hle hge
    linarith
  -- Integrate both sides against μ, and use Fubini on LHS!
  have hmut_fin := (mutualLogEnergy_ne_top_and_le (toComplexMeasure μ) (toComplexMeasure ν)
    hsupp_μ hsupp_ν hμ_fin hν_fin).1
  have hprod_int := (integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure μ) (toComplexMeasure ν)
    hsupp_μ hsupp_ν hmut_fin).1
  have hlhs : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure μ) = Real.log (logCap H) := by
    have hswap : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure μ) =
        ∫ t : ℂ, logPotential (toComplexMeasure μ) t ∂(toComplexMeasure ν) := by
      unfold logPotential
      rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_sub_rev]
    rw [hswap]
    have hae_ν := frostman_ae_le_of_finite_energy hH hcap ν hν_fin
    have hae_eq_cap : ∀ᵐ t ∂(toComplexMeasure ν),
        logPotential (toComplexMeasure μ) t = Real.log (logCap H) := by
      filter_upwards [hae_ν] with t ht
      exact le_antisymm ht.2 (frostman_ge_everywhere hH hcap t).2.2
    rw [integral_congr_ae hae_eq_cap, integral_const, probReal_univ, one_smul]
  have hint_w_μ : Integrable (fun z : ℂ => Real.log ‖z - w‖) (toComplexMeasure μ) :=
    integrable_log_norm_sub_of_compl hH hw μ
  have hrhs : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure μ) =
      Real.log (logCap H') + logPotential (toComplexMeasure μ) w +
        ∫ t : ℂ, Real.log ‖t - w‖ ∂(toComplexMeasure ν) := by
    have hadd1 : Integrable (fun z : ℂ => Real.log (logCap H') + Real.log ‖z - w‖) (toComplexMeasure μ) :=
      (integrable_const _).add hint_w_μ
    rw [integral_congr_ae hae_ν_eq,
      integral_add hadd1 (integrable_const _),
      integral_add (integrable_const _) hint_w_μ,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
    have hlog_sym : ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure μ) =
        logPotential (toComplexMeasure μ) w := by
      unfold logPotential
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_sub_rev]
    rw [hlog_sym]
  unfold greenFunc
  linarith

/-- Global lower bound on the balayage potential: `U_{ν_w}(z) ≥ log ‖z - w‖ - g_H(w)` for all `z ≠ w`. -/
theorem balayage_potential_ge {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) {z : ℂ} (hzw : z ≠ w) :
    logPotentialEReal (toComplexMeasure (balayageMeasure hH hcap hw)) z ≠ ⊥ ∧
      Integrable (fun t : ℂ => Real.log ‖z - t‖) (toComplexMeasure (balayageMeasure hH hcap hw)) ∧
      Real.log ‖z - w‖ - greenFunc hH hcap w ≤
        logPotential (toComplexMeasure (balayageMeasure hH hcap hw)) z := by
  have h1 := logPotential_balayage_eq_inv hH hcap hw hzw
  have h2 := (frostman_ge_everywhere (isCompact_invImage hH hw) (logCap_invImage_pos hH hcap hw)
    (invMap w z)).2.2
  have h3 := balayage_const_eq_neg_greenFunc hH hcap hw
  refine ⟨h1.1, h1.2.1, ?_⟩
  linarith [h1.2.2]

/-- Equality of balayage potential `σ`-a.e. for every finite-energy `σ : ProbabilityMeasure H`. -/
theorem balayage_potential_ae_eq_of_finite_energy {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) (σ : ProbabilityMeasure H) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    ∀ᵐ z ∂(toComplexMeasure σ),
      logPotential (toComplexMeasure (balayageMeasure hH hcap hw)) z =
        Real.log ‖z - w‖ - greenFunc hH hcap w := by
  have hH' := isCompact_invImage hH hw
  have hcap' := logCap_invImage_pos hH hcap hw
  have hpush_fin : logEnergy (toComplexMeasure (pushInv hw σ)) ≠ ⊤ := by
    rw [logEnergy_pushInv hH hw σ]
    exact EReal.add_ne_top hσ (EReal.coe_ne_top _)
  have hae' := frostman_ae_le_of_finite_energy hH' hcap' (pushInv hw σ) hpush_fin
  have hmeas_inv : Measurable (invMap w) := (measurable_id.sub measurable_const).inv
  have hae_inv : ∀ᵐ z ∂(toComplexMeasure σ),
      logPotential (toComplexMeasure (equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _)))
        (invMap w z) ≤ Real.log (logCap (invMap w '' H)) := by
    have h1 : ∀ᵐ ζ ∂((toComplexMeasure σ).map (invMap w)),
        logPotential (toComplexMeasure (equilibMeasure hH' (((logCap_pos_iff hH).mp hcap).1.image _))) ζ ≤
          Real.log (logCap (invMap w '' H)) := by
      rw [← toComplexMeasure_pushInv hw σ]; exact hae'.mono fun _ h => h.2
    exact ae_of_ae_map hmeas_inv.aemeasurable h1
  have hmem : ∀ᵐ z ∂(toComplexMeasure σ), z ∈ H := by
    rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed σ
  have hc := balayage_const_eq_neg_greenFunc hH hcap hw
  filter_upwards [hmem, hae_inv] with z hz hle
  have hzw : z ≠ w := fun h => hw (h ▸ hz)
  have hge := (balayage_potential_ge hH hcap hw hzw).2.2
  have heq := (logPotential_balayage_eq_inv hH hcap hw hzw).2.2
  linarith

/-- Equality of balayage potential `volume`-a.e. on `H`. -/
theorem balayage_potential_ae_eq_volume {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) :
    ∀ᵐ z ∂(volume.restrict H),
      logPotential (toComplexMeasure (balayageMeasure hH hcap hw)) z =
        Real.log ‖z - w‖ - greenFunc hH hcap w := by
  by_cases hvol : volume H = 0
  · rw [ae_iff, Measure.restrict_apply']
    · exact measure_mono_null Set.inter_subset_right hvol
    · exact hH.measurableSet
  · have hpos : 0 < volume H := pos_iff_ne_zero.mpr hvol
    have hlt : volume H < ⊤ := hH.measure_lt_top
    let νC : Measure ℂ := (volume H)⁻¹ • volume.restrict H
    have hνC_fin : logEnergy νC ≠ ⊤ := volume_restrict_has_finite_energy hH.measurableSet hH.isBounded hpos
    have hinj : MeasurableEmbedding ((↑) : H → ℂ) :=
      hH.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
    let σ : ProbabilityMeasure H :=
      ⟨νC.comap ((↑) : H → ℂ), by
        constructor
        rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hinj.measurableSet_image.mpr hs)
          _ MeasurableSet.univ]
        simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, νC,
          Measure.smul_apply, smul_eq_mul]
        rw [Measure.restrict_apply hH.measurableSet, Set.inter_self,
          ENNReal.inv_mul_cancel hvol hlt.ne]⟩
    have hσC : toComplexMeasure σ = νC := by
      refine Measure.ext fun s hs => ?_
      change Measure.map ((↑) : H → ℂ) (νC.comap ((↑) : H → ℂ)) s = νC s
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        Measure.comap_apply _ Subtype.val_injective (fun t ht => hinj.measurableSet_image.mpr ht)
          _ (continuous_subtype_val.measurable hs)]
      have himg : ((↑) : H → ℂ) '' (((↑) : H → ℂ) ⁻¹' s) = s ∩ H := by ext z; simp [and_comm]
      rw [himg]
      dsimp only [νC]
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.restrict_apply (hs.inter hH.measurableSet), Set.inter_assoc, Set.inter_self,
        Measure.restrict_apply hs]
    have hae := balayage_potential_ae_eq_of_finite_energy hH hcap hw σ (hσC.symm ▸ hνC_fin)
    rw [hσC, ae_iff] at hae
    rw [ae_iff]
    dsimp [νC] at hae
    exact (mul_eq_zero.mp hae).resolve_left (ENNReal.inv_ne_zero.mpr hlt.ne)

/-- Exact formula for mutual logarithmic energy against a balayage measure:
`I(σ, ν_w) = -(U_σ(w) - g_H(w))` for every finite-energy `σ : ProbabilityMeasure H`. -/
lemma mutualLogEnergy_balayage_toReal {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w : ℂ} (hw : w ∈ Hᶜ) (σ : ProbabilityMeasure H) (hσ : logEnergy (toComplexMeasure σ) ≠ ⊤) :
    (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure (balayageMeasure hH hcap hw))).toReal =
      -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) := by
  let ν := balayageMeasure hH hcap hw
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  have hsupp_σ : toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed σ)
  have hsupp_ν : toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hν_fin := logEnergy_balayageMeasure_ne_top hH hcap hw
  have hmut_fin := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ) (toComplexMeasure ν)
    hsupp_σ hsupp_ν hσ hν_fin).1
  have hp := integrable_log_norm_of_mutualLogEnergy_ne_top (toComplexMeasure σ) (toComplexMeasure ν)
    hsupp_σ hsupp_ν hmut_fin
  rw [hp.2.2, integral_prod _ hp.1]
  have hae := balayage_potential_ae_eq_of_finite_energy hH hcap hw σ hσ
  have hint_w : Integrable (fun z : ℂ => Real.log ‖z - w‖) (toComplexMeasure σ) :=
    integrable_log_norm_sub_of_compl hH hw σ
  have heq : ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure σ) =
      logPotential (toComplexMeasure σ) w - greenFunc hH hcap w := by
    rw [integral_congr_ae hae, integral_sub hint_w (integrable_const _),
      integral_const, probReal_univ, one_smul]
    congr 1
    unfold logPotential
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [norm_sub_rev]
  have : (∫ z : ℂ, ∫ t : ℂ, Real.log ‖z - t‖ ∂(toComplexMeasure ν) ∂(toComplexMeasure σ)) =
      ∫ z : ℂ, logPotential (toComplexMeasure ν) z ∂(toComplexMeasure σ) := rfl
  rw [this, heq]

/-! ## Section 4: Continuity and limit at infinity of `w ↦ balayageMeasure` -/

/-- The integral of a continuous function `f : C(H, ℝ)` against the balayage measure `ν_w`. -/
noncomputable def balayageIntegral {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    (f : C(H, ℝ)) (w : ℂ) : ℝ :=
  if hw : w ∈ Hᶜ then ∫ x : H, f x ∂(balayageMeasure hH hcap hw) else 0

/-- In a compact space, if every cluster point of `Filter.map f l` equals `x₀`, then `Tendsto f l (𝓝 x₀)`. -/
private lemma tendsto_of_unique_clusterPt {α β : Type*} [TopologicalSpace β] [CompactSpace β]
    {l : Filter α} {f : α → β} {x₀ : β}
    (huniq : ∀ y : β, ClusterPt y (Filter.map f l) → y = x₀) :
    Tendsto f l (𝓝 x₀) := by
  by_contra hnot
  rw [_root_.tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨U, hU_open, hx₀U, hnot_ev⟩
  have hne : (Filter.map f l ⊓ Filter.principal Uᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    by_contra hnot_inter
    apply hnot_ev
    have hsub : s ⊆ U := fun y hy => by
      by_contra hnotU; exact hnot_inter ⟨y, hy, hnotU⟩
    exact Filter.mem_of_superset (Filter.mem_map.mp hs) (fun a ha => hsub ha)
  have hcomp : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  obtain ⟨y, hyUc, hcl⟩ := hcomp.exists_clusterPt (f := Filter.map f l ⊓ Filter.principal Uᶜ)
    inf_le_right
  have hcl' : ClusterPt y (Filter.map f l) := hcl.mono inf_le_left
  have hy_eq : y = x₀ := huniq y hcl'
  exact hyUc (hy_eq ▸ hx₀U)

private lemma iSup_ofReal_natCast_eq_top : (⨆ n : ℕ, ENNReal.ofReal (n : ℝ)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
  refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (n : ℝ)) N)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hN

/-- Lower semicontinuity of `ρ ↦ logEnergy (toComplexMeasure ρ)` on `ProbabilityMeasure H`. -/
private lemma logEnergy_le_liminf {H : Set ℂ} (hH : IsCompact H)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ProbabilityMeasure H} {ρ : ProbabilityMeasure H}
    (hlim : Tendsto u l (𝓝 ρ)) {c : EReal}
    (hle : ∀ᶠ i in l, logEnergy (toComplexMeasure (u i)) ≤ c) :
    logEnergy (toComplexMeasure ρ) ≤ c := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hsupp : ∀ ν : ProbabilityMeasure H, toComplexMeasure ν (closedBall (0 : ℂ) R)ᶜ = 0 := fun ν =>
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed ν)
  have hrep : ∀ ν : ProbabilityMeasure H,
      logEnergy (toComplexMeasure ν) =
        ((∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure ν).prod (toComplexMeasure ν)) : ℝ≥0∞) : EReal) -
          (Real.log D : EReal) := fun ν => by
    have := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure ν) (toComplexMeasure ν)
      (hsupp ν) (hsupp ν)
    rwa [mutualLogEnergy_self] at this
  have hsup := lintegral_logKernelENN_eq_iSup_trunc hH hHR ρ
  have hint_eq : ∀ (n : ℕ) (ν : ProbabilityMeasure H),
      ∫ p : ℂ × ℂ, logKernelTrunc D (n : ℝ) p.1 p.2 ∂((toComplexMeasure ν).prod (toComplexMeasure ν)) =
        ∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂(ν.toMeasure.prod ν.toMeasure) := fun n ν => by
    rw [toComplexMeasure_prod_eq_map]
    exact integral_map (continuous_subtype_val.prodMap continuous_subtype_val).aemeasurable
      (continuous_logKernelTrunc D (n : ℝ) hD_pos).aestronglyMeasurable
  have hnn_trunc : ∀ (n : ℕ) (ν : ProbabilityMeasure H),
      0 ≤ ∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂(ν.toMeasure.prod ν.toMeasure) := fun n ν => by
    rw [← hint_eq n ν]
    refine integral_nonneg_of_ae ?_
    have hbd := ae_norm_sub_le_of_support_closedBall (toComplexMeasure ν) (toComplexMeasure ν)
      (hsupp ν) (hsupp ν)
    filter_upwards [hbd] with p hp
    dsimp only [Pi.zero_apply]
    unfold logKernelTrunc
    split_ifs with heq
    · exact Nat.cast_nonneg n
    · refine le_min ?_ (Nat.cast_nonneg n)
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hleD : ‖p.1 - p.2‖ ≤ D := hp.trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
      linarith [Real.log_le_log hpos hleD]
  have h_le_c : ∀ n : ℕ,
      ((ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
        ∂(ρ.toMeasure.prod ρ.toMeasure)) : ℝ≥0∞) : EReal) - (Real.log D : EReal) ≤ c := by
    intro n
    let g : C(H × H, ℝ) :=
      ⟨fun p => logKernelTrunc D (n : ℝ) p.1.1 p.2.1,
        (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
    have hcont : Continuous (fun ν : ProbabilityMeasure H =>
        ∫ p : H × H, g p ∂(ν.toMeasure.prod ν.toMeasure)) :=
      continuous_integral_prod_of_continuous hH g
    have htend : Tendsto (fun i =>
        ∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂((u i).toMeasure.prod (u i).toMeasure))
        l (𝓝 (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1 ∂(ρ.toMeasure.prod ρ.toMeasure))) :=
      (hcont.continuousAt.tendsto).comp hlim
    have hfn_le : ∀ᶠ i in l,
        (((∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure)) - Real.log D : ℝ) : EReal) ≤ c := by
      filter_upwards [hle] with i hi
      refine le_trans ?_ hi
      rw [hrep (u i)]
      have htr_le : ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure)) ≤
          ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure (u i)).prod (toComplexMeasure (u i))) := by
        rw [lintegral_logKernelENN_eq_iSup_trunc hH hHR (u i)]
        exact le_iSup (fun m : ℕ => ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (m : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure))) n
      have h1 : ((ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂((u i).toMeasure.prod (u i).toMeasure)) : ℝ≥0∞) : EReal) =
          ((∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
            ∂((u i).toMeasure.prod (u i).toMeasure) : ℝ) : EReal) :=
        ereal_coe_ennreal_ofReal_eq (hnn_trunc n (u i))
      rw [EReal.coe_sub, ← h1]
      exact ereal_coe_ennreal_sub_le_sub_right htr_le
    have hgoal_eq : ((ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
        ∂(ρ.toMeasure.prod ρ.toMeasure)) : ℝ≥0∞) : EReal) - (Real.log D : EReal) =
        (((∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂(ρ.toMeasure.prod ρ.toMeasure)) - Real.log D : ℝ) : EReal) := by
      rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc n ρ), EReal.coe_sub]
    rw [hgoal_eq]
    cases c using EReal.rec with
    | bot =>
        rcases hfn_le.exists with ⟨i, hi⟩
        exact absurd hi (not_le.mpr (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe r =>
        rw [EReal.coe_le_coe_iff]
        have hfn_r : ∀ᶠ i in l,
            (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
              ∂((u i).toMeasure.prod (u i).toMeasure)) - Real.log D ≤ r :=
          hfn_le.mono fun _ hi => EReal.coe_le_coe_iff.mp hi
        exact le_of_tendsto (htend.sub tendsto_const_nhds) hfn_r
  -- Take supremum over n!
  rw [hrep ρ, hsup]
  cases c using EReal.rec with
  | bot =>
      have := h_le_c 0
      rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc 0 ρ), ← EReal.coe_sub] at this
      exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
      have hsup_le : (⨆ n : ℕ, ENNReal.ofReal (∫ p : H × H, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂(ρ.toMeasure.prod ρ.toMeasure))) ≤ ENNReal.ofReal (r + Real.log D) := by
        refine iSup_le fun n => ?_
        have hn := h_le_c n
        rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc n ρ), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hn
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hle_ereal := ereal_coe_ennreal_sub_le_sub_right (c := Real.log D) hsup_le
      refine hle_ereal.trans ?_
      have hsign : 0 ≤ r + Real.log D := by
        have h0 := h_le_c 0
        rw [ereal_coe_ennreal_ofReal_eq (hnn_trunc 0 ρ), ← EReal.coe_sub, EReal.coe_le_coe_iff] at h0
        linarith [hnn_trunc 0 ρ]
      rw [ereal_coe_ennreal_ofReal_eq hsign, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- Continuity of `w ↦ ∫ x : H, f x ∂(balayageMeasure hH hcap hw)` on `Hᶜ`. -/
theorem continuousOn_balayageIntegral {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    (f : C(H, ℝ)) :
    ContinuousOn (balayageIntegral hH hcap f) Hᶜ := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  intro w₀ hw₀
  have hopen : IsOpen Hᶜ := hH.isClosed.isOpen_compl
  -- Show ContinuousAt at w₀ by showing every net/filter of balayageMeasure converges to ν_{w₀}
  suffices hcont_at : ContinuousAt (balayageIntegral hH hcap f) w₀ from hcont_at.continuousWithinAt
  have hmem_nhds : Hᶜ ∈ 𝓝 w₀ := hopen.mem_nhds hw₀
  -- Define total function ν_map : ℂ → ProbabilityMeasure H agreeing with balayageMeasure on Hᶜ
  let ν₀ := balayageMeasure hH hcap hw₀
  let ν_map : ℂ → ProbabilityMeasure H := fun w =>
    if hw : w ∈ Hᶜ then balayageMeasure hH hcap hw else ν₀
  -- Show Tendsto ν_map (𝓝 w₀) (𝓝 ν₀) using compactness of ProbabilityMeasure H!
  have hν_tend : Tendsto ν_map (𝓝 w₀) (𝓝 ν₀) := by
    refine tendsto_of_unique_clusterPt fun ρ hcl => ?_
    rw [ClusterPt] at hcl
    let l := 𝓝 ρ ⊓ Filter.map ν_map (𝓝 w₀)
    have : l.NeBot := hcl
    -- Pull back along (w, ν_map w) via a filter on ℂ!
    let lW : Filter ℂ := 𝓝 w₀ ⊓ Filter.comap ν_map (𝓝 ρ)
    have : lW.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      rcases Filter.inf_eq_bot_iff.mp hbot with ⟨U, hU, V, hV, hdisj⟩
      rcases Filter.mem_comap.mp hV with ⟨W, hW, hsub⟩
      have h1 : W ∩ ν_map '' U ∈ l := Filter.inter_mem (Filter.mem_inf_of_left hW)
        (Filter.mem_inf_of_right (Filter.image_mem_map hU))
      rcases hcl.nonempty_of_mem h1 with ⟨y, hyW, ⟨w, hwU, rfl⟩⟩
      have : w ∈ U ∩ V := ⟨hwU, hsub hyW⟩
      rw [hdisj] at this
      exact this
    have hW_tend : Tendsto (id : ℂ → ℂ) lW (𝓝 w₀) := tendsto_id.mono_left inf_le_left
    have hν_lW : Tendsto ν_map lW (𝓝 ρ) :=
      Filter.tendsto_comap.mono_left inf_le_right
    -- Show w ↦ ∫ z, log ‖z - w‖ d(ν_map w) tends to ∫ z, log ‖z - w₀‖ dρ along lW!
    have hlog_unif : ∀ ε > 0, ∀ᶠ w in lW, ∀ x : H,
        |Real.log ‖(x : ℂ) - w‖ - Real.log ‖(x : ℂ) - w₀‖| < ε := by
      intro ε hε
      rcases Metric.isOpen_iff.mp hopen w₀ hw₀ with ⟨r, hr, hball⟩
      have hdist_H : ∀ x : H, r ≤ ‖(x : ℂ) - w₀‖ := fun x => by
        by_contra hlt; push Not at hlt
        exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) x.2
      -- For ‖w - w₀‖ < min (r / 2) (r / 2 * (1 - exp (-ε))): |log ‖x - w‖ - log ‖x - w₀‖| < ε
      set δ := min (r / 2) ((r / 2) * (1 - Real.exp (-ε)))
      have hδ_pos : 0 < δ := lt_min (by positivity)
        (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
      have hmem_lW : ball w₀ δ ∈ lW :=
        Filter.mem_inf_of_left (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
      filter_upwards [hmem_lW] with w hw x
      have hww₀ : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hx0 : r ≤ ‖(x : ℂ) - w₀‖ := hdist_H x
      have hxw_pos : 0 < ‖(x : ℂ) - w‖ := by
        have h1 : ‖(x : ℂ) - w₀‖ ≤ ‖(x : ℂ) - w‖ + ‖w - w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [lt_of_lt_of_le hww₀ (min_le_left _ _)]
      have hratio_lo : Real.exp (-ε) < ‖(x : ℂ) - w‖ / ‖(x : ℂ) - w₀‖ := by
        rw [lt_div_iff₀ (by linarith)]
        have h1 : ‖(x : ℂ) - w₀‖ - ‖w - w₀‖ ≤ ‖(x : ℂ) - w‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) w w₀; linarith
        have h2 : ‖w - w₀‖ < ‖(x : ℂ) - w₀‖ * (1 - Real.exp (-ε)) := by
          have hlt := lt_of_lt_of_le hww₀ (min_le_right _ _)
          have hnn : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          nlinarith
        linarith
      have hratio_hi : ‖(x : ℂ) - w‖ / ‖(x : ℂ) - w₀‖ < Real.exp ε := by
        rw [div_lt_iff₀ (by linarith)]
        have h1 : ‖(x : ℂ) - w‖ ≤ ‖(x : ℂ) - w₀‖ + ‖w - w₀‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) w₀ w
          rwa [norm_sub_rev w₀ w] at this
        have hexp_ge : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
          have hpos := Real.exp_pos ε
          rw [Real.exp_neg]
          have : (Real.exp ε - 1) - (1 - (Real.exp ε)⁻¹) = (Real.exp ε - 1) ^ 2 / Real.exp ε := by
            field_simp [hpos.ne']
          linarith [div_nonneg (sq_nonneg (Real.exp ε - 1)) hpos.le]
        have h2 : ‖w - w₀‖ < ‖(x : ℂ) - w₀‖ * (1 - Real.exp (-ε)) := by
          have hlt := lt_of_lt_of_le hww₀ (min_le_right _ _)
          have hnn : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          nlinarith
        nlinarith
      rw [← Real.log_div hxw_pos.ne' (by linarith), abs_lt]
      constructor
      · have := Real.log_lt_log (Real.exp_pos _) hratio_lo; rwa [Real.log_exp] at this
      · have := Real.log_lt_log (div_pos hxw_pos (by linarith)) hratio_hi; rwa [Real.log_exp] at this
    have hcont_log_H : ∀ w' : ℂ, w' ∈ Hᶜ → Continuous (fun x : H => Real.log ‖(x : ℂ) - w'‖) :=
      fun w' hw' => continuous_iff_continuousAt.mpr fun x => by
        have hne : ‖(x : ℂ) - w'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hw' (h ▸ x.2))
        have hnorm : ContinuousAt (fun y : H => ‖(y : ℂ) - w'‖) x :=
          (continuous_subtype_val.continuousAt.sub continuousAt_const).norm
        exact ContinuousAt.comp (g := Real.log) (f := fun y : H => ‖(y : ℂ) - w'‖)
          (Real.continuousAt_log hne) hnorm
    let g₀ : BoundedContinuousFunction H ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x : H => Real.log ‖(x : ℂ) - w₀‖, hcont_log_H w₀ hw₀⟩
    have hint_toC : ∀ (w : ℂ) (σ : ProbabilityMeasure H), w ∈ Hᶜ →
        ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure σ) =
          ∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂σ := fun w σ _ => by
      unfold toComplexMeasure
      exact integral_map continuous_subtype_val.aemeasurable
        (Real.measurable_log.comp (measurable_id.sub measurable_const).norm).aestronglyMeasurable
    have hlog_tend_ν : Tendsto (fun w => ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure (ν_map w)))
        lW (𝓝 (∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ρ))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hweak := Metric.tendsto_nhds.mp
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lW) g₀) (ε / 2) (by positivity)
      have hunif := hlog_unif (ε / 2) (by positivity)
      have hHc : ∀ᶠ w in lW, w ∈ Hᶜ := Filter.mem_inf_of_left hmem_nhds
      filter_upwards [hweak, hunif, hHc] with w hwk hun hw_c
      rw [hint_toC w (ν_map w) hw_c, hint_toC w₀ ρ hw₀]
      have hint_w : Integrable (fun x : H => Real.log ‖(x : ℂ) - w‖) (ν_map w) :=
        (hcont_log_H w hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_0 : Integrable (fun x : H => Real.log ‖(x : ℂ) - w₀‖) (ν_map w) :=
        g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hdiff1 : |(∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂(ν_map w)) -
          (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w))| ≤ ε / 2 := by
        rw [← integral_sub hint_w hint_0, ← Real.norm_eq_abs]
        calc ‖∫ x : H, (Real.log ‖(x : ℂ) - w‖ - Real.log ‖(x : ℂ) - w₀‖) ∂(ν_map w)‖
            ≤ ∫ _x : H, (ε / 2) ∂(ν_map w) :=
              norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs]; exact (hun x).le)
          _ = ε / 2 := by simp
      have hdiff2 : |(∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w)) -
          (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂ρ)| < ε / 2 := by
        simpa [Real.dist_eq, g₀] using hwk
      rw [Real.dist_eq]
      calc |(∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂(ν_map w)) -
            (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂ρ)|
          ≤ |(∫ x : H, Real.log ‖(x : ℂ) - w‖ ∂(ν_map w)) -
              (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w))| +
            |(∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂(ν_map w)) -
              (∫ x : H, Real.log ‖(x : ℂ) - w₀‖ ∂ρ)| := abs_sub_le _ _ _
        _ < ε := by linarith
    have hlog_tend_ν₀ : Tendsto (fun w => ∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure ν₀))
        lW (𝓝 (∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ν₀))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hunif := hlog_unif (ε / 2) (by positivity)
      have hHc : ∀ᶠ w in lW, w ∈ Hᶜ := Filter.mem_inf_of_left hmem_nhds
      filter_upwards [hunif, hHc] with w hun hw_c
      rw [hint_toC w ν₀ hw_c, hint_toC w₀ ν₀ hw₀, Real.dist_eq]
      have hint_w : Integrable (fun x : H => Real.log ‖(x : ℂ) - w‖) ν₀ :=
        (hcont_log_H w hw_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_0 : Integrable (fun x : H => Real.log ‖(x : ℂ) - w₀‖) ν₀ :=
        g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hint_w hint_0, ← Real.norm_eq_abs]
      calc ‖∫ x : H, (Real.log ‖(x : ℂ) - w‖ - Real.log ‖(x : ℂ) - w₀‖) ∂ν₀‖
          ≤ ∫ _x : H, (ε / 2) ∂ν₀ :=
            norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs]; exact (hun x).le)
        _ = ε / 2 := by simp
        _ < ε := by linarith
    -- Deduce balayageEnergy w₀ ρ ≤ balayageEnergy w₀ ν₀!
    have hIν₀_nt : logEnergy (toComplexMeasure ν₀) ≠ ⊤ := logEnergy_balayageMeasure_ne_top hH hcap hw₀
    rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
    have hIν₀_nb : logEnergy (toComplexMeasure ν₀) ≠ ⊥ :=
      logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
        (toComplexMeasure_compl_eq_zero hH.isClosed ν₀))
    set E₀ : ℝ := (logEnergy (toComplexMeasure ν₀)).toReal
    have hE₀_eq : logEnergy (toComplexMeasure ν₀) = (E₀ : EReal) := (EReal.coe_toReal hIν₀_nt hIν₀_nb).symm
    set L_ρ : ℝ := ∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ρ)
    set L_0 : ℝ := ∫ z : ℂ, Real.log ‖z - w₀‖ ∂(toComplexMeasure ν₀)
    have hIρ_le : ∀ ε > 0, logEnergy (toComplexMeasure ρ) ≤ ((E₀ + 2 * (L_0 - L_ρ) + ε : ℝ) : EReal) := by
      intro ε hε
      refine logEnergy_le_liminf hH hν_lW ?_
      have h1 := Metric.tendsto_nhds.mp hlog_tend_ν (ε / 4) (by positivity)
      have h2 := Metric.tendsto_nhds.mp hlog_tend_ν₀ (ε / 4) (by positivity)
      have hHc : ∀ᶠ w in lW, w ∈ Hᶜ := Filter.mem_inf_of_left hmem_nhds
      filter_upwards [h1, h2, hHc] with w hw1 hw2 hw_c
      have hmin_w := balayageMeasure_isMin hH hcap hw_c ν₀
      have hν_eq : ν_map w = balayageMeasure hH hcap hw_c := by simp only [ν_map, hw_c, ↓reduceDIte]
      rw [← hν_eq] at hmin_w
      unfold balayageEnergy at hmin_w
      rw [hE₀_eq, ← EReal.coe_add] at hmin_w
      have hnt_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊤ := by
        rw [hν_eq]; exact logEnergy_balayageMeasure_ne_top hH hcap hw_c
      have hnb_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed (ν_map w)))
      rw [← EReal.coe_toReal hnt_w hnb_w, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_w
      rw [← EReal.coe_toReal hnt_w hnb_w, EReal.coe_le_coe_iff]
      rw [Real.dist_eq, abs_lt] at hw1 hw2
      linarith
    have hIρ_le0 : logEnergy (toComplexMeasure ρ) ≤ ((E₀ + 2 * (L_0 - L_ρ) : ℝ) : EReal) := by
      have hIρ_nt : logEnergy (toComplexMeasure ρ) ≠ ⊤ := by
        intro htop
        have := hIρ_le 1 zero_lt_one
        rw [htop] at this
        exact EReal.coe_ne_top _ (top_unique this)
      have hIρ_nb : logEnergy (toComplexMeasure ρ) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed ρ))
      rw [← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hIρ_le ε hε
      rwa [← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff] at this
    have hmin_ρ : balayageEnergy w₀ ρ ≤ balayageEnergy w₀ ν₀ := by
      unfold balayageEnergy
      rw [hE₀_eq, ← EReal.coe_add]
      have hadd := add_le_add hIρ_le0 (le_refl ((2 * L_ρ : ℝ) : EReal))
      rw [← EReal.coe_add] at hadd
      have heq : E₀ + 2 * (L_0 - L_ρ) + 2 * L_ρ = E₀ + 2 * L_0 := by ring
      rwa [heq] at hadd
    exact eq_balayageMeasure_of_isMin hH hcap hw₀ hmin_ρ
  -- Now apply f ∈ BoundedContinuousFunction H ℝ to hν_tend!
  let bf : BoundedContinuousFunction H ℝ := BoundedContinuousFunction.mkOfCompact f
  have hf_tend : Tendsto (fun w => ∫ x : H, bf x ∂(ν_map w)) (𝓝 w₀) (𝓝 (∫ x : H, bf x ∂ν₀)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend) bf
  rw [ContinuousAt, show balayageIntegral hH hcap f w₀ = ∫ x : H, bf x ∂ν₀ by
    simp only [balayageIntegral, hw₀, ↓reduceDIte, ν₀, bf, BoundedContinuousFunction.mkOfCompact_apply]]
  refine hf_tend.congr' ?_
  filter_upwards [hmem_nhds] with w hw
  simp only [balayageIntegral, ν_map, hw, ↓reduceDIte, bf, BoundedContinuousFunction.mkOfCompact_apply]

/-- **Limit at infinity**: `balayageIntegral hH hcap f w → ∫ f dμ_H` as `‖w‖ → ∞`. -/
theorem tendsto_balayageIntegral_atInfinity {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    (f : C(H, ℝ)) :
    ∀ ε > 0, ∃ M : ℝ, ∀ w : ℂ, M < ‖w‖ →
      |balayageIntegral hH hcap f w -
        ∫ x : H, f x ∂(equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1)| < ε := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let hHne := ((logCap_pos_iff hH).mp hcap).1
  let μ := equilibMeasure hH hHne
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set R₀ := max R 0 + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [le_max_right R (0 : ℝ)]
  have hcompl_gt : ∀ w : ℂ, R₀ < ‖w‖ → w ∈ Hᶜ := fun w hw hwH => by
    have : ‖w‖ ≤ R := by simpa using hHR hwH
    dsimp [R₀] at hw; linarith [le_max_left R (0 : ℝ)]
  let ν_map : ℂ → ProbabilityMeasure H := fun w =>
    if hw : w ∈ Hᶜ then balayageMeasure hH hcap hw else μ
  -- Work along the cocompact / norm-atTop filter `lInf := Filter.comap norm atTop`!
  let lInf : Filter ℂ := Filter.comap (fun w : ℂ => ‖w‖) atTop
  have : lInf.NeBot := Filter.comap_neBot fun t ht => by
    rcases Filter.mem_atTop_sets.mp ht with ⟨M, hM⟩
    refine ⟨((max M 0 : ℝ) : ℂ), hM _ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right M 0)]
    exact le_max_left M 0
  -- Show Tendsto ν_map lInf (𝓝 μ) via compactness of ProbabilityMeasure H!
  have hν_tend : Tendsto ν_map lInf (𝓝 μ) := by
    refine tendsto_of_unique_clusterPt fun ρ hcl => ?_
    let lW : Filter ℂ := lInf ⊓ Filter.comap ν_map (𝓝 ρ)
    have : lW.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      rcases Filter.inf_eq_bot_iff.mp hbot with ⟨U, hU, V, hV, hdisj⟩
      rcases Filter.mem_comap.mp hV with ⟨W, hW, hsub⟩
      have h1 : W ∩ ν_map '' U ∈ 𝓝 ρ ⊓ Filter.map ν_map lInf :=
        Filter.inter_mem (Filter.mem_inf_of_left hW) (Filter.mem_inf_of_right (Filter.image_mem_map hU))
      rcases hcl.nonempty_of_mem h1 with ⟨y, hyW, ⟨w, hwU, rfl⟩⟩
      have : w ∈ U ∩ V := ⟨hwU, hsub hyW⟩
      rw [hdisj] at this; exact this
    have hν_lW : Tendsto ν_map lW (𝓝 ρ) := Filter.tendsto_comap.mono_left inf_le_right
    -- Uniform bound: as ‖w‖ → ∞, sup_{z ∈ H} |log ‖z - w‖ - log ‖w‖| → 0!
    have hlog_unif : ∀ δ > 0, ∀ᶠ w in lW, w ∈ Hᶜ ∧ ∀ z ∈ H, |Real.log ‖z - w‖ - Real.log ‖w‖| < δ := by
      intro δ hδ
      set M_δ := max R₀ ((max R 0 + 1) / (1 - Real.exp (-δ))) + 1
      have hmem : {w : ℂ | M_δ < ‖w‖} ∈ lW := Filter.mem_inf_of_left (Filter.mem_comap.mpr
        ⟨Set.Ioi M_δ, Filter.Ioi_mem_atTop M_δ, fun w hw => hw⟩)
      filter_upwards [hmem] with w hw
      have hwR₀ : R₀ < ‖w‖ := lt_of_le_of_lt (by dsimp [M_δ]; linarith [le_max_left R₀ ((max R 0 + 1) / (1 - Real.exp (-δ)))]) hw
      refine ⟨hcompl_gt w hwR₀, fun z hz => ?_⟩
      have hzR : ‖z‖ ≤ max R 0 := (by simpa using hHR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
      have hw_pos : 0 < ‖w‖ := lt_trans hR₀_pos hwR₀
      have hzw_pos : 0 < ‖z - w‖ := by
        have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
          have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; exact this
        dsimp [R₀] at hwR₀; linarith
      have h1me_pos : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hfrac : ‖z‖ / ‖w‖ < 1 - Real.exp (-δ) := by
        rw [div_lt_iff₀ hw_pos]
        have hM2 : (max R 0 + 1) / (1 - Real.exp (-δ)) < ‖w‖ :=
          lt_of_le_of_lt (by dsimp [M_δ]; linarith [le_max_right R₀ ((max R 0 + 1) / (1 - Real.exp (-δ)))]) hw
        have hmul := (div_lt_iff₀ h1me_pos).mp hM2
        linarith
      have hlo : Real.exp (-δ) < ‖z - w‖ / ‖w‖ := by
        rw [lt_div_iff₀ hw_pos]
        have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
          have := norm_sub_norm_le w z; rw [norm_sub_rev] at this; exact this
        have h2 : ‖z‖ < (1 - Real.exp (-δ)) * ‖w‖ := (div_lt_iff₀ hw_pos).mp hfrac
        nlinarith
      have hhi : ‖z - w‖ / ‖w‖ < Real.exp δ := by
        rw [div_lt_iff₀ hw_pos]
        have h1 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
        have h2 : ‖z‖ < (1 - Real.exp (-δ)) * ‖w‖ := (div_lt_iff₀ hw_pos).mp hfrac
        have hexp_ge : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
          have hpos := Real.exp_pos δ
          rw [Real.exp_neg]
          have : (Real.exp δ - 1) - (1 - (Real.exp δ)⁻¹) = (Real.exp δ - 1) ^ 2 / Real.exp δ := by
            field_simp [hpos.ne']
          linarith [div_nonneg (sq_nonneg (Real.exp δ - 1)) hpos.le]
        nlinarith
      rw [← Real.log_div hzw_pos.ne' hw_pos.ne', abs_lt]
      constructor
      · have := Real.log_lt_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at this
      · have := Real.log_lt_log (div_pos hzw_pos hw_pos) hhi; rwa [Real.log_exp] at this
    -- Prove logEnergy (toComplexMeasure ρ) ≤ robinConst H!
    have hV_nt := ((logCap_pos_iff hH).mp hcap).2
    have hV_nb : robinConst H ≠ ⊥ := robinConst_ne_bot hH.isBounded hH.isClosed
    set V := (robinConst H).toReal
    have hV_eq : robinConst H = (V : EReal) := (EReal.coe_toReal hV_nt hV_nb).symm
    have hIμ_eq : logEnergy (toComplexMeasure μ) = (V : EReal) := by
      rw [logEnergy_equilibMeasure hH hHne, hV_eq]
    have hIρ_le : ∀ δ > 0, logEnergy (toComplexMeasure ρ) ≤ ((V + 4 * δ : ℝ) : EReal) := by
      intro δ hδ
      refine logEnergy_le_liminf hH hν_lW ?_
      filter_upwards [hlog_unif δ hδ] with w ⟨hw_c, hbd⟩
      have hmin_w := balayageMeasure_isMin hH hcap hw_c μ
      have hν_eq : ν_map w = balayageMeasure hH hcap hw_c := by simp only [ν_map, hw_c, ↓reduceDIte]
      rw [← hν_eq] at hmin_w
      unfold balayageEnergy at hmin_w
      have hnt_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊤ := by
        rw [hν_eq]; exact logEnergy_balayageMeasure_ne_top hH hcap hw_c
      have hnb_w : logEnergy (toComplexMeasure (ν_map w)) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed (ν_map w)))
      rw [hIμ_eq, ← EReal.coe_toReal hnt_w hnb_w, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_w
      rw [← EReal.coe_toReal hnt_w hnb_w, EReal.coe_le_coe_iff]
      have hint_diff : ∀ σ : ProbabilityMeasure H,
          |(∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure σ)) - Real.log ‖w‖| ≤ δ := fun σ => by
        have hint_w := integrable_log_norm_sub_of_compl hH hw_c σ
        have hmem : ∀ᵐ z ∂(toComplexMeasure σ), z ∈ H := by
          rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed σ
        have hrew : (∫ z : ℂ, Real.log ‖z - w‖ ∂(toComplexMeasure σ)) - Real.log ‖w‖ =
            ∫ z : ℂ, (Real.log ‖z - w‖ - Real.log ‖w‖) ∂(toComplexMeasure σ) := by
          rw [integral_sub hint_w (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [hrew, ← Real.norm_eq_abs]
        calc ‖∫ z : ℂ, (Real.log ‖z - w‖ - Real.log ‖w‖) ∂(toComplexMeasure σ)‖
            ≤ ∫ _z : ℂ, δ ∂(toComplexMeasure σ) :=
              norm_integral_le_of_norm_le (integrable_const _) (hmem.mono fun z hz => by
                rw [Real.norm_eq_abs]; exact (hbd z hz).le)
          _ = δ := by simp
      have d1 := abs_le.mp (hint_diff (ν_map w))
      have d2 := abs_le.mp (hint_diff μ)
      linarith
    have hIρ_leV : logEnergy (toComplexMeasure ρ) ≤ robinConst H := by
      have hIρ_nt : logEnergy (toComplexMeasure ρ) ≠ ⊤ := by
        intro htop
        have := hIρ_le 1 zero_lt_one
        rw [htop] at this; exact EReal.coe_ne_top _ (top_unique this)
      have hIρ_nb : logEnergy (toComplexMeasure ρ) ≠ ⊥ :=
        logEnergy_ne_bot _ (measure_mono_null (Set.compl_subset_compl.mpr hHR)
          (toComplexMeasure_compl_eq_zero hH.isClosed ρ))
      rw [hV_eq, ← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hIρ_le (ε / 4) (by positivity)
      rw [← EReal.coe_toReal hIρ_nt hIρ_nb, EReal.coe_le_coe_iff] at this
      linarith
    exact eq_of_isMin_logEnergy hH hV_nt (le_antisymm hIρ_leV (iInf_le _ ρ))
      (logEnergy_equilibMeasure hH hHne)
  -- Apply bf to hν_tend!
  intro ε hε
  let bf : BoundedContinuousFunction H ℝ := BoundedContinuousFunction.mkOfCompact f
  have hf_tend := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend) bf) ε hε
  rcases Filter.mem_comap.mp hf_tend with ⟨S, hS, hsub⟩
  rcases Filter.mem_atTop_sets.mp hS with ⟨M, hM⟩
  refine ⟨max M R₀, fun w hw => ?_⟩
  have hw_c : w ∈ Hᶜ := hcompl_gt w (lt_of_le_of_lt (le_max_right M R₀) hw)
  have hw_S : ‖w‖ ∈ S := hM ‖w‖ (le_of_lt (lt_of_le_of_lt (le_max_left M R₀) hw))
  have hdist : dist (∫ x : H, bf x ∂(ν_map w)) (∫ x : H, bf x ∂μ) < ε := hsub hw_S
  simpa only [balayageIntegral, ν_map, hw_c, ↓reduceDIte, bf,
    BoundedContinuousFunction.mkOfCompact_apply, Real.dist_eq] using hdist

/-! ## Section 5: Circle mean value property of balayage and Harnack domination -/

/-- Circle mean value property for `balayageIntegral`: if `closedBall w₀ ρ ⊆ Hᶜ` (`ρ > 0`),
then `circleAverage (balayageIntegral hH hcap f) w₀ ρ = balayageIntegral hH hcap f w₀`. -/
theorem circleAverage_balayageIntegral {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {w₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hcb : closedBall w₀ ρ ⊆ Hᶜ) (f : C(H, ℝ)) :
    circleAverage (balayageIntegral hH hcap f) w₀ ρ = balayageIntegral hH hcap f w₀ := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hw₀ : w₀ ∈ Hᶜ := hcb (mem_closedBall_self hρ.le)
  -- Construct the circle-averaged measure ν_avg on H via Riesz-Markov-Kakutani!
  let Λ : C_c(H, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => circleAverage (balayageIntegral hH hcap g.toContinuousMap) w₀ ρ
      map_add' := fun g₁ g₂ => by
        have hci : ∀ g : C(H, ℝ), CircleIntegrable (balayageIntegral hH hcap g) w₀ ρ := fun g =>
          ((continuousOn_balayageIntegral hH hcap g).mono (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        rw [← circleAverage_fun_add (hci g₁.toContinuousMap) (hci g₂.toContinuousMap)]
        refine circleAverage_congr_sphere fun w hw => ?_
        rw [abs_of_pos hρ] at hw
        have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw)
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        have hi1 : Integrable (fun x : H => g₁ x) (balayageMeasure hH hcap hwc) :=
          g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun x : H => g₂ x) (balayageMeasure hH hcap hwc) :=
          g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact integral_add hi1 hi2
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hrew : circleAverage (balayageIntegral hH hcap (c • g).toContinuousMap) w₀ ρ =
            circleAverage (fun w => c * balayageIntegral hH hcap g.toContinuousMap w) w₀ ρ := by
          refine circleAverage_congr_sphere fun w hw => ?_
          rw [abs_of_pos hρ] at hw
          have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw)
          simp only [balayageIntegral, hwc, ↓reduceDIte]
          change ∫ x : H, c * g x ∂(balayageMeasure hH hcap hwc) =
            c * ∫ x : H, g x ∂(balayageMeasure hH hcap hwc)
          exact integral_const_mul c _
        rw [hrew, circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
          intervalIntegral.integral_const_mul]
        ring
      monotone' := fun g₁ g₂ hle => by
        have hci1 : CircleIntegrable (balayageIntegral hH hcap g₁.toContinuousMap) w₀ ρ :=
          ((continuousOn_balayageIntegral hH hcap g₁.toContinuousMap).mono
            (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        have hci2 : CircleIntegrable (balayageIntegral hH hcap g₂.toContinuousMap) w₀ ρ :=
          ((continuousOn_balayageIntegral hH hcap g₂.toContinuousMap).mono
            (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        dsimp only
        rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on (by positivity) hci1 hci2 fun θ _ => ?_) (by positivity)
        have hwc : circleMap w₀ ρ θ ∈ Hᶜ :=
          hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        have hi1 : Integrable (fun x : H => g₁ x) (balayageMeasure hH hcap hwc) :=
          g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun x : H => g₂ x) (balayageMeasure hH hcap hwc) :=
          g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact integral_mono hi1 hi2 (fun x => hle x) }
  let m_avg : Measure H := RealRMK.rieszMeasure Λ
  have hfin_m : IsFiniteMeasure m_avg := by
    constructor
    let oneC : C_c(H, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
    have hle := RealRMK.rieszMeasure_le_of_eq_one Λ (f := oneC) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hm_int : ∀ g : C(H, ℝ), ∫ x : H, g x ∂m_avg = circleAverage (balayageIntegral hH hcap g) w₀ ρ := by
    intro g
    let gc : C_c(H, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
    exact RealRMK.integral_rieszMeasure Λ gc
  have hm_prob : IsProbabilityMeasure m_avg := by
    constructor
    have h1 := hm_int ⟨fun _ => 1, continuous_const⟩
    have hrhs : circleAverage (balayageIntegral hH hcap ⟨fun _ => 1, continuous_const⟩) w₀ ρ = 1 := by
      have heq : circleAverage (balayageIntegral hH hcap ⟨fun _ => 1, continuous_const⟩) w₀ ρ =
          circleAverage (fun _ => (1 : ℝ)) w₀ ρ := by
        refine circleAverage_congr_sphere fun w hw => ?_
        rw [abs_of_pos hρ] at hw
        have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw)
        simp [balayageIntegral, hwc]
      rw [heq, circleAverage_const]
    dsimp only [ContinuousMap.coe_mk] at h1
    rw [hrhs, integral_const, Measure.real, smul_eq_mul, mul_one] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1
  let ν_avg : ProbabilityMeasure H := ⟨m_avg, hm_prob⟩
  -- Prove ν_avg = balayageMeasure hH hcap hw₀ via energy positivity!
  -- Step A: For any z ∈ H, compute ∫⁻ t, logKernelENN D z t ∂(toComplexMeasure ν_avg) via monotone convergence!
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hsupp : ∀ σ : ProbabilityMeasure H, toComplexMeasure σ (closedBall (0 : ℂ) R)ᶜ = 0 := fun σ =>
    measure_mono_null (Set.compl_subset_compl.mpr hHR) (toComplexMeasure_compl_eq_zero hH.isClosed σ)
  -- Uniform lower bound on U_{ν_w}(z) for (z, w) ∈ H × sphere w₀ ρ
  have hgreen_cont : ContinuousOn (greenFunc hH hcap) Hᶜ := by
    unfold greenFunc
    exact (continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).sub continuousOn_const
  obtain ⟨B_g, hBg⟩ := (isCompact_sphere w₀ ρ).exists_bound_of_continuousOn
    (hgreen_cont.mono (sphere_subset_closedBall.trans hcb))
  have hdist_pos : ∃ δ > 0, ∀ z ∈ H, ∀ w ∈ sphere w₀ ρ, δ ≤ ‖z - w‖ := by
    by_cases hHne : H.Nonempty
    · have hcont_d : ContinuousOn (fun p : ℂ × ℂ => ‖p.1 - p.2‖) (H ×ˢ sphere w₀ ρ) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨⟨z₁, w₁⟩, ⟨hz₁, hw₁⟩, hmin⟩ :=
        (hH.prod (isCompact_sphere w₀ ρ)).exists_isMinOn
          (hHne.prod ⟨circleMap w₀ ρ 0, circleMap_mem_sphere w₀ hρ.le 0⟩) hcont_d
      have hpos : 0 < ‖z₁ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
        hcb (sphere_subset_closedBall hw₁) (h ▸ hz₁))
      exact ⟨‖z₁ - w₁‖, hpos, fun z hz w hw => hmin (Set.mk_mem_prod hz hw)⟩
    · exact ⟨1, zero_lt_one, fun z hz => absurd ⟨z, hz⟩ hHne⟩
  rcases hdist_pos with ⟨δ, hδ_pos, hδ⟩
  set M₀ := Real.log D - Real.log δ + |B_g| + 1
  have hkern_pt : ∀ z ∈ H,
      ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume := by
    intro z hz
    have hsup_eq : ∀ (σ : ProbabilityMeasure H),
        ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure σ) =
          ⨆ n : ℕ, ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure σ)) := by
      intro σ
      have hmem : ∀ᵐ t ∂(toComplexMeasure σ), t ∈ closedBall (0 : ℂ) R := by
        rw [ae_iff]; exact hsupp σ
      have htrunc_nn : ∀ (n : ℕ), ∀ᵐ t ∂(toComplexMeasure σ), 0 ≤ logKernelTrunc D (n : ℝ) z t := fun n => by
        filter_upwards [hmem] with t ht
        unfold logKernelTrunc
        split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          have hpos : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          have hzR : ‖z‖ ≤ R := by simpa using hHR hz
          have htR : ‖t‖ ≤ R := by simpa using ht
          have hleD : ‖z - t‖ ≤ D := (norm_sub_le z t).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
          linarith [Real.log_le_log hpos hleD]
      have hpt_sup : ∀ᵐ t ∂(toComplexMeasure σ),
          logKernelENN D z t = ⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t) := by
        filter_upwards [hmem] with t _
        unfold logKernelENN logKernelTrunc
        split_ifs with heq
        · exact iSup_ofReal_natCast_eq_top.symm
        · refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
          obtain ⟨N, hN⟩ := exists_nat_ge (Real.log D - Real.log ‖z - t‖)
          exact le_iSup_of_le N (by rw [min_eq_left hN])
      have hmono : Monotone (fun (n : ℕ) (t : ℂ) => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t)) := by
        intro m n hmn t
        refine ENNReal.ofReal_le_ofReal ?_
        unfold logKernelTrunc
        split_ifs
        · exact Nat.cast_le.mpr hmn
        · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
      have hmeas : ∀ n : ℕ, Measurable (fun t : ℂ => ENNReal.ofReal (logKernelTrunc D (n : ℝ) z t)) :=
        fun n => ENNReal.measurable_ofReal.comp
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).measurable
      rw [lintegral_congr_ae hpt_sup, lintegral_iSup hmeas hmono]
      congr 1; ext n
      have hint_n : Integrable (fun t : ℂ => logKernelTrunc D (n : ℝ) z t) (toComplexMeasure σ) := by
        have hcont_n : Continuous (fun t : ℂ => logKernelTrunc D (n : ℝ) z t) :=
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_n.continuousOn
        exact Integrable.mono' (integrable_const B) hcont_n.aestronglyMeasurable
          (hmem.mono fun t ht => hB t ht)
      exact (ofReal_integral_eq_lintegral_ofReal hint_n (htrunc_nn n)).symm
    -- Now rewrite LHS via hsup_eq and hm_int!
    rw [hsup_eq ν_avg]
    have hstep_n : ∀ n : ℕ,
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure ν_avg)) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
                (balayageMeasure hH hcap
                  (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_subtype_val)⟩
      have hint_eq_σ : ∀ σ : ProbabilityMeasure H,
          ∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure σ) = ∫ x : H, g_n x ∂σ := fun σ => by
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      rw [hint_eq_σ ν_avg]
      have havg_eq : ∫ x : H, g_n x ∂ν_avg = circleAverage (balayageIntegral hH hcap g_n) w₀ ρ :=
        hm_int g_n
      rw [havg_eq, circleAverage_def, smul_eq_mul,
        intervalIntegral.integral_of_le (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcont_θ : Continuous (fun θ : ℝ => balayageIntegral hH hcap g_n (circleMap w₀ ρ θ)) :=
        (continuousOn_balayageIntegral hH hcap g_n).comp_continuous (continuous_circleMap w₀ ρ)
          (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))
      have hnn_θ : ∀ θ : ℝ, 0 ≤ balayageIntegral hH hcap g_n (circleMap w₀ ρ θ) := fun θ => by
        have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        rw [← hint_eq_σ]
        refine integral_nonneg_of_ae ?_
        have hmem : ∀ᵐ t ∂(toComplexMeasure (balayageMeasure hH hcap hwc)), t ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]; exact hsupp _
        filter_upwards [hmem] with t ht
        dsimp only [Pi.zero_apply]
        unfold logKernelTrunc
        split_ifs with heq
        · exact Nat.cast_nonneg n
        · refine le_min ?_ (Nat.cast_nonneg n)
          have hpos : 0 < ‖z - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
          have hzR : ‖z‖ ≤ R := by simpa using hHR hz
          have htR : ‖t‖ ≤ R := by simpa using ht
          have hleD : ‖z - t‖ ≤ D := (norm_sub_le z t).trans (by dsimp [D]; linarith [le_max_left R (1 : ℝ)])
          linarith [Real.log_le_log hpos hleD]
      rw [ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc (Filter.Eventually.of_forall hnn_θ)]
      congr 1; ext θ
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      simp only [balayageIntegral, hwc, ↓reduceDIte]
      rw [← hint_eq_σ]
    simp_rw [hstep_n]
    rw [← ENNReal.mul_iSup]
    congr 1
    have hmeas_θ : ∀ n : ℕ, Measurable (fun θ : ℝ =>
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
          (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) := by
      intro n
      let g_n : C(H, ℝ) :=
        ⟨fun x => logKernelTrunc D (n : ℝ) z x.1,
          (continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_subtype_val)⟩
      have hrew : (fun θ : ℝ =>
          ∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
            (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) =
          fun θ : ℝ => balayageIntegral hH hcap g_n (circleMap w₀ ρ θ) := by
        ext θ
        have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        simp only [balayageIntegral, hwc, ↓reduceDIte]
        unfold toComplexMeasure
        exact integral_map continuous_subtype_val.aemeasurable
          ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hrew' : (fun θ : ℝ => ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
            (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) =
          fun θ : ℝ => ENNReal.ofReal (balayageIntegral hH hcap g_n (circleMap w₀ ρ θ)) := by
        ext θ; congr 1; exact congr_fun hrew θ
      rw [hrew']
      exact ENNReal.measurable_ofReal.comp
        ((continuousOn_balayageIntegral hH hcap g_n).comp_continuous (continuous_circleMap w₀ ρ)
          (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))).measurable
    have hmono_θ : Monotone (fun (n : ℕ) (θ : ℝ) =>
        ENNReal.ofReal (∫ t : ℂ, logKernelTrunc D (n : ℝ) z t ∂(toComplexMeasure
          (balayageMeasure hH hcap (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) := by
      intro m n hmn θ
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      refine ENNReal.ofReal_le_ofReal ?_
      have hint_k : ∀ k : ℕ, Integrable (fun t : ℂ => logKernelTrunc D (k : ℝ) z t)
          (toComplexMeasure (balayageMeasure hH hcap hwc)) := fun k => by
        have hcont_k : Continuous (fun t : ℂ => logKernelTrunc D (k : ℝ) z t) :=
          (continuous_logKernelTrunc D (k : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_k.continuousOn
        have hmem : ∀ᵐ t ∂(toComplexMeasure (balayageMeasure hH hcap hwc)), t ∈ closedBall (0 : ℂ) R := by
          rw [ae_iff]; exact hsupp _
        exact Integrable.mono' (integrable_const B) hcont_k.aestronglyMeasurable (hmem.mono fun t ht => hB t ht)
      refine integral_mono (hint_k m) (hint_k n) fun t => ?_
      unfold logKernelTrunc
      split_ifs
      · exact Nat.cast_le.mpr hmn
      · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
    rw [← lintegral_iSup hmeas_θ hmono_θ]
    congr 1; ext θ
    exact (hsup_eq _).symm
  -- Step B: Deduce uniform bound on ∫⁻ t, logKernelENN D z t ∂(toComplexMeasure ν_avg) and hence finite energy!
  have hkern_le_M₀ : ∀ z ∈ H, ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) ≤ ENNReal.ofReal M₀ := by
    intro z hz
    rw [hkern_pt z hz]
    have hpt : ∀ θ : ℝ,
        ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
          (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))) ≤ ENNReal.ofReal M₀ := by
      intro θ
      set w := circleMap w₀ ρ θ
      have hw_sph : w ∈ sphere w₀ ρ := circleMap_mem_sphere w₀ hρ.le θ
      have hwc : w ∈ Hᶜ := hcb (sphere_subset_closedBall hw_sph)
      have hzw : z ≠ w := fun h => hwc (h ▸ hz)
      have hge := balayage_potential_ge hH hcap hwc hzw
      have hzR : ‖z‖ ≤ R := by simpa using hHR hz
      have hrep := logPotentialEReal_eq_sub_lintegral_logKernelENN
        (toComplexMeasure (balayageMeasure hH hcap hwc)) (hsupp _) (M := R) hzR
      simp only [max_self, measure_univ, ENNReal.toReal_one, one_mul] at hrep
      have heq_z := (integrable_and_eq_of_logPotentialEReal_ne_bot _ (hsupp _) hge.1).2.2
      rw [heq_z] at hrep
      set Kval := ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap hwc))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hrep
        exact EReal.coe_ne_bot _ hrep
      rw [ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hrep
      have hg_bd : greenFunc hH hcap w ≤ |B_g| := by
        have hb := hBg w hw_sph
        rw [Real.norm_eq_abs] at hb
        exact (le_abs_self _).trans (hb.trans (le_abs_self _))
      have hlog_δ : Real.log δ ≤ Real.log ‖z - w‖ := Real.log_le_log hδ_pos (hδ z hz w hw_sph)
      have hK_real : Kval.toReal ≤ M₀ := by dsimp [M₀]; linarith [hge.2.2]
      calc Kval = ENNReal.ofReal Kval.toReal := (ENNReal.ofReal_toReal hK_nt).symm
        _ ≤ ENNReal.ofReal M₀ := ENNReal.ofReal_le_ofReal hK_real
    calc ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ _θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal M₀ ∂volume := by
            gcongr
            exact hpt _
      _ = ENNReal.ofReal M₀ := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              mul_comm (ENNReal.ofReal M₀), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
              ENNReal.ofReal_one, one_mul]
  have hν_avg_fin : logEnergy (toComplexMeasure ν_avg) ≠ ⊤ := by
    have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure ν_avg)
      (toComplexMeasure ν_avg) (hsupp ν_avg) (hsupp ν_avg)
    rw [mutualLogEnergy_self] at hrep
    rw [hrep]
    have hK_lt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2
        ∂((toComplexMeasure ν_avg).prod (toComplexMeasure ν_avg)) < ⊤ := by
      rw [lintegral_prod _ (measurable_logKernelENN D).aemeasurable]
      have hmem : ∀ᵐ z ∂(toComplexMeasure ν_avg), z ∈ H := by
        rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed ν_avg
      calc ∫⁻ z : ℂ, ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) ∂(toComplexMeasure ν_avg)
          ≤ ∫⁻ _z : ℂ, ENNReal.ofReal M₀ ∂(toComplexMeasure ν_avg) :=
            lintegral_mono_ae (hmem.mono fun z hz => hkern_le_M₀ z hz)
        _ = ENNReal.ofReal M₀ := by rw [lintegral_const, measure_univ, mul_one]
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [ereal_coe_ennreal_eq_toReal hK_lt.ne, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  -- Step C: For EVERY finite-energy σ : ProbabilityMeasure H, mutualLogEnergy σ ν_avg = mutualLogEnergy σ ν_{w₀}!
  have hmut_eq : ∀ σ : ProbabilityMeasure H, logEnergy (toComplexMeasure σ) ≠ ⊤ →
      (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure ν_avg)).toReal =
        (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure (balayageMeasure hH hcap hw₀))).toReal := by
    intro σ hσ_fin
    -- Compute ∫⁻ logKernelENN D ∂(σ × ν_avg) by Tonelli on hkern_pt!
    have hmem_σ : ∀ᵐ z ∂(toComplexMeasure σ), z ∈ H := by
      rw [ae_iff]; exact toComplexMeasure_compl_eq_zero hH.isClosed σ
    have hK_eq_σ : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2
          ∂((toComplexMeasure σ).prod (toComplexMeasure ν_avg)) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
              (toComplexMeasure (balayageMeasure hH hcap
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))))) ∂volume := by
      rw [lintegral_prod _ (measurable_logKernelENN D).aemeasurable]
      have hcongr : ∫⁻ z : ℂ, ∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure ν_avg) ∂(toComplexMeasure σ) =
          ∫⁻ z : ℂ, (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              (∫⁻ t : ℂ, logKernelENN D z t ∂(toComplexMeasure (balayageMeasure hH hcap
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) ∂volume)
            ∂(toComplexMeasure σ) := lintegral_congr_ae (hmem_σ.mono fun z hz => hkern_pt z hz)
      rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      -- Swap z and θ via Tonelli (measurability from iSup of continuous functions!)
      have hmeas_zθ : Measurable (fun p : ℂ × ℝ =>
          ∫⁻ t : ℂ, logKernelENN D p.1 t ∂(toComplexMeasure (balayageMeasure hH hcap
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le p.2)))))) := by
        -- Equal to ⨆ n : ℕ, ENNReal.ofReal (∫ t, logKernelTrunc D n p.1 t ∂ν_{w(p.2)}) on H × ℝ?
        -- Even cleaner: write as ⨆ n : ℕ, ENNReal.ofReal (balayageIntegral ... (g_n p.1) (circleMap w₀ ρ p.2))!
        have hrew_fn : (fun p : ℂ × ℝ =>
            ∫⁻ t : ℂ, logKernelENN D p.1 t ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le p.2)))))) =
            fun p : ℂ × ℝ => ⨆ n : ℕ, ENNReal.ofReal (∫ t : ℂ, max 0 (logKernelTrunc D (n : ℝ) p.1 t)
              ∂(toComplexMeasure (balayageMeasure hH hcap
                (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le p.2)))))) := by
          ext ⟨z, θ⟩
          set νθ := toComplexMeasure (balayageMeasure hH hcap
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))))
          have hpt : ∀ t : ℂ, logKernelENN D z t =
              ⨆ n : ℕ, ENNReal.ofReal (max 0 (logKernelTrunc D (n : ℝ) z t)) := fun t => by
            unfold logKernelENN logKernelTrunc
            split_ifs with heq
            · have : (fun n : ℕ => ENNReal.ofReal (max (0 : ℝ) (n : ℝ))) =
                  fun n : ℕ => ENNReal.ofReal (n : ℝ) := by
                ext n; rw [max_eq_right (Nat.cast_nonneg n)]
              rw [this, iSup_ofReal_natCast_eq_top]
            · refine le_antisymm ?_ (iSup_le fun n => by
                rcases le_total 0 (min (Real.log D - Real.log ‖z - t‖) (n : ℝ)) with h | h
                · rw [max_eq_right h]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
                · rw [max_eq_left h, ENNReal.ofReal_zero]; exact bot_le)
              obtain ⟨N, hN⟩ := exists_nat_ge (Real.log D - Real.log ‖z - t‖)
              refine le_iSup_of_le N ?_
              rw [min_eq_left hN]
              exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
          have hmeas_t : ∀ n : ℕ, Measurable (fun t : ℂ => ENNReal.ofReal (max 0 (logKernelTrunc D (n : ℝ) z t))) :=
            fun n => ENNReal.measurable_ofReal.comp (measurable_const.max
              ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp (continuous_const.prodMk continuous_id)).measurable)
          have hmono_t : Monotone (fun (n : ℕ) (t : ℂ) => ENNReal.ofReal (max 0 (logKernelTrunc D (n : ℝ) z t))) := by
            intro m n hmn t
            refine ENNReal.ofReal_le_ofReal (max_le_max_left 0 ?_)
            unfold logKernelTrunc; split_ifs
            · exact Nat.cast_le.mpr hmn
            · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
          simp_rw [hpt]
          rw [lintegral_iSup hmeas_t hmono_t]
          congr 1; ext n
          have hcont_t : Continuous (fun t : ℂ => max 0 (logKernelTrunc D (n : ℝ) z t)) :=
            continuous_const.max ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
              (continuous_const.prodMk continuous_id))
          have hmem_t : ∀ᵐ t ∂νθ, t ∈ closedBall (0 : ℂ) R := by rw [ae_iff]; exact hsupp _
          obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_t.continuousOn
          have hint_t : Integrable (fun t : ℂ => max 0 (logKernelTrunc D (n : ℝ) z t)) νθ :=
            Integrable.mono' (integrable_const B) hcont_t.aestronglyMeasurable (hmem_t.mono fun t ht => hB t ht)
          exact (ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun _ => le_max_left _ _)).symm
        rw [hrew_fn]
        refine Measurable.iSup fun n => ENNReal.measurable_ofReal.comp ?_
        -- Show (z, θ) ↦ ∫ t, max 0 (logKernelTrunc D n z t) ∂ν_{w(θ)} is jointly continuous!
        refine Continuous.measurable ?_
        rw [continuous_iff_continuousAt]
        rintro ⟨z₁, θ₁⟩
        rw [Metric.continuousAt_iff]
        intro ε hε
        let h_fn : ℂ × H → ℝ := fun p => max 0 (logKernelTrunc D (n : ℝ) p.1 p.2.1)
        have hh_cont : Continuous h_fn :=
          continuous_const.max ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        -- Uniform continuity of z ↦ h_fn (z, ·) on closedBall z₁ 1 × H
        have hunif : ∃ δ₁ > 0, ∀ z : ℂ, dist z z₁ < δ₁ → ∀ x : H,
            |h_fn (z, x) - h_fn (z₁, x)| < ε / 2 := by
          have hcomp : IsCompact (closedBall z₁ 1 ×ˢ (Set.univ : Set H)) :=
            (isCompact_closedBall z₁ 1).prod isCompact_univ
          have huc := hcomp.uniformContinuousOn_of_continuous hh_cont.continuousOn
          rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity) with ⟨δ₁, hδ₁, hδ₁_u⟩
          refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun z hz x => ?_⟩
          have hz_cb : z ∈ closedBall z₁ 1 := by
            rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hz (min_le_right _ _)).le
          have hdist_p : dist (z, x) (z₁, x) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact lt_of_lt_of_le hz (min_le_left _ _)
          simpa [Real.dist_eq] using hδ₁_u (z, x) ⟨hz_cb, trivial⟩ (z₁, x) ⟨mem_closedBall_self zero_le_one, trivial⟩ hdist_p
        rcases hunif with ⟨δ₁, hδ₁, hδ₁_bd⟩
        let g₁ : C(H, ℝ) := ⟨fun x => h_fn (z₁, x), hh_cont.comp (continuous_const.prodMk continuous_id)⟩
        have hθ_cont : Continuous (fun θ : ℝ => balayageIntegral hH hcap g₁ (circleMap w₀ ρ θ)) :=
          (continuousOn_balayageIntegral hH hcap g₁).comp_continuous (continuous_circleMap w₀ ρ)
            (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))
        rcases Metric.continuousAt_iff.mp (hθ_cont.continuousAt (x := θ₁)) (ε / 2) (by positivity) with ⟨δ₂, hδ₂, hδ₂_bd⟩
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨z, θ⟩ hp => ?_⟩
        have hz_d : dist z z₁ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_left _ _))
        have hθ_d : dist θ θ₁ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
        have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
        have hwc₁ := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ₁))
        have hmap_eq : ∀ (z' : ℂ) (θ' : ℝ),
            ∫ t : ℂ, max 0 (logKernelTrunc D (n : ℝ) z' t) ∂(toComplexMeasure (balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ'))))) =
            ∫ x : H, h_fn (z', x) ∂(balayageMeasure hH hcap
              (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ')))) := fun z' θ' => by
          unfold toComplexMeasure
          exact integral_map continuous_subtype_val.aemeasurable
            (continuous_const.max ((continuous_logKernelTrunc D (n : ℝ) hD_pos).comp
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        rw [Real.dist_eq, hmap_eq z θ, hmap_eq z₁ θ₁]
        have hi_z : Integrable (fun x : H => h_fn (z, x)) (balayageMeasure hH hcap hwc) :=
          (hh_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi_z₁ : Integrable (fun x : H => h_fn (z₁, x)) (balayageMeasure hH hcap hwc) :=
          g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hpart1 : |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcap hwc)) -
            (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc))| ≤ ε / 2 := by
          rw [← integral_sub hi_z hi_z₁, ← Real.norm_eq_abs]
          calc ‖∫ x : H, (h_fn (z, x) - h_fn (z₁, x)) ∂(balayageMeasure hH hcap hwc)‖
              ≤ ∫ _x : H, (ε / 2) ∂(balayageMeasure hH hcap hwc) :=
                norm_integral_le_of_norm_le (integrable_const _) (Filter.Eventually.of_forall fun x => by
                  rw [Real.norm_eq_abs]; exact (hδ₁_bd z hz_d x).le)
            _ = ε / 2 := by simp
        have hpart2 : |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc)) -
            (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc₁))| < ε / 2 := by
          have := hδ₂_bd hθ_d
          simp only [balayageIntegral, hwc, hwc₁, ↓reduceDIte, Real.dist_eq] at this
          exact this
        calc |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcap hwc)) -
              (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc₁))|
            ≤ |(∫ x : H, h_fn (z, x) ∂(balayageMeasure hH hcap hwc)) -
                (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc))| +
              |(∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc)) -
                (∫ x : H, h_fn (z₁, x) ∂(balayageMeasure hH hcap hwc₁))| := abs_sub_le _ _ _
          _ < ε := by linarith
      rw [lintegral_lintegral_swap hmeas_zθ.aemeasurable]
      congr 1; ext θ
      exact (lintegral_prod _ (measurable_logKernelENN D).aemeasurable).symm
    -- Now convert both sides of hK_eq_σ to real numbers using mutualLogEnergy_eq_lintegral_logKernelENN!
    have hK_eval : ∀ (τ : ProbabilityMeasure H), logEnergy (toComplexMeasure τ) ≠ ⊤ →
        ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure τ)) =
          ENNReal.ofReal ((mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure τ)).toReal + Real.log D) := by
      intro τ hτ_fin
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ) (toComplexMeasure τ)
        (hsupp σ) (hsupp τ) hσ_fin hτ_fin).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ) (toComplexMeasure τ) (hsupp σ) (hsupp τ)
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ) (toComplexMeasure τ)
        (hsupp σ) (hsupp τ)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure τ))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep
        exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff] at hrep
      have hK_toReal : Kval.toReal = (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure τ)).toReal + Real.log D := by
        linarith
      rw [← hK_toReal, ENNReal.ofReal_toReal hK_nt]
    rw [hK_eval ν_avg hν_avg_fin] at hK_eq_σ
    have hK_θ : ∀ θ : ℝ,
        ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
          (toComplexMeasure (balayageMeasure hH hcap
            (hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))))) =
        ENNReal.ofReal (-(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
          greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) := fun θ => by
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      rw [hK_eval (balayageMeasure hH hcap hwc) (logEnergy_balayageMeasure_ne_top hH hcap hwc),
        mutualLogEnergy_balayage_toReal hH hcap hwc σ hσ_fin]
    simp_rw [hK_θ] at hK_eq_σ
    -- Evaluate the right-hand side via circleAverage_logPotential_off_support!
    have hcont_rhs : Continuous (fun θ : ℝ =>
        -(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
          greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) := by
      have h1 : ContinuousOn (fun w : ℂ =>
          -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) + Real.log D) Hᶜ :=
        (((continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed σ)).sub
          hgreen_cont).neg).add continuousOn_const
      exact h1.comp_continuous (continuous_circleMap w₀ ρ)
        (fun θ => hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ)))
    have hnn_rhs : ∀ θ : ℝ, 0 ≤ -(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
        greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D := fun θ => by
      have hwc := hcb (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hwc)) (hsupp σ) (hsupp _)
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hwc))
        (hsupp σ) (hsupp _) hσ_fin (logEnergy_balayageMeasure_ne_top hH hcap hwc)).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hwc)) (hsupp σ) (hsupp _)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
        (toComplexMeasure (balayageMeasure hH hcap hwc)))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep; exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff, mutualLogEnergy_balayage_toReal hH hcap hwc σ hσ_fin] at hrep
      linarith [ENNReal.toReal_nonneg (a := Kval)]
    rw [← ofReal_integral_eq_lintegral_ofReal hcont_rhs.integrableOn_Ioc (Filter.Eventually.of_forall hnn_rhs),
      ← ENNReal.ofReal_mul (by positivity)] at hK_eq_σ
    have hrhs_ca : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi),
        (-(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
          greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) ∂volume =
        -(logPotential (toComplexMeasure σ) w₀ - greenFunc hH hcap w₀) + Real.log D := by
      have hca : (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi),
          (-(logPotential (toComplexMeasure σ) (circleMap w₀ ρ θ) -
            greenFunc hH hcap (circleMap w₀ ρ θ)) + Real.log D) ∂volume =
          circleAverage (fun w => -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) + Real.log D) w₀ ρ := by
        rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
      rw [hca]
      have hci_σ : CircleIntegrable (logPotential (toComplexMeasure σ)) w₀ ρ :=
        ((continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed σ)).mono
          (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
      have hci_g : CircleIntegrable (greenFunc hH hcap) w₀ ρ :=
        (hgreen_cont.mono (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
      have hci_sub : CircleIntegrable (fun w : ℂ => -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w)) w₀ ρ :=
        (hci_σ.sub hci_g).neg
      have hneg_ca : circleAverage (fun w : ℂ => -(logPotential (toComplexMeasure σ) w - greenFunc hH hcap w)) w₀ ρ =
          -circleAverage (fun w : ℂ => logPotential (toComplexMeasure σ) w - greenFunc hH hcap w) w₀ ρ := by
        simp only [circleAverage_def, smul_eq_mul, intervalIntegral.integral_neg]; ring
      rw [circleAverage_fun_add hci_sub (continuousOn_const.circleIntegrable hρ.le),
        circleAverage_const, hneg_ca, circleAverage_fun_sub hci_σ hci_g]
      have hmvp_σ := circleAverage_logPotential_off_support (toComplexMeasure σ) hHR
        (toComplexMeasure_compl_eq_zero hH.isClosed σ) hρ hcb
      have hmvp_g : circleAverage (greenFunc hH hcap) w₀ ρ = greenFunc hH hcap w₀ := by
        unfold greenFunc
        have hci_μ : CircleIntegrable (logPotential (toComplexMeasure (equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1))) w₀ ρ :=
          ((continuousOn_logPotential_compl hH _ (toComplexMeasure_compl_eq_zero hH.isClosed _)).mono
            (sphere_subset_closedBall.trans hcb)).circleIntegrable hρ.le
        rw [circleAverage_fun_sub hci_μ (continuousOn_const.circleIntegrable hρ.le),
          circleAverage_const, circleAverage_logPotential_off_support _ hHR
            (toComplexMeasure_compl_eq_zero hH.isClosed _) hρ hcb]
      rw [hmvp_σ, hmvp_g]
    rw [hrhs_ca] at hK_eq_σ
    have hnn_lhs : 0 ≤ (mutualLogEnergy (toComplexMeasure σ) (toComplexMeasure ν_avg)).toReal + Real.log D := by
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ)
        (toComplexMeasure ν_avg) (hsupp σ) (hsupp ν_avg)
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ) (toComplexMeasure ν_avg)
        (hsupp σ) (hsupp ν_avg) hσ_fin hν_avg_fin).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ) (toComplexMeasure ν_avg) (hsupp σ) (hsupp ν_avg)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod (toComplexMeasure ν_avg))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep; exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff] at hrep
      linarith [ENNReal.toReal_nonneg (a := Kval)]
    have hnn_rhs0 : 0 ≤ -(logPotential (toComplexMeasure σ) w₀ - greenFunc hH hcap w₀) + Real.log D := by
      have h1 := congr_arg ENNReal.toReal hK_eq_σ
      rw [ENNReal.toReal_ofReal hnn_lhs] at h1
      by_contra hneg
      push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero] at h1
      -- Wait: if rhs < 0, then Kval = 0, contradiction only if lhs > 0; wait we know rhs ≥ 0 directly!
      have hrep := mutualLogEnergy_eq_lintegral_logKernelENN (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hw₀)) (hsupp σ) (hsupp _)
      have hmut_nt := (mutualLogEnergy_ne_top_and_le (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hw₀))
        (hsupp σ) (hsupp _) hσ_fin (logEnergy_balayageMeasure_ne_top hH hcap hw₀)).1
      have hmut_nb := mutualLogEnergy_ne_bot (toComplexMeasure σ)
        (toComplexMeasure (balayageMeasure hH hcap hw₀)) (hsupp σ) (hsupp _)
      set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure σ).prod
        (toComplexMeasure (balayageMeasure hH hcap hw₀)))
      have hK_nt : Kval ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hrep; exact hmut_nt hrep
      rw [← EReal.coe_toReal hmut_nt hmut_nb, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff, mutualLogEnergy_balayage_toReal hH hcap hw₀ σ hσ_fin] at hrep
      linarith [ENNReal.toReal_nonneg (a := Kval)]
    have htoReal := congr_arg ENNReal.toReal hK_eq_σ
    rw [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs0] at htoReal
    rw [mutualLogEnergy_balayage_toReal hH hcap hw₀ σ hσ_fin]
    linarith
  -- Step D: Plug σ = ν_avg and σ = ν_{w₀} into hmut_eq and apply eq_of_energy_diff_eq_zero!
  let ν₀ := balayageMeasure hH hcap hw₀
  have hν₀_fin := logEnergy_balayageMeasure_ne_top hH hcap hw₀
  have h1 := hmut_eq ν_avg hν_avg_fin
  have h2 := hmut_eq ν₀ hν₀_fin
  have hsym : (mutualLogEnergy (toComplexMeasure ν₀) (toComplexMeasure ν_avg)).toReal =
      (mutualLogEnergy (toComplexMeasure ν_avg) (toComplexMeasure ν₀)).toReal := by
    have hsym_er : mutualLogEnergy (toComplexMeasure ν₀) (toComplexMeasure ν_avg) =
        mutualLogEnergy (toComplexMeasure ν_avg) (toComplexMeasure ν₀) := by
      unfold mutualLogEnergy
      have hswap : ∀ f : ℂ → ℂ → ℝ≥0∞, Measurable (fun p : ℂ × ℂ => f p.1 p.2) →
          (∀ x y, f x y = f y x) →
          ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure ν₀).prod (toComplexMeasure ν_avg)) =
          ∫⁻ p : ℂ × ℂ, f p.1 p.2 ∂((toComplexMeasure ν_avg).prod (toComplexMeasure ν₀)) := by
        intro f hf hfs
        rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.aemeasurable,
          lintegral_lintegral_swap hf.aemeasurable]
        congr 1; ext x; congr 1; ext y; exact hfs y x
      rw [hswap logInvPosENN measurable_logInvPosENN (fun x y => by
            by_cases h : x = y <;> simp [logInvPosENN, h, eq_comm, norm_sub_rev]),
        hswap logPosENN measurable_logPosENN (fun x y => by unfold logPosENN; rw [norm_sub_rev])]
    rw [hsym_er]
  have hdiff0 : (logEnergy (toComplexMeasure ν_avg)).toReal + (logEnergy (toComplexMeasure ν₀)).toReal -
      2 * (mutualLogEnergy (toComplexMeasure ν_avg) (toComplexMeasure ν₀)).toReal = 0 := by
    rw [← mutualLogEnergy_self (toComplexMeasure ν_avg), ← mutualLogEnergy_self (toComplexMeasure ν₀)]
    linarith
  have hC_eq : toComplexMeasure ν_avg = toComplexMeasure ν₀ :=
    eq_of_energy_diff_eq_zero (toComplexMeasure ν_avg) (toComplexMeasure ν₀)
      (hsupp ν_avg) (hsupp ν₀) hν_avg_fin hν₀_fin hdiff0
  have hν_eq : ν_avg = ν₀ := toComplexMeasure_injective hH.isClosed hC_eq
  have hfinal := hm_int f
  rw [show ∫ x : H, f x ∂m_avg = ∫ x : H, f x ∂ν_avg from rfl, hν_eq] at hfinal
  rw [← hfinal]
  simp only [balayageIntegral, hw₀, ↓reduceDIte, ν₀]

/-- **Lemma 2.1 (Harnack Domination for Balayage Measures)**:
If `H ⊆ ball 0 r` (`r > 0`), `r < ‖w‖`, and `f ∈ C(H, ℝ)` is nonnegative, then
`∫ f dν_w ≤ ((‖w‖ + r) / (‖w‖ - r)) * ∫ f dμ_H`. -/
theorem harnack_balayage {H : Set ℂ} (hH : IsCompact H) (hcap : 0 < logCap H)
    {r : ℝ} (hr : 0 < r) (hHr : H ⊆ ball (0 : ℂ) r)
    {w : ℂ} (hw : r < ‖w‖) {f : C(H, ℝ)} (hf : ∀ x : H, 0 ≤ f x) :
    have hw_c : w ∈ Hᶜ := fun hwH => by
      have : ‖w‖ < r := by simpa using hHr hwH
      linarith
    ∫ x : H, f x ∂(balayageMeasure hH hcap hw_c) ≤
      ((‖w‖ + r) / (‖w‖ - r)) * ∫ x : H, f x ∂(equilibMeasure hH ((logCap_pos_iff hH).mp hcap).1) := by
  intro hw_c
  have hsub_compl : {z : ℂ | r < ‖z‖} ⊆ Hᶜ := fun z hz hzH => by
    have hz' : r < ‖z‖ := hz
    have : ‖z‖ < r := by simpa using hHr hzH
    linarith
  have hbound := harnack_at_infinity_of_circleMVP hr
    ((continuousOn_balayageIntegral hH hcap f).mono hsub_compl)
    (fun z hz => by
      have hzc : z ∈ Hᶜ := hsub_compl hz
      simp only [balayageIntegral, hzc, ↓reduceDIte]
      exact integral_nonneg hf)
    (fun z hz => by
      have hopen : IsOpen {x : ℂ | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      rcases Metric.isOpen_iff.mp hopen z hz with ⟨ρ₀, hρ₀, hbz⟩
      refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
      have hcb_out : closedBall z ρ ⊆ {x : ℂ | r < ‖x‖} := (closedBall_subset_ball hρ.2).trans hbz
      exact ⟨fun x hx => hcb_out hx,
        circleAverage_balayageIntegral hH hcap hρ.1 (hcb_out.trans hsub_compl) f⟩)
    (tendsto_balayageIntegral_atInfinity hH hcap f)
    hw
  simpa only [balayageIntegral, hw_c, ↓reduceDIte] using hbound

end Jsp0863
