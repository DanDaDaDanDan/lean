import Jsp0863.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Polynomial

/-!
# Harmonic Polynomials Positive Outside a Thin Corridor (Section 3 of Tzachristas 2026)

Proves Lemma 3.1 (`exists_corridor_poly`):
For any compact full set `H ⊂ ℂ` with `volume H > 0`, any probability measure `μ`
supported on `H`, and any `η > 0`, there exist a nonempty compact set `E ⊆ H`
and a complex polynomial `P : Polynomial ℂ` such that:
- `volume (H \ E) < ENNReal.ofReal η`,
- `∫ z, P.eval z ∂(toComplexMeasure μ) = 1`,
- `∀ z ∈ E, ‖P.eval z‖ < 1 / 2`.
-/

open scoped ENNReal NNReal Topology CompactlySupported Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Jordan decomposition of a bounded real-linear functional on `C(E, ℝ)` -/

section JordanRiesz

variable {E : Type*} [TopologicalSpace E] [CompactSpace E]

/-- Positive part on the nonnegative cone: `Φ⁺(f) = sup {Φ(g) | 0 ≤ g ≤ f}`. -/
private noncomputable def posPartCone (Φ : C(E, ℝ) →L[ℝ] ℝ) (f : C(E, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g : C(E, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ r = Φ g}

private lemma posPartCone_bddAbove (Φ : C(E, ℝ) →L[ℝ] ℝ) (f : C(E, ℝ)) :
    BddAbove {r : ℝ | ∃ g : C(E, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ r = Φ g} := by
  refine ⟨‖Φ‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hg0, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    rw [Real.norm_of_nonneg (hg0 x)]
    exact (hgf x).trans ((le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x))
  calc Φ g ≤ |Φ g| := le_abs_self _
    _ = ‖Φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
    _ ≤ ‖Φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgn (norm_nonneg Φ)

private lemma posPartCone_nonneg (Φ : C(E, ℝ) →L[ℝ] ℝ) {f : C(E, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ posPartCone Φ f := by
  refine le_csSup_of_le (posPartCone_bddAbove Φ f) ⟨0, fun _ => le_rfl, hf, by simp⟩ le_rfl

private lemma le_posPartCone (Φ : C(E, ℝ) →L[ℝ] ℝ) {f : C(E, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    Φ f ≤ posPartCone Φ f :=
  le_csSup (posPartCone_bddAbove Φ f) ⟨f, hf, fun _ => le_rfl, rfl⟩

private lemma posPartCone_add (Φ : C(E, ℝ) →L[ℝ] ℝ) {f₁ f₂ : C(E, ℝ)}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) :
    posPartCone Φ (f₁ + f₂) = posPartCone Φ f₁ + posPartCone Φ f₂ := by
  apply le_antisymm
  · refine csSup_le ⟨0, 0, fun _ => le_rfl, fun x => add_nonneg (hf₁ x) (hf₂ x), by simp⟩ ?_
    rintro r ⟨g, hg0, hgle, rfl⟩
    let g₁ : C(E, ℝ) := ⟨fun x => min (g x) (f₁ x), g.continuous.min f₁.continuous⟩
    let g₂ : C(E, ℝ) := g - g₁
    have hg₁0 : ∀ x, 0 ≤ g₁ x := fun x => le_min (hg0 x) (hf₁ x)
    have hg₁le : ∀ x, g₁ x ≤ f₁ x := fun x => min_le_right _ _
    have hg₂0 : ∀ x, 0 ≤ g₂ x := fun x => sub_nonneg.mpr (min_le_left _ _)
    have hg₂le : ∀ x, g₂ x ≤ f₂ x := fun x => by
      change g x - min (g x) (f₁ x) ≤ f₂ x
      have hx : g x ≤ f₁ x + f₂ x := hgle x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ x
      · rw [min_eq_right h]; linarith
    have hsum : g = g₁ + g₂ := by ext x; simp [g₂]
    rw [hsum, map_add]
    exact add_le_add
      (le_csSup (posPartCone_bddAbove Φ f₁) ⟨g₁, hg₁0, hg₁le, rfl⟩)
      (le_csSup (posPartCone_bddAbove Φ f₂) ⟨g₂, hg₂0, hg₂le, rfl⟩)
  · -- Additivity from below
    have h1 : ∀ r₁ ∈ {r : ℝ | ∃ g : C(E, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f₁ x) ∧ r = Φ g},
        r₁ + posPartCone Φ f₂ ≤ posPartCone Φ (f₁ + f₂) := by
      rintro r₁ ⟨g₁, hg₁0, hg₁le, rfl⟩
      rw [← le_sub_iff_add_le']
      refine csSup_le ⟨0, 0, fun _ => le_rfl, hf₂, by simp⟩ ?_
      rintro r₂ ⟨g₂, hg₂0, hg₂le, rfl⟩
      rw [le_sub_iff_add_le']
      refine le_csSup (posPartCone_bddAbove Φ (f₁ + f₂))
        ⟨g₁ + g₂, fun x => add_nonneg (hg₁0 x) (hg₂0 x), fun x => add_le_add (hg₁le x) (hg₂le x),
          by rw [map_add]⟩
    rw [← le_sub_iff_add_le]
    refine csSup_le ⟨0, 0, fun _ => le_rfl, hf₁, by simp⟩ ?_
    intro r₁ hr₁
    rw [le_sub_iff_add_le]
    exact h1 r₁ hr₁

private lemma posPartCone_smul (Φ : C(E, ℝ) →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c)
    {f : C(E, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    posPartCone Φ (c • f) = c * posPartCone Φ f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine csSup_le ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, by simp⟩ ?_
      rintro r ⟨g, hg0, hgle, rfl⟩
      have hg : g = 0 := by ext x; exact le_antisymm (hgle x) (hg0 x)
      simp [hg]
    · exact posPartCone_nonneg Φ (fun _ => le_rfl)
  · apply le_antisymm
    · refine csSup_le ⟨0, 0, fun _ => le_rfl, fun x => mul_nonneg hc (hf x), by simp⟩ ?_
      rintro r ⟨g, hg0, hgle, rfl⟩
      have h1 : Φ (c⁻¹ • g) ≤ posPartCone Φ f :=
        le_csSup (posPartCone_bddAbove Φ f)
          ⟨c⁻¹ • g, fun x => mul_nonneg (inv_nonneg.mpr hc) (hg0 x),
           fun x => by
             change c⁻¹ * g x ≤ f x
             rw [inv_mul_le_iff₀ hc_pos]
             exact hgle x, rfl⟩
      rw [map_smul, smul_eq_mul] at h1
      have := mul_le_mul_of_nonneg_left h1 hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le ⟨0, 0, fun _ => le_rfl, hf, by simp⟩ ?_
      rintro r ⟨g, hg0, hgle, rfl⟩
      rw [le_div_iff₀' hc_pos]
      refine le_csSup (posPartCone_bddAbove Φ (c • f))
        ⟨c • g, fun x => mul_nonneg hc (hg0 x), fun x => mul_le_mul_of_nonneg_left (hgle x) hc,
          by rw [map_smul, smul_eq_mul]⟩

/-- Jordan representation of a continuous complex-linear functional on `C(E, ℂ)` as a
complex linear combination of four finite Borel measures on `E`. -/
lemma riesz_complex_functional [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℂ C(E, ℂ)) :
    ∃ (ν₁ ν₂ ν₃ ν₄ : Measure E) (_ : IsFiniteMeasure ν₁) (_ : IsFiniteMeasure ν₂)
      (_ : IsFiniteMeasure ν₃) (_ : IsFiniteMeasure ν₄),
      ∀ g : C(E, ℂ),
        L g = (∫ x : E, g x ∂ν₁) - (∫ x : E, g x ∂ν₂) +
          Complex.I * ((∫ x : E, g x ∂ν₃) - (∫ x : E, g x ∂ν₄)) := by
  have hreal : ∀ Φ : C(E, ℝ) →L[ℝ] ℝ,
      ∃ (μ₁ μ₂ : Measure E) (_ : IsFiniteMeasure μ₁) (_ : IsFiniteMeasure μ₂),
        ∀ f : C(E, ℝ), Φ f = (∫ x : E, f x ∂μ₁) - (∫ x : E, f x ∂μ₂) := by
    intro Φ
    let posF : C(E, ℝ) → C(E, ℝ) := fun f => ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩
    let negF : C(E, ℝ) → C(E, ℝ) := fun f => ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩
    let Pfun : C(E, ℝ) → ℝ := fun f => posPartCone Φ (posF f) - posPartCone Φ (negF f)
    have hP_pos : ∀ f : C(E, ℝ), (∀ x, 0 ≤ f x) → Pfun f = posPartCone Φ f := by
      intro f hf
      have h1 : posF f = f := by ext x; exact max_eq_left (hf x)
      have h2 : negF f = 0 := by ext x; exact max_eq_right (neg_nonpos.mpr (hf x))
      have h0 : posPartCone Φ 0 = 0 := by
        have := posPartCone_smul Φ (c := (0 : ℝ)) le_rfl (f := (0 : C(E, ℝ))) (fun _ => le_rfl)
        simpa using this
      dsimp [Pfun]; rw [h1, h2, h0, sub_zero]
    have hP_add : ∀ f₁ f₂ : C(E, ℝ), Pfun (f₁ + f₂) = Pfun f₁ + Pfun f₂ := by
      intro f₁ f₂
      have heq : posF (f₁ + f₂) + (negF f₁ + negF f₂) = (posF f₁ + posF f₂) + negF (f₁ + f₂) := by
        ext x
        change max (f₁ x + f₂ x) 0 + (max (-f₁ x) 0 + max (-f₂ x) 0) =
          (max (f₁ x) 0 + max (f₂ x) 0) + max (-(f₁ x + f₂ x)) 0
        have hdecomp : ∀ a : ℝ, max a 0 - max (-a) 0 = a := fun a => by
          rcases le_total 0 a with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
        linarith [hdecomp (f₁ x), hdecomp (f₂ x), hdecomp (f₁ x + f₂ x)]
      have h1 := congr_arg (posPartCone Φ) heq
      rw [posPartCone_add Φ (fun _ => le_max_right _ _) (fun x => add_nonneg (le_max_right _ _) (le_max_right _ _)),
          posPartCone_add Φ (fun _ => le_max_right _ _) (fun _ => le_max_right _ _),
          posPartCone_add Φ (fun x => add_nonneg (le_max_right _ _) (le_max_right _ _)) (fun _ => le_max_right _ _),
          posPartCone_add Φ (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)] at h1
      dsimp [Pfun]; linarith
    have hP_smul : ∀ (c : ℝ) (f : C(E, ℝ)), Pfun (c • f) = c * Pfun f := by
      intro c f
      rcases le_total 0 c with hc | hc
      · have h1 : posF (c • f) = c • posF f := by
          ext x; change max (c * f x) 0 = c * max (f x) 0
          rw [mul_max_of_nonneg _ _ hc, mul_zero]
        have h2 : negF (c • f) = c • negF f := by
          ext x; change max (-(c * f x)) 0 = c * max (-f x) 0
          rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_neg]
        dsimp [Pfun]
        rw [h1, h2, posPartCone_smul Φ hc (fun _ => le_max_right _ _),
            posPartCone_smul Φ hc (fun _ => le_max_right _ _)]
        ring
      · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
        have h1 : posF (c • f) = (-c) • negF f := by
          ext x; change max (c * f x) 0 = (-c) * max (-f x) 0
          rw [mul_max_of_nonneg _ _ hc', mul_zero, neg_mul_neg]
        have h2 : negF (c • f) = (-c) • posF f := by
          ext x; change max (-(c * f x)) 0 = (-c) * max (f x) 0
          rw [mul_max_of_nonneg _ _ hc', mul_zero, neg_mul]
        dsimp [Pfun]
        rw [h1, h2, posPartCone_smul Φ hc' (fun _ => le_max_right _ _),
            posPartCone_smul Φ hc' (fun _ => le_max_right _ _)]
        ring
    let Λ₁ : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f => Pfun f.toContinuousMap
        map_add' := fun f₁ f₂ => hP_add f₁.toContinuousMap f₂.toContinuousMap
        map_smul' := fun c f => by
          have heq : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
          simp only [RingHom.id_apply, smul_eq_mul, heq]
          exact hP_smul c f.toContinuousMap
        monotone' := fun f₁ f₂ hle => by
          have hdiff : Pfun (f₂.toContinuousMap - f₁.toContinuousMap) =
              Pfun f₂.toContinuousMap - Pfun f₁.toContinuousMap := by
            have := hP_add f₁.toContinuousMap (f₂.toContinuousMap - f₁.toContinuousMap)
            rw [add_sub_cancel] at this; linarith
          have hnn : 0 ≤ Pfun (f₂.toContinuousMap - f₁.toContinuousMap) := by
            rw [hP_pos _ (fun x => sub_nonneg.mpr (hle x))]
            exact posPartCone_nonneg Φ (fun x => sub_nonneg.mpr (hle x))
          linarith }
    let Λ₂ : C_c(E, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f => Pfun f.toContinuousMap - Φ f.toContinuousMap
        map_add' := fun f₁ f₂ => by
          change Pfun (f₁.toContinuousMap + f₂.toContinuousMap) -
              Φ (f₁.toContinuousMap + f₂.toContinuousMap) = _
          rw [hP_add, map_add]; ring
        map_smul' := fun c f => by
          have heq : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
          simp only [RingHom.id_apply, smul_eq_mul, heq]
          rw [hP_smul, map_smul, smul_eq_mul]; ring
        monotone' := fun f₁ f₂ hle => by
          have hdiff : Pfun (f₂.toContinuousMap - f₁.toContinuousMap) -
              Φ (f₂.toContinuousMap - f₁.toContinuousMap) =
              (Pfun f₂.toContinuousMap - Φ f₂.toContinuousMap) -
              (Pfun f₁.toContinuousMap - Φ f₁.toContinuousMap) := by
            have h1 := hP_add f₁.toContinuousMap (f₂.toContinuousMap - f₁.toContinuousMap)
            rw [add_sub_cancel] at h1
            rw [map_sub]; linarith
          have hnn_f : ∀ x : E, 0 ≤ (f₂.toContinuousMap - f₁.toContinuousMap) x :=
            fun x => sub_nonneg.mpr (hle x)
          have hnn : 0 ≤ Pfun (f₂.toContinuousMap - f₁.toContinuousMap) -
              Φ (f₂.toContinuousMap - f₁.toContinuousMap) := by
            rw [hP_pos _ hnn_f]
            linarith [le_posPartCone Φ hnn_f]
          linarith }
    let μ₁ := RealRMK.rieszMeasure Λ₁
    let μ₂ := RealRMK.rieszMeasure Λ₂
    have hfin₁ : IsFiniteMeasure μ₁ := by
      constructor
      let oneC : C_c(E, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λ₁ (f := oneC) (fun _ => zero_le_one)
        isCompact_univ (fun _ _ => rfl)
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hfin₂ : IsFiniteMeasure μ₂ := by
      constructor
      let oneC : C_c(E, ℝ) := ⟨⟨fun _ => 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λ₂ (f := oneC) (fun _ => zero_le_one)
        isCompact_univ (fun _ _ => rfl)
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    refine ⟨μ₁, μ₂, hfin₁, hfin₂, fun f => ?_⟩
    let fc : C_c(E, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
    have h1 : ∫ x : E, f x ∂μ₁ = Λ₁ fc := RealRMK.integral_rieszMeasure Λ₁ fc
    have h2 : ∫ x : E, f x ∂μ₂ = Λ₂ fc := RealRMK.integral_rieszMeasure Λ₂ fc
    rw [h1, h2]
    change Φ f = Pfun f - (Pfun f - Φ f)
    ring
  -- Embed C(E, ℝ) into C(E, ℂ)
  let emb : C(E, ℝ) →L[ℝ] C(E, ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ E
  let Φ_re : C(E, ℝ) →L[ℝ] ℝ := Complex.reCLM.comp ((L.restrictScalars ℝ).comp emb)
  let Φ_im : C(E, ℝ) →L[ℝ] ℝ := Complex.imCLM.comp ((L.restrictScalars ℝ).comp emb)
  obtain ⟨ν₁, ν₂, h1, h2, hre⟩ := hreal Φ_re
  obtain ⟨ν₃, ν₄, h3, h4, him⟩ := hreal Φ_im
  refine ⟨ν₁, ν₂, ν₃, ν₄, h1, h2, h3, h4, fun g => ?_⟩
  let gre : C(E, ℝ) := ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(E, ℝ) := ⟨fun x => (g x).im, Complex.continuous_im.comp g.continuous⟩
  have hg_split : g = emb gre + Complex.I • emb gim := by
    ext x
    change g x = ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hL_real : ∀ f : C(E, ℝ),
      L (emb f) = (((∫ x : E, f x ∂ν₁) - (∫ x : E, f x ∂ν₂) : ℝ) : ℂ) +
        Complex.I * (((∫ x : E, f x ∂ν₃) - (∫ x : E, f x ∂ν₄) : ℝ) : ℂ) := by
    intro f
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      exact hre f
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      exact him f
  have hint_c : ∀ (ν : Measure E) [IsFiniteMeasure ν],
      ∫ x : E, g x ∂ν = ((∫ x : E, gre x ∂ν : ℝ) : ℂ) + Complex.I * ((∫ x : E, gim x ∂ν : ℝ) : ℂ) := by
    intro ν _
    have hgre_int : Integrable (fun x : E => gre x) ν :=
      gre.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgim_int : Integrable (fun x : E => gim x) ν :=
      gim.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : Integrable (fun x : E => (gre x : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp hgre_int
    have h2 : Integrable (fun x : E => Complex.I * (gim x : ℂ)) ν :=
      (Complex.ofRealCLM.integrable_comp hgim_int).const_mul Complex.I
    have hpt : (fun x : E => g x) = fun x : E => (gre x : ℂ) + Complex.I * (gim x : ℂ) := by
      ext x; dsimp [gre, gim]; rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hpt, integral_add h1 h2, integral_const_mul]
    congr 1
    · exact Complex.ofRealCLM.integral_comp_comm hgre_int
    · congr 1
      exact Complex.ofRealCLM.integral_comp_comm hgim_int
  rw [hint_c ν₁, hint_c ν₂, hint_c ν₃, hint_c ν₄, hg_split, map_add, map_smul, smul_eq_mul,
    hL_real gre, hL_real gim]
  push_cast
  ring

end JordanRiesz

/-! ## Cauchy transforms of compactly supported finite Borel measures -/

/-- Cauchy transform `C_ν(w) = ∫ (w - z)⁻¹ dν(z)`. -/
noncomputable def cauchyTransform (ν : Measure ℂ) (w : ℂ) : ℂ :=
  ∫ z : ℂ, (w - z)⁻¹ ∂ν

/-- Analyticity of the Cauchy transform off the compact support `S`. -/
lemma analyticOnNhd_cauchyTransform {S : Set ℂ} (hS : IsCompact S)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hsupp : ν Sᶜ = 0) :
    AnalyticOnNhd ℂ (cauchyTransform ν) Sᶜ := by
  intro w₀ hw₀
  have hopen : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  rcases Metric.isOpen_iff.mp hopen w₀ hw₀ with ⟨r, hr, hball⟩
  -- For w ∈ ball w₀ (r / 2) and z ∈ S, ‖w₀ - z‖ ≥ r so ‖w - w₀‖ / ‖w₀ - z‖ < 1/2
  have hdist : ∀ z ∈ S, r ≤ ‖w₀ - z‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt) hz
  let c : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * ∫ z : ℂ, ((w₀ - z)⁻¹) ^ (n + 1) ∂ν
  have hmem_S : ∀ᵐ z ∂ν, z ∈ S := by rwa [ae_iff]
  have hint_n : ∀ n : ℕ, Integrable (fun z : ℂ => ((w₀ - z)⁻¹) ^ (n + 1)) ν := by
    intro n
    refine Integrable.mono' (integrable_const ((r⁻¹) ^ (n + 1))) ?_ ?_
    · exact (by fun_prop : Measurable fun z : ℂ => ((w₀ - z)⁻¹) ^ (n + 1)).aestronglyMeasurable
    · filter_upwards [hmem_S] with z hz
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        (inv_anti₀ hr (hdist z hz)) (n + 1)
  have hseries : HasFPowerSeriesOnBall (cauchyTransform ν)
      (FormalMultilinearSeries.ofScalars ℂ c) w₀ (ENNReal.ofReal (r / 2)) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
    · -- Radius ≥ r / 2
      refine FormalMultilinearSeries.le_radius_of_bound _ ((ν Set.univ).toReal * r⁻¹) fun n => ?_
      have hnorm_c : ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
        change ‖c n • (List.ofFn m).prod‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
        rw [smul_eq_mul, norm_mul, List.prod_ofFn, norm_prod]
      have hcn : ‖c n‖ ≤ (ν Set.univ).toReal * (r⁻¹) ^ (n + 1) := by
        dsimp [c]
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        calc ‖∫ z : ℂ, ((w₀ - z)⁻¹) ^ (n + 1) ∂ν‖
            ≤ ∫ _z : ℂ, (r⁻¹) ^ (n + 1) ∂ν := by
              refine norm_integral_le_of_norm_le (integrable_const _) ?_
              filter_upwards [hmem_S] with z hz
              rw [norm_pow, norm_inv]
              exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hr (hdist z hz)) _
          _ = (ν Set.univ).toReal * (r⁻¹) ^ (n + 1) := by simp [Measure.real]
      have hpow : (r⁻¹) ^ (n + 1) * (r / 2) ^ n = r⁻¹ * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ', mul_assoc, ← mul_pow]
        congr 1; congr 1; field_simp [hr.ne']
      have hr2_nn : 0 ≤ r / 2 := by positivity
      rw [Real.coe_toNNReal _ hr2_nn]
      calc ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r / 2) ^ n
          ≤ ‖c n‖ * (r / 2) ^ n := mul_le_mul_of_nonneg_right hnorm_c (by positivity)
        _ ≤ ((ν Set.univ).toReal * (r⁻¹) ^ (n + 1)) * (r / 2) ^ n :=
            mul_le_mul_of_nonneg_right hcn (by positivity)
        _ = (ν Set.univ).toReal * ((r⁻¹) ^ (n + 1) * (r / 2) ^ n) := by ring
        _ = (ν Set.univ).toReal * (r⁻¹ * (1 / 2 : ℝ) ^ n) := by rw [hpow]
        _ ≤ (ν Set.univ).toReal * (r⁻¹ * 1) := by
            gcongr
            exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = (ν Set.univ).toReal * r⁻¹ := by rw [mul_one]
    · -- HasSum on eball 0 (r / 2)
      intro y hy
      have hy_lt : ‖y‖ < r / 2 := by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
      have hterm : ∀ n : ℕ, FormalMultilinearSeries.ofScalars ℂ c n (fun _ => y) =
          ∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν := by
        intro n
        rw [FormalMultilinearSeries.ofScalars_apply_eq]
        dsimp [c]
        rw [mul_right_comm, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [neg_eq_neg_one_mul (y * _), mul_pow, mul_pow, pow_succ]
        ring
      simp_rw [hterm]
      have hsum_pt : ∀ z ∈ S, HasSum (fun n : ℕ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹)
          ((w₀ + y - z)⁻¹) := by
        intro z hz
        have hlt : ‖-(y * (w₀ - z)⁻¹)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_inv]
          have h1 : r ≤ ‖w₀ - z‖ := hdist z hz
          calc ‖y‖ * ‖w₀ - z‖⁻¹ < (r / 2) * r⁻¹ := by
                calc ‖y‖ * ‖w₀ - z‖⁻¹ ≤ ‖y‖ * r⁻¹ :=
                      mul_le_mul_of_nonneg_left (inv_anti₀ hr h1) (norm_nonneg y)
                  _ < (r / 2) * r⁻¹ := mul_lt_mul_of_pos_right hy_lt (inv_pos.mpr hr)
            _ = 1 / 2 := by field_simp [hr.ne']
            _ < 1 := by norm_num
        have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_right (w₀ - z)⁻¹
        have hwz : w₀ - z ≠ 0 := by intro h0; have := hdist z hz; rw [h0, norm_zero] at this; linarith
        have hsum_ne : w₀ + y - z ≠ 0 := by
          intro h0
          have : ‖y‖ = ‖w₀ - z‖ := by
            have : y = -(w₀ - z) := by linear_combination h0
            rw [this, norm_neg]
          linarith [hdist z hz]
        have heq_val : (1 - -(y * (w₀ - z)⁻¹))⁻¹ * (w₀ - z)⁻¹ = (w₀ + y - z)⁻¹ := by
          rw [sub_neg_eq_add, ← mul_inv, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hwz, mul_one]
          congr 1; ring
        rwa [heq_val] at hgeo
      have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * r⁻¹) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right r⁻¹
      have hHasSum : HasSum (fun n : ℕ => ∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν)
          (∫ z : ℂ, (w₀ + y - z)⁻¹ ∂ν) := by
        have h_int_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm
          (F := fun n z => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) (μ := ν)
          (fun n => by
            have hrew : (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) =
                fun z : ℂ => ((-1 : ℂ) ^ n * y ^ n) * ((w₀ - z)⁻¹) ^ (n + 1) := by
              ext z; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; ring
            rw [hrew]; exact (hint_n n).const_mul _)
          (by
            refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
              (fun n => ?_) (hsumm.mul_left (ν Set.univ).toReal)
            calc ∫ z : ℂ, ‖(-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹‖ ∂ν
                ≤ ∫ _z : ℂ, ((1 / 2 : ℝ) ^ n * r⁻¹) ∂ν := by
                  refine integral_mono_ae ?_ (integrable_const _) ?_
                  · have hrew : (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) =
                        fun z : ℂ => ((-1 : ℂ) ^ n * y ^ n) * ((w₀ - z)⁻¹) ^ (n + 1) := by
                      ext z; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; ring
                    have hint_eq : Integrable (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) ν := by
                      rw [hrew]; exact (hint_n n).const_mul _
                    exact hint_eq.norm
                  · filter_upwards [hmem_S] with z hz
                    rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_inv]
                    have h1 : ‖w₀ - z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (hdist z hz)
                    have h2 : ‖y‖ * ‖w₀ - z‖⁻¹ ≤ 1 / 2 := by
                      calc ‖y‖ * ‖w₀ - z‖⁻¹ ≤ (r / 2) * r⁻¹ :=
                            mul_le_mul hy_lt.le h1 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
                        _ = 1 / 2 := by field_simp [hr.ne']
                    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2 n) h1
                      (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
              _ = (ν Set.univ).toReal * ((1 / 2 : ℝ) ^ n * r⁻¹) := by simp [Measure.real])
        have hsumm_i : Summable (fun n : ℕ => ∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν) :=
          Summable.of_norm_bounded (hsumm.mul_left (ν Set.univ).toReal) fun n => by
            calc ‖∫ z : ℂ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹ ∂ν‖
                ≤ ∫ z : ℂ, ‖(-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹‖ ∂ν := norm_integral_le_integral_norm _
              _ ≤ ∫ _z : ℂ, ((1 / 2 : ℝ) ^ n * r⁻¹) ∂ν := by
                  refine integral_mono_ae ?_ (integrable_const _) ?_
                  · have hrew : (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) =
                        fun z : ℂ => ((-1 : ℂ) ^ n * y ^ n) * ((w₀ - z)⁻¹) ^ (n + 1) := by
                      ext z; rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ]; ring
                    have hint_eq : Integrable (fun z : ℂ => (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) ν := by
                      rw [hrew]; exact (hint_n n).const_mul _
                    exact hint_eq.norm
                  · filter_upwards [hmem_S] with z hz
                    rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_inv]
                    have h1 : ‖w₀ - z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr (hdist z hz)
                    have h2 : ‖y‖ * ‖w₀ - z‖⁻¹ ≤ 1 / 2 := by
                      calc ‖y‖ * ‖w₀ - z‖⁻¹ ≤ (r / 2) * r⁻¹ :=
                            mul_le_mul hy_lt.le h1 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
                        _ = 1 / 2 := by field_simp [hr.ne']
                    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2 n) h1
                      (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
              _ = (ν Set.univ).toReal * ((1 / 2 : ℝ) ^ n * r⁻¹) := by simp [Measure.real]
        have heq_int : ∫ z : ℂ, (∑' n : ℕ, (-(y * (w₀ - z)⁻¹)) ^ n * (w₀ - z)⁻¹) ∂ν =
            ∫ z : ℂ, (w₀ + y - z)⁻¹ ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hmem_S] with z hz
          exact (hsum_pt z hz).tsum_eq
        rw [← heq_int, ← h_int_tsum]
        exact hsumm_i.hasSum
      exact hHasSum
  exact hseries.analyticAt

/-- Laurent expansion of the Cauchy transform outside `closedBall 0 R`. -/
lemma cauchyTransform_laurent {R : ℝ} (hR : 0 ≤ R) (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) {w : ℂ} (hw : R < ‖w‖) :
    HasSum (fun n : ℕ => w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂ν) (cauchyTransform ν w) := by
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt hR hw
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  have hmem : ∀ᵐ z ∂ν, z ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  have hint_n : ∀ n : ℕ, Integrable (fun z : ℂ => z ^ n) ν := fun n =>
    Integrable.mono' (integrable_const (R ^ n)) (by fun_prop : Continuous fun z : ℂ => z ^ n).aestronglyMeasurable
      (by filter_upwards [hmem] with z hz; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hz) n)
  have hrew : ∀ n : ℕ, w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂ν = ∫ z : ℂ, (z * w⁻¹) ^ n * w⁻¹ ∂ν := by
    intro n
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mul_pow, pow_succ]; ring
  simp_rw [hrew]
  have hq : R / ‖w‖ < 1 := (div_lt_one hw0).mpr hw
  have hsumm : Summable (fun n : ℕ => (R / ‖w‖) ^ n * ‖w‖⁻¹) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_right ‖w‖⁻¹
  have hint_fn : ∀ n : ℕ, Integrable (fun z : ℂ => (z * w⁻¹) ^ n * w⁻¹) ν := fun n => by
    have h1 : (fun z : ℂ => (z * w⁻¹) ^ n * w⁻¹) = fun z : ℂ => w⁻¹ ^ (n + 1) * z ^ n := by
      ext z; rw [mul_pow, pow_succ]; ring
    rw [h1]; exact (hint_n n).const_mul _
  have hnorm_bd : ∀ n : ℕ, ∫ z : ℂ, ‖(z * w⁻¹) ^ n * w⁻¹‖ ∂ν ≤
      (ν Set.univ).toReal * ((R / ‖w‖) ^ n * ‖w‖⁻¹) := fun n => by
    calc ∫ z : ℂ, ‖(z * w⁻¹) ^ n * w⁻¹‖ ∂ν
        ≤ ∫ _z : ℂ, ((R / ‖w‖) ^ n * ‖w‖⁻¹) ∂ν := by
          refine integral_mono_ae (hint_fn n).norm (integrable_const _) ?_
          filter_upwards [hmem] with z hz
          rw [norm_mul, norm_pow, norm_mul, norm_inv, ← div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by simpa using hz) hw0.le) n)
            (inv_nonneg.mpr hw0.le)
      _ = (ν Set.univ).toReal * ((R / ‖w‖) ^ n * ‖w‖⁻¹) := by simp [Measure.real]
  have hsumm_norm : Summable (fun n : ℕ => ∫ z : ℂ, ‖(z * w⁻¹) ^ n * w⁻¹‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm_bd
      (hsumm.mul_left (ν Set.univ).toReal)
  have h_int_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hint_fn hsumm_norm
  have hsumm_i : Summable (fun n : ℕ => ∫ z : ℂ, (z * w⁻¹) ^ n * w⁻¹ ∂ν) :=
    Summable.of_norm_bounded hsumm_norm fun n => norm_integral_le_integral_norm _
  have heq_int : ∫ z : ℂ, (∑' n : ℕ, (z * w⁻¹) ^ n * w⁻¹) ∂ν = cauchyTransform ν w := by
    unfold cauchyTransform
    refine integral_congr_ae ?_
    filter_upwards [hmem] with z hz
    have hlt : ‖z * w⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hw0]
      exact lt_of_le_of_lt (by simpa using hz) hw
    have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_right w⁻¹
    have hwz : w - z ≠ 0 := by
      intro h0
      have : w = z := sub_eq_zero.mp h0
      have hz' : ‖z‖ ≤ R := by simpa using hz
      rw [this] at hw; linarith
    have heq_val : (1 - z * w⁻¹)⁻¹ * w⁻¹ = (w - z)⁻¹ := by
      rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hwne, mul_one]
    rw [heq_val] at hgeo
    exact hgeo.tsum_eq
  rw [← heq_int, ← h_int_tsum]
  exact hsumm_i.hasSum

lemma norm_cauchyTransform_le {R : ℝ} (ν : Measure ℂ) [IsFiniteMeasure ν]
    (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) {w : ℂ} (hw : R < ‖w‖) :
    ‖cauchyTransform ν w‖ ≤ (ν Set.univ).toReal / (‖w‖ - R) := by
  have hmem : ∀ᵐ z ∂ν, z ∈ closedBall (0 : ℂ) R := by rwa [ae_iff]
  unfold cauchyTransform
  calc ‖∫ z : ℂ, (w - z)⁻¹ ∂ν‖
      ≤ ∫ _z : ℂ, (‖w‖ - R)⁻¹ ∂ν := by
        refine norm_integral_le_of_norm_le (integrable_const _) ?_
        filter_upwards [hmem] with z hz
        rw [norm_inv]
        refine inv_anti₀ (by linarith) ?_
        have h1 : ‖z‖ ≤ R := by simpa using hz
        have := norm_sub_norm_le w z
        linarith
    _ = (ν Set.univ).toReal / (‖w‖ - R) := by simp [Measure.real, div_eq_mul_inv]

/-! ## Boundary singularity of a Taylor disk with finite radius of convergence -/

/-- Standard boundary-singularity property: if `p` is a power series at `w₀` with finite
positive radius of convergence `R₀`, then there is a point `a ∈ sphere w₀ R₀` across which
the Taylor sum does not extend analytically. -/
lemma exists_boundary_singularity (p : FormalMultilinearSeries ℂ ℂ ℂ) (w₀ : ℂ)
    (hpos : 0 < p.radius) (hfin : p.radius ≠ ⊤) :
    ∃ a ∈ sphere w₀ p.radius.toReal,
      ¬ ∃ (ε : ℝ) (_ : 0 < ε) (g : ℂ → ℂ),
          AnalyticOnNhd ℂ g (ball a ε) ∧
          Set.EqOn g (fun w => p.sum (w - w₀)) (ball a ε ∩ ball w₀ p.radius.toReal) := by
  set R₀ : ℝ := p.radius.toReal
  have hR₀ : 0 < R₀ := ENNReal.toReal_pos hpos.ne' hfin
  have hR₀_enn : ENNReal.ofReal R₀ = p.radius := ENNReal.ofReal_toReal hfin
  let T : ℂ → ℂ := fun w => p.sum (w - w₀)
  have hT_ser : HasFPowerSeriesOnBall T p w₀ p.radius :=
    ⟨le_rfl, hpos, fun {y} hy => by simpa [T] using p.hasSum hy⟩
  have hT_an : AnalyticOnNhd ℂ T (ball w₀ R₀) := by
    intro w hw
    have hw_eb : w ∈ Metric.eball w₀ p.radius := by
      rw [Metric.mem_eball, edist_dist, ← hR₀_enn]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mpr (by simpa [Metric.mem_ball] using hw)
    exact hT_ser.analyticAt_of_mem hw_eb
  by_contra hno
  push Not at hno
  have hext : ∀ a ∈ sphere w₀ R₀, ∃ (ε : ℝ) (_ : 0 < ε) (g : ℂ → ℂ),
      AnalyticOnNhd ℂ g (ball a ε) ∧ Set.EqOn g T (ball a ε ∩ ball w₀ R₀) := by
    intro a ha
    exact hno a ha
  choose ε hε_pos g hg_an hg_eq using fun a : sphere w₀ R₀ => hext a.1 a.2
  have hcomp : IsCompact (sphere w₀ R₀) := isCompact_sphere w₀ R₀
  have hcov : sphere w₀ R₀ ⊆ ⋃ a : sphere w₀ R₀, ball a.1 (ε a / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by have := hε_pos ⟨x, hx⟩; positivity)⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun a : sphere w₀ R₀ => ball a.1 (ε a / 2))
    (fun _ => isOpen_ball) hcov
  have hU_open : IsOpen (ball w₀ R₀ ∪ ⋃ a ∈ s, ball a.1 (ε a / 2)) :=
    isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
  have hcl_sub : closedBall w₀ R₀ ⊆ ball w₀ R₀ ∪ ⋃ a ∈ s, ball a.1 (ε a / 2) := by
    intro w hw
    rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hw) with heq | hlt
    · exact Or.inr (hs (Metric.mem_sphere.mpr heq))
    · exact Or.inl (Metric.mem_ball.mpr hlt)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := (isCompact_closedBall w₀ R₀).exists_thickening_subset_open
    hU_open hcl_sub
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < δ₁ ∧ η < R₀ / 2 ∧ ∀ a ∈ s, η < ε a / 4 := by
    let S_vals : Finset ℝ := insert δ₁ (insert (R₀ / 2) (s.image (fun a => ε a / 4)))
    have hSne : S_vals.Nonempty := Finset.insert_nonempty _ _
    have hpos_all : ∀ x ∈ S_vals, 0 < x := by
      intro x hx
      simp only [S_vals, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨a, _, rfl⟩
      · exact hδ₁_pos
      · positivity
      · have := hε_pos a; positivity
    set m := S_vals.min' hSne
    have hm_pos : 0 < m := hpos_all m (Finset.min'_mem _ _)
    refine ⟨m / 2, by positivity, ?_, ?_, ?_⟩
    · have : m ≤ δ₁ := Finset.min'_le _ _ (by simp [S_vals])
      linarith
    · have : m ≤ R₀ / 2 := Finset.min'_le _ _ (by simp [S_vals])
      linarith
    · intro a ha
      have hmem : ε a / 4 ∈ S_vals := by
        simp only [S_vals, Finset.mem_insert, Finset.mem_image]
        exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
      have : m ≤ ε a / 4 := Finset.min'_le _ _ hmem
      linarith
  obtain ⟨η, hη_pos, hη_δ₁, hη_R₀, hη_ε⟩ := hη_ex
  have hball_cov : ball w₀ (R₀ + η) ⊆ ball w₀ R₀ ∪ ⋃ a ∈ s, ball a.1 (ε a / 2) := by
    intro w hw
    have hth : w ∈ Metric.thickening δ₁ (closedBall w₀ R₀) := by
      rw [Metric.mem_thickening_iff]
      by_cases hwin : w ∈ closedBall w₀ R₀
      · exact ⟨w, hwin, by simpa using hδ₁_pos⟩
      · have hgt : R₀ < ‖w - w₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hwin
        have hw_pos : 0 < ‖w - w₀‖ := lt_trans hR₀ hgt
        let w' : ℂ := w₀ + ((R₀ / ‖w - w₀‖ : ℝ) : ℂ) * (w - w₀)
        refine ⟨w', ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : w' - w₀ = ((R₀ / ‖w - w₀‖ : ℝ) : ℂ) * (w - w₀) := by simp [w']
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR₀ hw_pos),
            div_mul_cancel₀ _ hw_pos.ne']
        · rw [dist_eq_norm]
          have h1 : w - w' = (((1 - R₀ / ‖w - w₀‖ : ℝ) : ℂ)) * (w - w₀) := by dsimp [w']; push_cast; ring
          have hnn : 0 ≤ 1 - R₀ / ‖w - w₀‖ := sub_nonneg.mpr ((div_le_one hw_pos).mpr hgt.le)
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
          have h2 : (1 - R₀ / ‖w - w₀‖) * ‖w - w₀‖ = ‖w - w₀‖ - R₀ := by field_simp [hw_pos.ne']
          rw [h2]
          have hlt : ‖w - w₀‖ < R₀ + η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          linarith
    exact hδ₁_sub hth
  -- Compatibility: for any w ∈ ball w₀ (R₀ + η) and any a₁, a₂ ∈ s with w ∈ ball aᵢ (ε aᵢ / 2),
  -- g a₁ w = g a₂ w!
  have hcompat : ∀ w ∈ ball w₀ (R₀ + η), ∀ a₁ ∈ s, ∀ a₂ ∈ s,
      w ∈ ball a₁.1 (ε a₁ / 2) → w ∈ ball a₂.1 (ε a₂ / 2) → g a₁ w = g a₂ w := by
    intro w hw a₁ ha₁ a₂ ha₂ hw₁ hw₂
    -- Find u ∈ ball a₁ (ε a₁) ∩ ball a₂ (ε a₂) ∩ ball w₀ R₀ by moving w radially inward
    have hex_u : ∃ u : ℂ, u ∈ ball a₁.1 (ε a₁) ∩ ball a₂.1 (ε a₂) ∧ u ∈ ball w₀ R₀ := by
      by_cases hwin : w ∈ ball w₀ R₀
      · exact ⟨w, ⟨ball_subset_ball (by linarith [hε_pos a₁]) hw₁,
                   ball_subset_ball (by linarith [hε_pos a₂]) hw₂⟩, hwin⟩
      · have hdist_ge : R₀ ≤ ‖w - w₀‖ := by
          simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hwin
        have hdist_lt : ‖w - w₀‖ < R₀ + η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hw_pos : 0 < ‖w - w₀‖ := lt_of_lt_of_le hR₀ hdist_ge
        set t : ℝ := (R₀ - η) / ‖w - w₀‖
        have ht_pos : 0 < t := div_pos (by linarith) hw_pos
        have ht_le : t ≤ 1 := (div_le_one hw_pos).mpr (by linarith)
        let u : ℂ := w₀ + (t : ℂ) * (w - w₀)
        have hu_in : u ∈ ball w₀ R₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 : u - w₀ = (t : ℂ) * (w - w₀) := by simp [u]
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          dsimp [t]
          rw [div_mul_cancel₀ _ hw_pos.ne']
          linarith
        have huw : dist u w < 2 * η := by
          rw [dist_eq_norm]
          have h1 : u - w = ((t - 1 : ℝ) : ℂ) * (w - w₀) := by dsimp [u]; push_cast; ring
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith), neg_sub]
          have h2 : (1 - t) * ‖w - w₀‖ = ‖w - w₀‖ - (R₀ - η) := by
            dsimp [t]; field_simp [hw_pos.ne']
          rw [h2]; linarith
        refine ⟨u, ⟨?_, ?_⟩, hu_in⟩
        · have h1 := hη_ε a₁ ha₁
          calc dist u a₁.1 ≤ dist u w + dist w a₁.1 := dist_triangle _ _ _
            _ < 2 * η + ε a₁ / 2 := add_lt_add huw hw₁
            _ < ε a₁ := by linarith
        · have h2 := hη_ε a₂ ha₂
          calc dist u a₂.1 ≤ dist u w + dist w a₂.1 := dist_triangle _ _ _
            _ < 2 * η + ε a₂ / 2 := add_lt_add huw hw₂
            _ < ε a₂ := by linarith
    rcases hex_u with ⟨u, ⟨hu₁, hu₂⟩, hu₀⟩
    -- Apply identity theorem on the convex (hence preconnected) open set ball a₁ (ε a₁) ∩ ball a₂ (ε a₂)
    have hconv : Convex ℝ (ball a₁.1 (ε a₁) ∩ ball a₂.1 (ε a₂)) :=
      (convex_ball _ _).inter (convex_ball _ _)
    have hopen : IsOpen (ball a₁.1 (ε a₁) ∩ ball a₂.1 (ε a₂)) := isOpen_ball.inter isOpen_ball
    have hev : g a₁ =ᶠ[𝓝 u] g a₂ := by
      filter_upwards [(hopen.inter isOpen_ball).mem_nhds ⟨⟨hu₁, hu₂⟩, hu₀⟩] with z ⟨⟨hz₁, hz₂⟩, hz₀⟩
      rw [hg_eq a₁ ⟨hz₁, hz₀⟩, hg_eq a₂ ⟨hz₂, hz₀⟩]
    have hfreq : ∃ᶠ z in 𝓝[≠] u, g a₁ z = g a₂ z :=
      (hev.filter_mono nhdsWithin_le_nhds).frequently
    have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((hg_an a₁).mono Set.inter_subset_left) ((hg_an a₂).mono Set.inter_subset_right)
      hconv.isPreconnected ⟨hu₁, hu₂⟩ hfreq
    exact heqOn ⟨ball_subset_ball (by linarith [hε_pos a₁]) hw₁,
                 ball_subset_ball (by linarith [hε_pos a₂]) hw₂⟩
  -- Define patched function G on ball w₀ (R₀ + η)
  let G : ℂ → ℂ := fun w =>
    if h : ∃ a ∈ s, w ∈ ball a.1 (ε a / 2) then g h.choose w else T w
  have hG_eq_T : Set.EqOn G T (ball w₀ R₀) := by
    intro w hw
    dsimp [G]
    split_ifs with h
    · exact hg_eq h.choose ⟨ball_subset_ball (by linarith [hε_pos h.choose]) h.choose_spec.2, hw⟩
    · rfl
  have hG_diff : DifferentiableOn ℂ G (ball w₀ (R₀ + η)) := by
    intro w hw
    rcases hball_cov hw with hwin | hw_cov
    · -- w ∈ ball w₀ R₀, where G = T
      have hT_diff : DifferentiableAt ℂ T w := (hT_an w hwin).differentiableAt
      have hev : G =ᶠ[𝓝 w] T := Filter.eventually_of_mem (isOpen_ball.mem_nhds hwin) hG_eq_T
      exact (hT_diff.congr_of_eventuallyEq hev).differentiableWithinAt
    · -- w ∈ ball a.1 (ε a / 2) for some a ∈ s, where G agrees with g a on ball a.1 (ε a / 2) ∩ ball w₀ (R₀ + η)
      simp only [Set.mem_iUnion] at hw_cov
      rcases hw_cov with ⟨a, ha, hwa⟩
      have hga_diff : DifferentiableAt ℂ (g a) w :=
        (hg_an a w (ball_subset_ball (by linarith [hε_pos a]) hwa)).differentiableAt
      have hev : G =ᶠ[𝓝 w] g a := by
        filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ⟨hwa, hw⟩] with z ⟨hza, hz_big⟩
        dsimp [G]
        have hex_z : ∃ b ∈ s, z ∈ ball b.1 (ε b / 2) := ⟨a, ha, hza⟩
        rw [dif_pos hex_z]
        exact hcompat z hz_big hex_z.choose hex_z.choose_spec.1 a ha hex_z.choose_spec.2 hza
      exact (hga_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  -- By Cauchy's Taylor series theorem on closedBall w₀ (R₀ + η / 2) ⊆ ball w₀ (R₀ + η)
  let R₁ : ℝ≥0 := ⟨R₀ + η / 2, by linarith⟩
  have hG_diff_cl : DifferentiableOn ℂ G (closedBall w₀ (R₁ : ℝ)) :=
    hG_diff.mono (closedBall_subset_ball (by change R₀ + η / 2 < R₀ + η; linarith))
  have hG_ser' := hG_diff_cl.hasFPowerSeriesOnBall
    (show (0 : ℝ≥0) < R₁ by exact_mod_cast (by linarith : (0 : ℝ) < R₀ + η / 2))
  have hT_at : HasFPowerSeriesAt T p w₀ := hT_ser.hasFPowerSeriesAt
  have hG_at_T : HasFPowerSeriesAt T _ w₀ :=
    hG_ser'.hasFPowerSeriesAt.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₀))
      (fun z hz => hG_eq_T hz))
  have hp_eq : p = _ := hT_at.eq_formalMultilinearSeries hG_at_T
  have hrad_ge : ENNReal.ofReal (R₀ + η / 2) ≤ p.radius := by
    rw [hp_eq]
    have hR₁_eq : ENNReal.ofReal (R₀ + η / 2) = (R₁ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]; rfl
    rw [hR₁_eq]
    exact hG_ser'.r_le
  rw [← hR₀_enn] at hrad_ge
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hrad_ge
  linarith

/-! ## Thin corridor around a line segment -/

lemma volume_segment_eq_zero (w₀ a : ℂ) : volume (segment ℝ w₀ a) = 0 := by
  let L : Submodule ℝ ℂ := Submodule.span ℝ {a - w₀}
  have hne_top : L ≠ ⊤ := by
    intro htop
    have hrank : Module.finrank ℝ L = Module.finrank ℝ (⊤ : Submodule ℝ ℂ) := by rw [htop]
    rw [finrank_top, Complex.finrank_real_complex] at hrank
    have hle : Module.finrank ℝ L ≤ 1 := by
      by_cases h0 : a - w₀ = 0
      · have hLbot : L = ⊥ := by dsimp [L]; rw [h0, Submodule.span_zero_singleton]
        rw [hLbot]; simp
      · exact le_of_eq (finrank_span_singleton h0)
    omega
  have hL_null : volume (L : Set ℂ) = 0 := Measure.addHaar_submodule volume L hne_top
  have hsub : segment ℝ w₀ a ⊆ (fun z => w₀ + z) '' (L : Set ℂ) := by
    rintro z ⟨t₁, t₂, _, _, hsum, rfl⟩
    refine ⟨t₂ • (a - w₀), Submodule.smul_mem L t₂ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    have h1 : t₁ = 1 - t₂ := by linarith
    rw [h1, sub_smul, one_smul, smul_sub]
    abel
  refine measure_mono_null hsub ?_
  rw [show (fun z => w₀ + z) '' (L : Set ℂ) = (fun z => z + w₀) '' (L : Set ℂ) by
    ext z; simp [add_comm]]
  simpa using hL_null

/-- Open `δ`-corridor around the line segment `[w₀, a]`. -/
noncomputable def corridor (w₀ a : ℂ) (δ : ℝ) : Set ℂ :=
  Metric.thickening δ (segment ℝ w₀ a)

lemma isOpen_corridor (w₀ a : ℂ) (δ : ℝ) : IsOpen (corridor w₀ a δ) :=
  Metric.isOpen_thickening

lemma convex_corridor (w₀ a : ℂ) (δ : ℝ) : Convex ℝ (corridor w₀ a δ) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  rw [corridor, Metric.mem_thickening_iff] at hx hy ⊢
  rcases hx with ⟨p, hp, hxp⟩
  rcases hy with ⟨q, hq, hyq⟩
  refine ⟨c₁ • p + c₂ • q, (convex_segment w₀ a) hp hq hc₁ hc₂ hsum, ?_⟩
  rw [dist_eq_norm] at hxp hyq ⊢
  have hrew : (c₁ • x + c₂ • y) - (c₁ • p + c₂ • q) = c₁ • (x - p) + c₂ • (y - q) := by
    simp only [smul_sub]; abel
  rw [hrew]
  calc ‖c₁ • (x - p) + c₂ • (y - q)‖
      ≤ ‖c₁ • (x - p)‖ + ‖c₂ • (y - q)‖ := norm_add_le _ _
    _ = c₁ * ‖x - p‖ + c₂ * ‖y - q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
    _ < c₁ * δ + c₂ * δ := by
        rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
        · have hc₂' : c₂ = 1 := by linarith
          subst hc₂'; simpa using hyq
        · rcases eq_or_lt_of_le hc₂ with rfl | hc₂'
          · have hc₁'' : c₁ = 1 := by linarith
            subst hc₁''; simpa using hxp
          · exact add_lt_add (mul_lt_mul_of_pos_left hxp hc₁') (mul_lt_mul_of_pos_left hyq hc₂')
    _ = δ := by rw [← add_mul, hsum, one_mul]

lemma tendsto_volume_corridor (w₀ a : ℂ) :
    Tendsto (fun n : ℕ => volume (corridor w₀ a (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => corridor w₀ a (1 / ((n : ℝ) + 1))) := fun m n hmn =>
    Metric.thickening_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) _
  have hcomp_seg : IsCompact (segment ℝ w₀ a) := by
    have heq : segment ℝ w₀ a = (fun t : ℝ => (1 - t) • w₀ + t • a) '' Set.Icc (0 : ℝ) 1 := by
      ext z
      simp only [segment, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
        refine ⟨t₂, ⟨ht₂, by linarith⟩, ?_⟩
        rw [show 1 - t₂ = t₁ by linarith]
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [heq]
    exact isCompact_Icc.image (by fun_prop)
  have hinter : (⋂ n : ℕ, corridor w₀ a (1 / ((n : ℝ) + 1))) = segment ℝ w₀ a := by
    ext z
    simp only [Set.mem_iInter, corridor]
    constructor
    · intro h
      have h0 : Metric.infDist z (segment ℝ w₀ a) = 0 := by
        refine le_antisymm ?_ Metric.infDist_nonneg
        by_contra hpos
        push Not at hpos
        have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rcases ((tendsto_order.mp hlim).2 _ hpos).exists with ⟨n, hn⟩
        have hlt := (Metric.mem_thickening_iff_infDist_lt ⟨w₀, left_mem_segment ℝ w₀ a⟩).mp (h n)
        linarith
      exact (hcomp_seg.isClosed.mem_iff_infDist_zero ⟨w₀, left_mem_segment ℝ w₀ a⟩).mpr h0
    · intro hz n
      exact Metric.self_subset_thickening (by positivity) _ hz
  have hbdd : volume (corridor w₀ a (1 / (((0 : ℕ) : ℝ) + 1))) ≠ ⊤ := by
    have hsub : corridor w₀ a (1 / (((0 : ℕ) : ℝ) + 1)) ⊆ closedBall (0 : ℂ) (max ‖w₀‖ ‖a‖ + 2) := by
      intro z hz
      rw [corridor, Metric.mem_thickening_iff] at hz
      rcases hz with ⟨p, hp, hzp⟩
      rw [mem_closedBall_zero_iff]
      have hp_le : ‖p‖ ≤ max ‖w₀‖ ‖a‖ := by
        rcases hp with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
        calc ‖t₁ • w₀ + t₂ • a‖ ≤ ‖t₁ • w₀‖ + ‖t₂ • a‖ := norm_add_le _ _
          _ = t₁ * ‖w₀‖ + t₂ * ‖a‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
          _ ≤ t₁ * max ‖w₀‖ ‖a‖ + t₂ * max ‖w₀‖ ‖a‖ := by
              gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
          _ = max ‖w₀‖ ‖a‖ := by rw [← add_mul, hsum, one_mul]
      rw [dist_eq_norm] at hzp
      have : ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by simpa using norm_add_le (z - p) p
      norm_num at hzp
      linarith
    exact (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have hlim := tendsto_measure_iInter_atTop
    (fun n => (isOpen_corridor w₀ a _).measurableSet.nullMeasurableSet) hanti ⟨0, hbdd⟩
  rwa [hinter, volume_segment_eq_zero] at hlim

/-! ## Lemma 3.1: Existence of a corridor polynomial -/

/-- Lemma 3.1 of Tzachristas (2026): Given a compact full set `H ⊂ ℂ` with `volume H > 0`,
a probability measure `μ` supported on `H`, and `η > 0`, there exist a nonempty compact set
`E ⊆ H` and a complex polynomial `P : Polynomial ℂ` such that `volume (H \ E) < η`,
`∫ P dμ = 1`, and `‖P‖ < 1/2` on `E`. -/
theorem exists_corridor_poly
    {H : Set ℂ} (hH : IsCompact H) (hfull : IsConnected Hᶜ)
    (harea : 0 < volume H) (μ : ProbabilityMeasure H) {η : ℝ} (hη : 0 < η) :
    ∃ (E : Set ℂ) (P : Polynomial ℂ),
      IsCompact E ∧ E ⊆ H ∧ E.Nonempty ∧
      volume (H \ E) < ENNReal.ofReal η ∧
      (∫ z : ℂ, P.eval z ∂(toComplexMeasure μ) = 1) ∧
      (∀ z ∈ E, ‖P.eval z‖ < 1 / 2) := by
  let μC : Measure ℂ := toComplexMeasure μ
  have hsupp_H : μC Hᶜ = 0 := by
    unfold μC toComplexMeasure
    rw [Measure.map_apply continuous_subtype_val.measurable hH.isClosed.isOpen_compl.measurableSet]
    have : ((↑) : H → ℂ) ⁻¹' Hᶜ = ∅ := by ext ⟨x, hx⟩; simp
    rw [this, measure_empty]
  rcases hH.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hHR⟩
  set R' := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hHR' : H ⊆ closedBall (0 : ℂ) R' := hHR.trans (closedBall_subset_closedBall (le_max_left R 1))
  have hsupp_R' : μC (closedBall (0 : ℂ) R')ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hHR') hsupp_H
  -- Fix w₀ outside closedBall 0 R'
  set w₀ : ℂ := ((R' + 2 : ℝ) : ℂ)
  have hw₀_norm : R' + 1 < ‖w₀‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hw₀_notH : w₀ ∈ Hᶜ := fun hmem => by
    have hle : ‖w₀‖ ≤ R' := by simpa using hHR' hmem
    linarith
  -- Cauchy transform C_μ is analytic on Hᶜ
  have hC_an : AnalyticOnNhd ℂ (cauchyTransform μC) Hᶜ :=
    analyticOnNhd_cauchyTransform hH μC hsupp_H
  obtain ⟨p, hp⟩ := hC_an w₀ hw₀_notH
  have hp_pos : 0 < p.radius := hp.radius_pos
  -- Radius of convergence of p is finite (else entire + Liouville gives C_μ ≡ 0)
  have hp_fin : p.radius ≠ ⊤ := by
    intro htop
    let T : ℂ → ℂ := fun w => p.sum (w - w₀)
    have hT_ser : HasFPowerSeriesOnBall T p w₀ ⊤ :=
      ⟨htop.ge, by simp, fun {y} hy => by simpa [T] using p.hasSum (htop ▸ hy)⟩
    have hT_an : AnalyticOnNhd ℂ T Set.univ := fun w _ =>
      hT_ser.analyticAt_of_mem (by simp)
    have hT_diff : Differentiable ℂ T := fun w => (hT_an w trivial).differentiableAt
    have hT_eq : Set.EqOn T (cauchyTransform μC) Hᶜ := by
      have hev : T =ᶠ[𝓝 w₀] cauchyTransform μC := by
        obtain ⟨r, hr⟩ := hp
        filter_upwards [Metric.eball_mem_nhds w₀ hr.r_pos] with w hw
        have hw' : w - w₀ ∈ Metric.eball (0 : ℂ) r := by
          simpa [Metric.mem_eball, edist_eq_enorm_sub] using hw
        have h1 := hr.hasSum hw'
        have h2 := hT_ser.hasSum (y := w - w₀) (by simp)
        have hrew : w₀ + (w - w₀) = w := by ring
        rw [hrew] at h1
        exact (h1.unique (by simpa [T, hrew] using h2)).symm
      exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (hT_an.mono (Set.subset_univ _)) hC_an hfull.isPreconnected hw₀_notH
        (hev.filter_mono nhdsWithin_le_nhds).frequently
    -- T is bounded on ℂ: bounded on compact closedBall 0 (R' + 1), and ≤ 1 outside!
    have hT_bdd : Bornology.IsBounded (Set.range T) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R' + 1)).exists_bound_of_continuousOn
        hT_diff.continuous.continuousOn
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max M 1, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_cases hw : ‖w‖ ≤ R' + 1
      · exact (hM w (by simpa using hw)).trans (le_max_left _ _)
      · push Not at hw
        have hwH : w ∈ Hᶜ := fun hmem => by
          have hle : ‖w‖ ≤ R' := by simpa using hHR' hmem
          linarith
        rw [hT_eq hwH]
        have hbd := norm_cauchyTransform_le μC hsupp_R' (by linarith)
        have hprob : (μC Set.univ).toReal = 1 := by simp [μC]
        rw [hprob] at hbd
        have hle1 : 1 / (‖w‖ - R') ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        exact (hbd.trans hle1).trans (le_max_right _ _)
    have hT_const : ∀ z w : ℂ, T z = T w := hT_diff.apply_eq_apply_of_bounded hT_bdd
    -- T w → 0 as ‖w‖ → ∞, so T ≡ 0
    have hT_zero : ∀ w : ℂ, T w = 0 := by
      intro w
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rw [zero_add]
      set W : ℂ := ((R' + ε⁻¹ + 1 : ℝ) : ℂ)
      have hW_norm : ‖W‖ = R' + ε⁻¹ + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hWH : W ∈ Hᶜ := fun hmem => by
        have hle : ‖W‖ ≤ R' := by simpa using hHR' hmem
        have : 0 < ε⁻¹ := inv_pos.mpr hε
        linarith
      rw [hT_const w W, hT_eq hWH]
      have hbd := norm_cauchyTransform_le μC hsupp_R' (by linarith [inv_pos.mpr hε])
      have hprob : (μC Set.univ).toReal = 1 := by simp [μC]
      rw [hprob, hW_norm] at hbd
      have hle : 1 / (R' + ε⁻¹ + 1 - R') ≤ ε := by
        have h1 : ε⁻¹ < R' + ε⁻¹ + 1 - R' := by linarith
        calc 1 / (R' + ε⁻¹ + 1 - R') ≤ 1 / ε⁻¹ := one_div_le_one_div_of_le (inv_pos.mpr hε) h1.le
          _ = ε := by simp
      exact hbd.trans hle
    -- Contradicts Laurent expansion: for ‖w‖ = 2 * R' + 2, ‖w * C_μ(w) - 1‖ ≤ R' / (‖w‖ - R') < 1
    set W : ℂ := ((2 * R' + 2 : ℝ) : ℂ)
    have hW_norm : ‖W‖ = 2 * R' + 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hWH : W ∈ Hᶜ := fun hmem => by
      have hle : ‖W‖ ≤ R' := by simpa using hHR' hmem
      linarith
    have hCW0 : cauchyTransform μC W = 0 := by rw [← hT_eq hWH, hT_zero W]
    have hLaur := cauchyTransform_laurent hR'_pos.le μC hsupp_R' (w := W) (by linarith)
    rw [hCW0] at hLaur
    -- Extract n = 0 term: W⁻¹ * 1 = - ∑_{n ≥ 1} W⁻¹^(n+1) * ∫ z^n dμ
    have hLaur_shift := (hasSum_nat_add_iff' 1).mpr hLaur
    simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, integral_const,
      probReal_univ, one_smul, mul_one, zero_sub] at hLaur_shift
    have hnorm_eq : ‖-W⁻¹‖ = ‖∑' n : ℕ, W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ := by
      rw [hLaur_shift.tsum_eq]
    rw [norm_neg, norm_inv] at hnorm_eq
    -- Bound RHS by (R' / ‖W‖) * ‖W‖⁻¹ / (1 - R' / ‖W‖) < ‖W‖⁻¹
    have hmem_R' : ∀ᵐ z ∂μC, z ∈ closedBall (0 : ℂ) R' := by rwa [ae_iff]
    have hterm_bd : ∀ n : ℕ, ‖W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤
        ‖W‖⁻¹ * (R' / ‖W‖) * (R' / ‖W‖) ^ n := by
      intro n
      rw [norm_mul, norm_pow, norm_inv]
      have hint_bd : ‖∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤ R' ^ (n + 1) := by
        calc ‖∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤ ∫ _z : ℂ, R' ^ (n + 1) ∂μC := by
              refine norm_integral_le_of_norm_le (integrable_const _) ?_
              filter_upwards [hmem_R'] with z hz
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hz) _
          _ = R' ^ (n + 1) := by simp
      calc (‖W‖⁻¹) ^ (n + 1 + 1) * ‖∫ z : ℂ, z ^ (n + 1) ∂μC‖
          ≤ (‖W‖⁻¹) ^ (n + 1 + 1) * R' ^ (n + 1) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = ‖W‖⁻¹ * (R' / ‖W‖) * (R' / ‖W‖) ^ n := by
            rw [div_pow, div_eq_mul_inv]; ring
    have hq_lt : R' / ‖W‖ < 1 / 2 := by
      rw [hW_norm, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have htsum_bd : ‖∑' n : ℕ, W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ ≤
        ‖W‖⁻¹ * (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ := by
      calc ‖∑' n : ℕ, W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖
          ≤ ∑' n : ℕ, ‖W⁻¹ ^ (n + 1 + 1) * ∫ z : ℂ, z ^ (n + 1) ∂μC‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
              ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _))
        _ ≤ ∑' n : ℕ, (‖W‖⁻¹ * (R' / ‖W‖) * (R' / ‖W‖) ^ n) :=
            Summable.tsum_le_tsum hterm_bd
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
                ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _))
              ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)
        _ = ‖W‖⁻¹ * (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    rw [← hnorm_eq] at htsum_bd
    have hW_inv_pos : 0 < ‖W‖⁻¹ := inv_pos.mpr (by linarith)
    have hcontr : 1 ≤ (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ := by
      have hmul : ‖W‖⁻¹ * 1 ≤ ‖W‖⁻¹ * ((R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹) := by
        simpa [mul_assoc] using htsum_bd
      exact le_of_mul_le_mul_left hmul hW_inv_pos
    have hlt1 : (R' / ‖W‖) * (1 - R' / ‖W‖)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨a, ha_sph, ha_sing⟩ := exists_boundary_singularity p w₀ hp_pos hp_fin
  set R₀ := p.radius.toReal
  have hR₀ : 0 < R₀ := ENNReal.toReal_pos hp_pos.ne' hp_fin
  have hmin_pos : 0 < min (ENNReal.ofReal η) (volume H / 2) := by
    refine lt_min (ENNReal.ofReal_pos.mpr hη) ?_
    exact ENNReal.div_pos harea.ne' (by norm_num)
  rcases ((tendsto_order.mp (tendsto_volume_corridor w₀ a)).2 _ hmin_pos).exists with ⟨n, hn⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let V : Set ℂ := corridor w₀ a δ
  let E : Set ℂ := H \ V
  have hE_comp : IsCompact E := hH.diff (isOpen_corridor w₀ a δ)
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE_comp
  have hE_sub : E ⊆ H := Set.sdiff_subset
  have hHE_le : volume (H \ E) < ENNReal.ofReal η := by
    have hsub : H \ E ⊆ V := fun z hz => by
      by_contra hnot; exact hz.2 ⟨hz.1, hnot⟩
    exact lt_of_le_of_lt (measure_mono hsub) (lt_of_lt_of_le hn (min_le_left _ _))
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hHsub : H ⊆ V := fun z hz => by
      by_contra hnot
      have : z ∈ E := ⟨hz, hnot⟩
      rw [hempty] at this; exact this
    have hH_le : volume H ≤ volume V := measure_mono hHsub
    have hV_lt : volume V < volume H / 2 := lt_of_lt_of_le hn (min_le_right _ _)
    have hH_lt_top : volume H < ⊤ := hH.measure_lt_top
    have hhalf_lt : volume H / 2 < volume H := by
      have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
      calc volume H / 2 < volume H / 1 := ENNReal.div_lt_div_left harea.ne' hH_lt_top.ne h2
        _ = volume H := by simp
    exact not_lt_of_ge hH_le (lt_trans hV_lt hhalf_lt)
  have hnot_bdd : ¬ ∀ Q : Polynomial ℂ,
      ‖∫ z : ℂ, Q.eval z ∂μC‖ ≤ 2 * ‖(⟨fun z : E => Q.eval (z : ℂ), Q.continuous.comp continuous_subtype_val⟩ : C(E, ℂ))‖ := by
    intro hbdd
    let restrictE : Polynomial ℂ →ₗ[ℂ] C(E, ℂ) :=
      { toFun := fun Q => ⟨fun z : E => Q.eval (z : ℂ), Q.continuous.comp continuous_subtype_val⟩
        map_add' := fun Q₁ Q₂ => by ext z; simp
        map_smul' := fun c Q => by ext z; simp [Polynomial.smul_eq_C_mul] }
    let S_poly : Submodule ℂ C(E, ℂ) := LinearMap.range restrictE
    have hint_Q : ∀ Q : Polynomial ℂ, Integrable (fun z : ℂ => Q.eval z) μC := fun Q => by
      obtain ⟨M, hM⟩ := hH.exists_bound_of_continuousOn Q.continuous.continuousOn
      refine Integrable.mono' (integrable_const (max M 0)) Q.continuous.aestronglyMeasurable ?_
      have hmem_H : ∀ᵐ z ∂μC, z ∈ H := by rwa [ae_iff]
      filter_upwards [hmem_H] with z hz
      exact (hM z hz).trans (le_max_left _ _)
    have hwell : ∀ Q₁ Q₂ : Polynomial ℂ, restrictE Q₁ = restrictE Q₂ →
        ∫ z : ℂ, Q₁.eval z ∂μC = ∫ z : ℂ, Q₂.eval z ∂μC := by
      intro Q₁ Q₂ heq
      have h0 : restrictE (Q₁ - Q₂) = 0 := by rw [map_sub, heq, sub_self]
      have hnorm0 : ‖∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC‖ ≤ 0 := by
        have := hbdd (Q₁ - Q₂)
        change ‖∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC‖ ≤ 2 * ‖restrictE (Q₁ - Q₂)‖ at this
        rw [h0, norm_zero, mul_zero] at this
        exact this
      have hdiff0 : ∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC = 0 := norm_le_zero_iff.mp hnorm0
      have hsub : ∫ z : ℂ, (Q₁ - Q₂).eval z ∂μC =
          (∫ z : ℂ, Q₁.eval z ∂μC) - (∫ z : ℂ, Q₂.eval z ∂μC) := by
        simp_rw [Polynomial.eval_sub]
        exact integral_sub (hint_Q Q₁) (hint_Q Q₂)
      exact sub_eq_zero.mp (hsub ▸ hdiff0)
    have hpre : ∀ f : S_poly, ∃ Q : Polynomial ℂ, restrictE Q = f.1 := fun f => f.2
    let Λ_lin : S_poly →ₗ[ℂ] ℂ :=
      { toFun := fun f => ∫ z : ℂ, (hpre f).choose.eval z ∂μC
        map_add' := fun f₁ f₂ => by
          have hchoose : restrictE ((hpre f₁).choose + (hpre f₂).choose) = (f₁ + f₂).1 := by
            rw [map_add, (hpre f₁).choose_spec, (hpre f₂).choose_spec]; rfl
          have heq := hwell (hpre (f₁ + f₂)).choose ((hpre f₁).choose + (hpre f₂).choose)
            ((hpre (f₁ + f₂)).choose_spec.trans hchoose.symm)
          rw [heq]
          simp_rw [Polynomial.eval_add]
          exact integral_add (hint_Q _) (hint_Q _)
        map_smul' := fun c f => by
          have hchoose : restrictE (c • (hpre f).choose) = (c • f).1 := by
            rw [map_smul, (hpre f).choose_spec]; rfl
          have heq := hwell (hpre (c • f)).choose (c • (hpre f).choose)
            ((hpre (c • f)).choose_spec.trans hchoose.symm)
          rw [heq]
          simp_rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
          exact integral_const_mul c _ }
    let Λ : StrongDual ℂ S_poly :=
      Λ_lin.mkContinuous 2 fun f => by
        have h1 := hbdd (hpre f).choose
        change ‖∫ z : ℂ, (hpre f).choose.eval z ∂μC‖ ≤ 2 * ‖restrictE (hpre f).choose‖ at h1
        rw [(hpre f).choose_spec] at h1
        exact h1
    obtain ⟨L, hL_ext, _⟩ := exists_extension_norm_eq S_poly Λ
    obtain ⟨ν₁, ν₂, ν₃, ν₄, _, _, _, _, hL_rep⟩ := riesz_complex_functional L
    let m₁ : Measure ℂ := ν₁.map ((↑) : E → ℂ)
    let m₂ : Measure ℂ := ν₂.map ((↑) : E → ℂ)
    let m₃ : Measure ℂ := ν₃.map ((↑) : E → ℂ)
    let m₄ : Measure ℂ := ν₄.map ((↑) : E → ℂ)
    have hm_fin : ∀ (ν : Measure E) [IsFiniteMeasure ν], IsFiniteMeasure (ν.map ((↑) : E → ℂ)) :=
      fun ν _ => Measure.isFiniteMeasure_map ν ((↑) : E → ℂ)
    have : IsFiniteMeasure m₁ := hm_fin ν₁
    have : IsFiniteMeasure m₂ := hm_fin ν₂
    have : IsFiniteMeasure m₃ := hm_fin ν₃
    have : IsFiniteMeasure m₄ := hm_fin ν₄
    have hm_suppE : ∀ (ν : Measure E), (ν.map ((↑) : E → ℂ)) Eᶜ = 0 := fun ν => by
      rw [Measure.map_apply continuous_subtype_val.measurable hE_comp.isClosed.isOpen_compl.measurableSet]
      have : ((↑) : E → ℂ) ⁻¹' Eᶜ = ∅ := by ext ⟨x, hx⟩; simp
      rw [this, measure_empty]
    have hm_suppR' : ∀ (ν : Measure E), (ν.map ((↑) : E → ℂ)) (closedBall (0 : ℂ) R')ᶜ = 0 := fun ν =>
      measure_mono_null (Set.compl_subset_compl.mpr (hE_sub.trans hHR')) (hm_suppE ν)
    have hmoments : ∀ n : ℕ,
        ∫ z : ℂ, z ^ n ∂μC =
          (∫ z : ℂ, z ^ n ∂m₁) - (∫ z : ℂ, z ^ n ∂m₂) +
            Complex.I * ((∫ z : ℂ, z ^ n ∂m₃) - (∫ z : ℂ, z ^ n ∂m₄)) := by
      intro n
      let Q : Polynomial ℂ := Polynomial.X ^ n
      let fQ : S_poly := ⟨restrictE Q, ⟨Q, rfl⟩⟩
      have h1 : L fQ.1 = Λ fQ := hL_ext fQ
      have h2 : Λ fQ = ∫ z : ℂ, z ^ n ∂μC := by
        change ∫ z : ℂ, (hpre fQ).choose.eval z ∂μC = ∫ z : ℂ, z ^ n ∂μC
        have heq := hwell (hpre fQ).choose Q (hpre fQ).choose_spec
        rw [heq]; simp [Q]
      have h3 := hL_rep fQ.1
      have hmap_int : ∀ (ν : Measure E),
          ∫ x : E, fQ.1 x ∂ν = ∫ z : ℂ, z ^ n ∂(ν.map ((↑) : E → ℂ)) := fun ν => by
        rw [integral_map continuous_subtype_val.aemeasurable
          (by fun_prop : Continuous fun z : ℂ => z ^ n).aestronglyMeasurable]
        simp [fQ, restrictE, Q]
      rw [hmap_int ν₁, hmap_int ν₂, hmap_int ν₃, hmap_int ν₄] at h3
      rw [← h2, ← h1, h3]
    let C_lam : ℂ → ℂ := fun w =>
      (cauchyTransform m₁ w - cauchyTransform m₂ w) +
        Complex.I * (cauchyTransform m₃ w - cauchyTransform m₄ w)
    have hC_lam_an : AnalyticOnNhd ℂ C_lam Eᶜ := by
      have h1 := analyticOnNhd_cauchyTransform hE_comp m₁ (hm_suppE ν₁)
      have h2 := analyticOnNhd_cauchyTransform hE_comp m₂ (hm_suppE ν₂)
      have h3 := analyticOnNhd_cauchyTransform hE_comp m₃ (hm_suppE ν₃)
      have h4 := analyticOnNhd_cauchyTransform hE_comp m₄ (hm_suppE ν₄)
      exact (h1.sub h2).add (analyticOnNhd_const.mul (h3.sub h4))
    have hC_lam_eq_out : ∀ w : ℂ, R' < ‖w‖ → C_lam w = cauchyTransform μC w := by
      intro w hw
      have hsμ := cauchyTransform_laurent hR'_pos.le μC hsupp_R' hw
      have hs1 := cauchyTransform_laurent hR'_pos.le m₁ (hm_suppR' ν₁) hw
      have hs2 := cauchyTransform_laurent hR'_pos.le m₂ (hm_suppR' ν₂) hw
      have hs3 := cauchyTransform_laurent hR'_pos.le m₃ (hm_suppR' ν₃) hw
      have hs4 := cauchyTransform_laurent hR'_pos.le m₄ (hm_suppR' ν₄) hw
      have hs_lam := (hs1.sub hs2).add ((hs3.sub hs4).mul_left Complex.I)
      have hterm_eq : ∀ n : ℕ,
          (w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₁ - w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₂) +
            Complex.I * (w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₃ - w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂m₄) =
          w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂μC := by
        intro n; rw [hmoments n]; ring
      have hs_lam' : HasSum (fun n : ℕ => w⁻¹ ^ (n + 1) * ∫ z : ℂ, z ^ n ∂μC) (C_lam w) := by
        simpa only [hterm_eq] using hs_lam
      exact hs_lam'.unique hsμ
    have hVE : V ⊆ Eᶜ := fun z hz hE => hE.2 hz
    have hC_lam_an_V : AnalyticOnNhd ℂ C_lam V := hC_lam_an.mono hVE
    have hT_ser : HasFPowerSeriesOnBall (fun w => p.sum (w - w₀)) p w₀ p.radius :=
      ⟨le_rfl, hp_pos, fun {y} hy => by simpa using p.hasSum hy⟩
    have hT_an : AnalyticOnNhd ℂ (fun w => p.sum (w - w₀)) (ball w₀ R₀) := fun w hw => by
      have hw_eb : w ∈ Metric.eball w₀ p.radius := by
        rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_toReal hp_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff hR₀).mpr (by simpa [Metric.mem_ball] using hw)
      exact hT_ser.analyticAt_of_mem hw_eb
    have hw₀_V : w₀ ∈ V := Metric.self_subset_thickening hδ_pos _ (left_mem_segment ℝ w₀ a)
    have ha_V : a ∈ V := Metric.self_subset_thickening hδ_pos _ (right_mem_segment ℝ w₀ a)
    have hconv_inter : Convex ℝ (V ∩ ball w₀ R₀) :=
      (convex_corridor w₀ a δ).inter (convex_ball w₀ R₀)
    have hev_w₀ : C_lam =ᶠ[𝓝 w₀] (fun w => p.sum (w - w₀)) := by
      obtain ⟨r, hr⟩ := hp
      have hout : {w : ℂ | R' < ‖w‖} ∈ 𝓝 w₀ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show R' < ‖w₀‖ by linarith)
      filter_upwards [hout, Metric.eball_mem_nhds w₀ hr.r_pos] with w hw_out hw_eb
      rw [hC_lam_eq_out w hw_out]
      have hw' : w - w₀ ∈ Metric.eball (0 : ℂ) r := by
        simpa [Metric.mem_eball, edist_eq_enorm_sub] using hw_eb
      have h1 := hr.hasSum hw'
      have h2 := hT_ser.hasSum (Metric.eball_subset_eball hr.r_le hw')
      have hrew : w₀ + (w - w₀) = w := by ring
      rw [hrew] at h1
      exact h1.unique (by simpa [hrew] using h2)
    have hEq_inter : Set.EqOn C_lam (fun w => p.sum (w - w₀)) (V ∩ ball w₀ R₀) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (hC_lam_an_V.mono Set.inter_subset_left) (hT_an.mono Set.inter_subset_right)
        hconv_inter.isPreconnected ⟨hw₀_V, mem_ball_self hR₀⟩
        (hev_w₀.filter_mono nhdsWithin_le_nhds).frequently
    rcases Metric.isOpen_iff.mp (isOpen_corridor w₀ a δ) a ha_V with ⟨ε, hε, hball_V⟩
    exact ha_sing ⟨ε, hε, C_lam, hC_lam_an_V.mono hball_V,
      hEq_inter.mono (Set.inter_subset_inter_left _ hball_V)⟩
  push Not at hnot_bdd
  rcases hnot_bdd with ⟨Q, hQ⟩
  set c := ∫ z : ℂ, Q.eval z ∂μC
  have hc_pos : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hQ
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  let P : Polynomial ℂ := Polynomial.C c⁻¹ * Q
  refine ⟨E, P, hE_comp, hE_sub, hE_ne, hHE_le, ?_, ?_⟩
  · simp_rw [P, Polynomial.eval_mul, Polynomial.eval_C]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hc_ne
  · intro z hz
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv]
    have hz_le : ‖Q.eval z‖ ≤ ‖(⟨fun x : E => Q.eval (x : ℂ), Q.continuous.comp continuous_subtype_val⟩ : C(E, ℂ))‖ :=
      ContinuousMap.norm_coe_le_norm
        (⟨fun x : E => Q.eval (x : ℂ), Q.continuous.comp continuous_subtype_val⟩ : C(E, ℂ)) ⟨z, hz⟩
    rw [inv_mul_lt_iff₀ hc_pos]
    linarith

end Jsp0863
