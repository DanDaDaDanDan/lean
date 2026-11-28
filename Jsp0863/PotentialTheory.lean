import Jsp0863.Defs
import Jsp0863.EnergyPositivity
import Jsp0863.Discretization
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Equilibrium Measure and Fekete–Szegő Theorem

Establishes:
1. Weak*-continuity of `μ ↦ ∫ g d(μ × μ)` on `ProbabilityMeasure K` for compact `K`.
2. Weak*-lower semicontinuity of `logEnergy` on `ProbabilityMeasure K`, existence and
   uniqueness of the equilibrium measure `equilibMeasure K` on nonpolar compact `K`.
3. The Fekete–Szegő theorem: `compactTransfiniteDiam K = logCap K` for compact nonempty `K`.
-/

open scoped ENNReal NNReal Topology Classical
open MeasureTheory Metric Set Filter Real

namespace Jsp0863

/-! ## Small `EReal` / `Measure` helpers -/

lemma ereal_coe_ennreal_eq_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (x : EReal) = (x.toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hx]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

lemma ereal_coe_ennreal_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

lemma ereal_coe_ennreal_sub_le_sub_right {a b : ℝ≥0∞} {c : ℝ} (h : a ≤ b) :
    (a : EReal) - (c : EReal) ≤ (b : EReal) - (c : EReal) := by
  by_cases hb : b = ⊤
  · rw [hb, EReal.coe_ennreal_top, EReal.top_sub_coe]; exact le_top
  · have ha : a ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hb))
    rw [ereal_coe_ennreal_eq_toReal ha, ereal_coe_ennreal_eq_toReal hb,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact sub_le_sub_right (ENNReal.toReal_mono hb h) c

lemma measure_smul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (c • μ).prod ν = c • (μ.prod ν) := by
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top μ Set.univ)]⟩
  refine Measure.prod_eq fun s t hs ht => ?_
  simp [Measure.prod_prod, mul_assoc]

lemma measure_prod_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.prod (c • ν) = c • (μ.prod ν) := by
  have : IsFiniteMeasure (c • ν) :=
    ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top ν Set.univ)]⟩
  refine Measure.prod_eq fun s t hs ht => ?_
  simp [Measure.prod_prod, mul_left_comm]

/-! ## Section 1: Weak*-continuity of product integrals -/

/-- For compact `K`, `μ ↦ ∫ p, g p ∂(μ × μ)` is continuous on `ProbabilityMeasure K`
for every `g : C(K × K, ℝ)`. -/
lemma continuous_integral_prod_of_continuous {K : Set ℂ} (hK : IsCompact K) (g : C(K × K, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure K =>
      ∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Tset : Set C(K × K, ℝ) :=
    {h | ∃ (n : ℕ) (a b : Fin n → C(K, ℝ)), ∀ p : K × K, h p = ∑ i : Fin n, a i p.1 * b i p.2}
  let T : Subalgebra ℝ C(K × K, ℝ) :=
    { carrier := Tset
      mul_mem' := by
        rintro f₁ f₂ ⟨n₁, a₁, b₁, hf₁⟩ ⟨n₂, a₂, b₂, hf₂⟩
        let e : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
        refine ⟨n₁ * n₂, fun k => a₁ (e k).1 * a₂ (e k).2, fun k => b₁ (e k).1 * b₂ (e k).2, ?_⟩
        intro p
        rw [ContinuousMap.mul_apply, hf₁ p, hf₂ p, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv e
          (fun k => (a₁ (e k).1 * a₂ (e k).2) p.1 * (b₁ (e k).1 * b₂ (e k).2) p.2)
          (fun q : Fin n₁ × Fin n₂ => a₁ q.1 p.1 * b₁ q.1 p.2 * (a₂ q.2 p.1 * b₂ q.2 p.2))
          (fun k => by simp only [ContinuousMap.mul_apply]; ring)).symm
      one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun p => by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨n₁, a₁, b₁, hf₁⟩ ⟨n₂, a₂, b₂, hf₂⟩
        refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, fun p => ?_⟩
        rw [ContinuousMap.add_apply, hf₁ p, hf₂ p, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [Fin.append]
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun p => by simp⟩
      algebraMap_mem' := fun c => ⟨1, fun _ => ContinuousMap.const K c, fun _ => 1, fun p => by simp⟩ }
  have hsep : T.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ ≠ x₂
    · let f : C(K, ℝ) := ⟨fun x => dist x x₁, continuous_id.dist continuous_const⟩
      let h : C(K × K, ℝ) := ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
      have hh : h ∈ T := ⟨1, fun _ => f, fun _ => 1, fun p => by simp [h]⟩
      refine ⟨h, ⟨h, hh, rfl⟩, ?_⟩
      intro heq
      have h0 : dist x₂ x₁ = 0 := by simpa [h, f] using heq.symm
      exact hx (dist_eq_zero.mp h0).symm
    · push Not at hx
      have hy : y₁ ≠ y₂ := fun h => hne (Prod.ext hx h)
      let f : C(K, ℝ) := ⟨fun y => dist y y₁, continuous_id.dist continuous_const⟩
      let h : C(K × K, ℝ) := ⟨fun p => f p.2, f.continuous.comp continuous_snd⟩
      have hh : h ∈ T := ⟨1, fun _ => 1, fun _ => f, fun p => by simp [h]⟩
      refine ⟨h, ⟨h, hh, rfl⟩, ?_⟩
      intro heq
      have h0 : dist y₂ y₁ = 0 := by simpa [h, f] using heq.symm
      exact hy (dist_eq_zero.mp h0).symm
  have hdense : T.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints T hsep
  have hcont_T : ∀ h ∈ T, Continuous (fun μ : ProbabilityMeasure K =>
      ∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) := by
    rintro h ⟨n, a, b, hh⟩
    have hrew : (fun μ : ProbabilityMeasure K => ∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) =
        fun μ : ProbabilityMeasure K => ∑ i : Fin n, (∫ x : K, a i x ∂μ) * (∫ y : K, b i y ∂μ) := by
      ext μ
      have hint_term : ∀ i : Fin n, Integrable (fun p : K × K => a i p.1 * b i p.2)
          (μ.toMeasure.prod μ.toMeasure) := fun i =>
        Integrable.of_bound (by fun_prop : Continuous fun p : K × K => a i p.1 * b i p.2).aestronglyMeasurable
          (‖a i‖ * ‖b i‖) (Filter.Eventually.of_forall fun p => by
            rw [norm_mul]
            exact mul_le_mul ((a i).norm_coe_le_norm p.1) ((b i).norm_coe_le_norm p.2)
              (norm_nonneg _) (norm_nonneg _))
      calc ∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)
          = ∫ p : K × K, ∑ i : Fin n, a i p.1 * b i p.2 ∂(μ.toMeasure.prod μ.toMeasure) := by
              congr 1; ext p; exact hh p
        _ = ∑ i : Fin n, ∫ p : K × K, a i p.1 * b i p.2 ∂(μ.toMeasure.prod μ.toMeasure) :=
              integral_finsetSum _ fun i _ => hint_term i
        _ = ∑ i : Fin n, (∫ x : K, a i x ∂μ) * (∫ y : K, b i y ∂μ) := by
              congr 1; ext i; exact integral_prod_mul (a i) (b i)
    rw [hrew]
    refine continuous_finsetSum _ fun i _ => ?_
    have hcont_c : ∀ f : C(K, ℝ), Continuous (fun μ : ProbabilityMeasure K => ∫ x : K, f x ∂μ) := by
      intro f
      rw [continuous_iff_continuousAt]
      intro μ₀
      let fb : BoundedContinuousFunction K ℝ := BoundedContinuousFunction.mkOfCompact f
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) fb
    exact (hcont_c (a i)).mul (hcont_c (b i))
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hg_cl : g ∈ closure (T : Set C(K × K, ℝ)) := by
    have : g ∈ T.topologicalClosure := by rw [hdense]; trivial
    exact this
  rcases Metric.mem_closure_iff.mp hg_cl (ε / 3) (by positivity) with ⟨h, hhT, hgh⟩
  rw [dist_eq_norm] at hgh
  have hh_cont := Metric.continuousAt_iff'.mp ((hcont_T h hhT).continuousAt (x := μ₀)) (ε / 3) (by positivity)
  filter_upwards [hh_cont] with μ hμ
  have hlip : ∀ ν : ProbabilityMeasure K,
      |(∫ p : K × K, g p ∂(ν.toMeasure.prod ν.toMeasure)) -
        (∫ p : K × K, h p ∂(ν.toMeasure.prod ν.toMeasure))| ≤ ‖g - h‖ := by
    intro ν
    have hint_f : ∀ f : C(K × K, ℝ), Integrable f (ν.toMeasure.prod ν.toMeasure) := fun f =>
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm p)
    rw [← integral_sub (hint_f g) (hint_f h), ← Real.norm_eq_abs]
    calc ‖∫ p : K × K, (g p - h p) ∂(ν.toMeasure.prod ν.toMeasure)‖
        ≤ ∫ _p : K × K, ‖g - h‖ ∂(ν.toMeasure.prod ν.toMeasure) :=
          norm_integral_le_of_norm_le (integrable_const _)
            (Filter.Eventually.of_forall fun p => (g - h).norm_coe_le_norm p)
      _ = ‖g - h‖ := by simp
  have h1 := hlip μ
  have h2 := hlip μ₀
  rw [Real.dist_eq] at hμ ⊢
  have heq : (∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) =
    ((∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure))) +
    (((∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure))) +
    ((∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)))) := by ring
  rw [heq]
  have ha := abs_add_le
    ((∫ p : K × K, g p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)))
    (((∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure))) +
    ((∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure))))
  have hb := abs_add_le
    ((∫ p : K × K, h p ∂(μ.toMeasure.prod μ.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)))
    ((∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)))
  have hrev : |(∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure))| =
    |(∫ p : K × K, g p ∂(μ₀.toMeasure.prod μ₀.toMeasure)) -
      (∫ p : K × K, h p ∂(μ₀.toMeasure.prod μ₀.toMeasure))| := abs_sub_comm _ _
  linarith

/-- Support of `toComplexMeasure μ` lies in `K` for any closed `K`. -/
lemma toComplexMeasure_compl_eq_zero {K : Set ℂ} (hK : IsClosed K) (μ : ProbabilityMeasure K) :
    toComplexMeasure μ Kᶜ = 0 := by
  unfold toComplexMeasure
  rw [Measure.map_apply continuous_subtype_val.measurable hK.isOpen_compl.measurableSet]
  have : ((↑) : K → ℂ) ⁻¹' Kᶜ = ∅ := by ext ⟨x, hx⟩; simp
  rw [this, measure_empty]

/-- `toComplexMeasure` is injective on `ProbabilityMeasure K` when `K` is closed. -/
lemma toComplexMeasure_injective {K : Set ℂ} (hK : IsClosed K) :
    Function.Injective (toComplexMeasure (K := K)) := by
  intro μ₁ μ₂ hEq
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hinj : MeasurableEmbedding ((↑) : K → ℂ) :=
    hK.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet (((↑) : K → ℂ) '' s) := hinj.measurableSet_image.mpr hs
  have h1 := congr_arg (fun m : Measure ℂ => m (((↑) : K → ℂ) '' s)) hEq
  simp only [toComplexMeasure, Measure.map_apply continuous_subtype_val.measurable hs',
    Set.preimage_image_eq _ Subtype.val_injective] at h1
  exact h1

/-- Product of `toComplexMeasure` is the pushforward of the product measure on `K × K`. -/
lemma toComplexMeasure_prod_eq_map {K : Set ℂ} (μ ν : ProbabilityMeasure K) :
    (toComplexMeasure μ).prod (toComplexMeasure ν) =
      (μ.toMeasure.prod ν.toMeasure).map (Prod.map ((↑) : K → ℂ) ((↑) : K → ℂ)) := by
  unfold toComplexMeasure
  exact Measure.map_prod_map μ.toMeasure ν.toMeasure
    continuous_subtype_val.measurable continuous_subtype_val.measurable

/-- For compactly supported probability measures on `closedBall 0 R`, `mutualLogEnergy`
can be written in terms of the nonnegative shifted kernel `logKernelENN (2 * max R 1)`. -/
lemma mutualLogEnergy_eq_lintegral_logKernelENN
    (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0) :
    mutualLogEnergy ν₁ ν₂ =
      ((∫⁻ p : ℂ × ℂ, logKernelENN (2 * max R 1) p.1 p.2 ∂(ν₁.prod ν₂) : ℝ≥0∞) : EReal) -
        (Real.log (2 * max R 1) : EReal) := by
  set D := 2 * max R 1
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hae := ae_norm_sub_le_of_support_closedBall ν₁ ν₂ hsupp₁ hsupp₂
  have hpt : ∀ᵐ p : ℂ × ℂ ∂(ν₁.prod ν₂),
      logInvPosENN p.1 p.2 + ENNReal.ofReal (Real.log D) =
        logKernelENN D p.1 p.2 + logPosENN p.1 p.2 := by
    filter_upwards [hae] with p hp
    by_cases hEq : p.1 = p.2
    · simp [logInvPosENN, logKernelENN, hEq]
    · have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      have hlog_le : Real.log ‖p.1 - p.2‖ ≤ Real.log D := Real.log_le_log hpos hp
      simp only [logInvPosENN, logKernelENN, logPosENN, hEq, ↓reduceIte]
      rw [← ENNReal.ofReal_add (le_max_left _ _) hlogD_nn,
        ← ENNReal.ofReal_add (by linarith) (le_max_left _ _)]
      congr 1
      by_cases h1 : 0 ≤ Real.log ‖p.1 - p.2‖
      · rw [max_eq_left (by linarith), max_eq_right h1]; ring
      · push Not at h1
        rw [max_eq_right (by linarith), max_eq_left h1.le]; ring
  have hsum : (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)) + ENNReal.ofReal (Real.log D) =
      (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
        (∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)) := by
    calc (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)) + ENNReal.ofReal (Real.log D)
        = (∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)) +
            ∫⁻ _p : ℂ × ℂ, ENNReal.ofReal (Real.log D) ∂(ν₁.prod ν₂) := by simp
      _ = ∫⁻ p : ℂ × ℂ, (logInvPosENN p.1 p.2 + ENNReal.ofReal (Real.log D)) ∂(ν₁.prod ν₂) :=
            (lintegral_add_left measurable_logInvPosENN _).symm
      _ = ∫⁻ p : ℂ × ℂ, (logKernelENN D p.1 p.2 + logPosENN p.1 p.2) ∂(ν₁.prod ν₂) :=
            lintegral_congr_ae hpt
      _ = (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
            (∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)) :=
            lintegral_add_left (measurable_logKernelENN D) _
  have hpos_lt : ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.log D)))
    calc ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)
        ≤ ∫⁻ _p : ℂ × ℂ, ENNReal.ofReal (Real.log D) ∂(ν₁.prod ν₂) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with p hp
          unfold logPosENN
          refine ENNReal.ofReal_le_ofReal (max_le hlogD_nn ?_)
          by_cases h0 : ‖p.1 - p.2‖ = 0
          · rw [h0, Real.log_zero]; exact hlogD_nn
          · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hp
      _ = ENNReal.ofReal (Real.log D) := by simp
  have hD_lt : ENNReal.ofReal (Real.log D) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold mutualLogEnergy
  set A := ∫⁻ p : ℂ × ℂ, logInvPosENN p.1 p.2 ∂(ν₁.prod ν₂)
  set B := ∫⁻ p : ℂ × ℂ, logPosENN p.1 p.2 ∂(ν₁.prod ν₂)
  set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)
  set C := ENNReal.ofReal (Real.log D)
  by_cases hA : A = ⊤
  · have hK : Kval = ⊤ := by
      by_contra hK_ne
      have h1 : A + C = ⊤ := by rw [hA, top_add]
      rw [hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hK_ne, hpos_lt⟩ h1
    rw [hA, hK, EReal.coe_ennreal_top, ereal_coe_ennreal_eq_toReal hpos_lt,
      EReal.top_sub_coe, EReal.top_sub_coe]
  · have hK : Kval ≠ ⊤ := by
      intro hKt
      have h1 : Kval + B = ⊤ := by rw [hKt, top_add]
      rw [← hsum] at h1
      exact ENNReal.add_ne_top.mpr ⟨hA, hD_lt⟩ h1
    have hreal : A.toReal + Real.log D = Kval.toReal + B.toReal := by
      have := congr_arg ENNReal.toReal hsum
      rw [ENNReal.toReal_add hA hD_lt, ENNReal.toReal_add hK hpos_lt,
        ENNReal.toReal_ofReal hlogD_nn] at this
      exact this
    rw [ereal_coe_ennreal_eq_toReal hA, ereal_coe_ennreal_eq_toReal hpos_lt,
      ereal_coe_ennreal_eq_toReal hK, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; linarith

/-- Monotone convergence: `∫⁻ logKernelENN (2 * max R 1) d(μC × μC)` is the supremum of
`ENNReal.ofReal (∫ logKernelTrunc (2 * max R 1) n d(μ × μ))`. -/
lemma lintegral_logKernelENN_eq_iSup_trunc {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hKR : K ⊆ closedBall (0 : ℂ) R) (μ : ProbabilityMeasure K) :
    ∫⁻ p : ℂ × ℂ, logKernelENN (2 * max R 1) p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ)) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ p : K × K, logKernelTrunc (2 * max R 1) (n : ℝ) p.1.1 p.2.1
        ∂(μ.toMeasure.prod μ.toMeasure)) := by
  set D := 2 * max R 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  have hnorm_le : ∀ p : K × K, ‖(p.1 : ℂ) - (p.2 : ℂ)‖ ≤ D := fun p => by
    have h1 : ‖(p.1 : ℂ)‖ ≤ R := by simpa using hKR p.1.2
    have h2 : ‖(p.2 : ℂ)‖ ≤ R := by simpa using hKR p.2.2
    calc ‖(p.1 : ℂ) - (p.2 : ℂ)‖ ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add h1 h2
      _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
  have htrunc_nn : ∀ (n : ℕ) (p : K × K), 0 ≤ logKernelTrunc D (n : ℝ) p.1.1 p.2.1 := by
    intro n p
    unfold logKernelTrunc
    split_ifs with heq
    · exact Nat.cast_nonneg n
    · refine le_min ?_ (Nat.cast_nonneg n)
      have hpos : 0 < ‖(p.1 : ℂ) - (p.2 : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      exact sub_nonneg.mpr (Real.log_le_log hpos (hnorm_le p))
  have hmono : Monotone fun (n : ℕ) (p : K × K) =>
      ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1) := by
    intro m n hmn p
    refine ENNReal.ofReal_le_ofReal ?_
    unfold logKernelTrunc
    split_ifs
    · exact Nat.cast_le.mpr hmn
    · exact min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hsup_pt : ∀ p : K × K,
      (⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1)) =
        logKernelENN D p.1.1 p.2.1 := by
    intro p
    unfold logKernelENN logKernelTrunc
    split_ifs with heq
    · simp_rw [ENNReal.ofReal_natCast]
      exact ENNReal.iSup_natCast
    · refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      refine le_iSup_of_le ⌈Real.log D - Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖⌉₊ ?_
      exact ENNReal.ofReal_le_ofReal (le_min le_rfl (Nat.le_ceil _))
  have hmeas_n : ∀ n : ℕ, Measurable (fun p : K × K =>
      ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1)) := fun n =>
    ENNReal.measurable_ofReal.comp ((continuous_logKernelTrunc D n hD_pos).comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).measurable
  rw [toComplexMeasure_prod_eq_map,
    lintegral_map (measurable_logKernelENN D) (continuous_subtype_val.prodMap continuous_subtype_val).measurable]
  calc ∫⁻ p : K × K, logKernelENN D p.1.1 p.2.1 ∂(μ.toMeasure.prod μ.toMeasure)
      = ∫⁻ p : K × K, (⨆ n : ℕ, ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1))
          ∂(μ.toMeasure.prod μ.toMeasure) := by
            congr 1; ext p; exact (hsup_pt p).symm
    _ = ⨆ n : ℕ, ∫⁻ p : K × K, ENNReal.ofReal (logKernelTrunc D (n : ℝ) p.1.1 p.2.1)
          ∂(μ.toMeasure.prod μ.toMeasure) := lintegral_iSup hmeas_n hmono
    _ = ⨆ n : ℕ, ENNReal.ofReal (∫ p : K × K, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
          ∂(μ.toMeasure.prod μ.toMeasure)) := by
            congr 1; ext n
            have hcont_n : Continuous (fun p : K × K => logKernelTrunc D (n : ℝ) p.1.1 p.2.1) :=
              (continuous_logKernelTrunc D n hD_pos).comp
                (continuous_subtype_val.prodMap continuous_subtype_val)
            let gn : C(K × K, ℝ) := ⟨_, hcont_n⟩
            have hint_n : Integrable (fun p : K × K => logKernelTrunc D (n : ℝ) p.1.1 p.2.1)
                (μ.toMeasure.prod μ.toMeasure) :=
              Integrable.of_bound hcont_n.aestronglyMeasurable ‖gn‖
                (Filter.Eventually.of_forall fun p => gn.norm_coe_le_norm p)
            exact (ofReal_integral_eq_lintegral_ofReal hint_n
              (Filter.Eventually.of_forall (htrunc_nn n))).symm

/-- Lower bound on `logEnergy` for any probability measure supported on `closedBall 0 R`. -/
lemma logEnergy_ge_neg_log {R : ℝ} (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hsupp : ν (closedBall (0 : ℂ) R)ᶜ = 0) :
    (-Real.log (2 * max R 1) : EReal) ≤ logEnergy ν := by
  rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN ν ν hsupp hsupp]
  have hsub := ereal_coe_ennreal_sub_le_sub_right (c := Real.log (2 * max R 1))
    (a := 0) (b := ∫⁻ p : ℂ × ℂ, logKernelENN (2 * max R 1) p.1 p.2 ∂(ν.prod ν)) bot_le
  simpa using hsub

lemma robinConst_ne_bot {K : Set ℂ} (hK : Bornology.IsBounded K) (hclosed : IsClosed K) :
    robinConst K ≠ ⊥ := by
  rcases hK.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hle : (-Real.log (2 * max R 1) : EReal) ≤ robinConst K := by
    refine le_iInf fun μ => ?_
    have hsupp : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hclosed μ)
    exact logEnergy_ge_neg_log (toComplexMeasure μ) hsupp
  intro hbot
  rw [hbot] at hle
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

/-- Existence of an energy minimizer on any nonempty compact set `K ⊂ ℂ`. -/
theorem exists_logEnergy_minimizer {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure K, logEnergy (toComplexMeasure μ) = robinConst K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  set D := 2 * max R 1
  have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
  let F : ProbabilityMeasure K → ℝ≥0∞ := fun μ =>
    ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ))
  have hF_lsc : ∀ c : ℝ≥0∞, IsClosed {μ : ProbabilityMeasure K | F μ ≤ c} := by
    intro c
    have heq : {μ : ProbabilityMeasure K | F μ ≤ c} =
        ⋂ n : ℕ, {μ : ProbabilityMeasure K |
          ENNReal.ofReal (∫ p : K × K, logKernelTrunc D (n : ℝ) p.1.1 p.2.1
            ∂(μ.toMeasure.prod μ.toMeasure)) ≤ c} := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      dsimp [F]
      rw [lintegral_logKernelENN_eq_iSup_trunc hK hKR μ, iSup_le_iff]
    rw [heq]
    refine isClosed_iInter fun n => ?_
    let gn : C(K × K, ℝ) :=
      ⟨fun p => logKernelTrunc D (n : ℝ) p.1.1 p.2.1,
        (continuous_logKernelTrunc D n hD_pos).comp
          (continuous_subtype_val.prodMap continuous_subtype_val)⟩
    have hcont : Continuous (fun μ : ProbabilityMeasure K =>
        ENNReal.ofReal (∫ p : K × K, gn p ∂(μ.toMeasure.prod μ.toMeasure))) :=
      ENNReal.continuous_ofReal.comp (continuous_integral_prod_of_continuous hK gn)
    exact isClosed_le hcont continuous_const
  set m : ℝ≥0∞ := ⨅ μ : ProbabilityMeasure K, F μ
  have hex_F : ∃ μ : ProbabilityMeasure K, F μ = m := by
    by_cases hm : m = ⊤
    · obtain ⟨μ₀⟩ := ‹Nonempty K›
      let δ : ProbabilityMeasure K := ⟨Measure.dirac μ₀, Measure.dirac.isProbabilityMeasure⟩
      refine ⟨δ, le_antisymm (hm.symm ▸ le_top) (iInf_le F δ)⟩
    · have hseq : ∀ k : ℕ, ∃ μ : ProbabilityMeasure K, F μ < m + ((k : ℝ≥0∞) + 1)⁻¹ := by
        intro k
        have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
        have hlt : m < m + ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hm hpos.ne'
        simpa [m, iInf_lt_iff] using hlt
      choose μs hμs using hseq
      obtain ⟨μ, -, hcl⟩ := (isCompact_univ (X := ProbabilityMeasure K)).exists_clusterPt
        (f := Filter.map μs atTop) (by simp)
      refine ⟨μ, le_antisymm ?_ (iInf_le F μ)⟩
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (ε : ℝ)⁻¹
      have hN_inv : (((N : ℝ≥0∞) + 1)⁻¹) ≤ (ε : ℝ≥0∞) := by
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        have h1 : (ε : ℝ)⁻¹ < (N : ℝ) + 1 := by linarith
        have h2 : ((N : ℝ) + 1)⁻¹ ≤ (ε : ℝ) := by
          rw [inv_le_comm₀ (by positivity) hε_pos]; exact h1.le
        have h3 : ENNReal.ofReal ((N : ℝ) + 1)⁻¹ ≤ ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_le_ofReal h2
        rw [ENNReal.ofReal_coe_nnreal] at h3
        have h4 : (((N : ℝ≥0∞) + 1)⁻¹) = ENNReal.ofReal ((N : ℝ) + 1)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        rwa [h4]
      have hmem : ∀ n ≥ N, μs n ∈ {ν : ProbabilityMeasure K | F ν ≤ m + (ε : ℝ≥0∞)} := by
        intro n hn
        have hn_le : ((n : ℝ≥0∞) + 1)⁻¹ ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by gcongr
        have hadd : m + ((n : ℝ≥0∞) + 1)⁻¹ ≤ m + (ε : ℝ≥0∞) := by
          gcongr; exact hn_le.trans hN_inv
        exact (hμs n).le.trans hadd
      have hcl_mem : μ ∈ closure {ν : ProbabilityMeasure K | F ν ≤ m + (ε : ℝ≥0∞)} := by
        rw [mem_closure_iff_clusterPt]
        exact hcl.mono (Filter.le_principal_iff.mpr
          (Filter.eventually_map.mpr (Filter.eventually_ge_atTop N |>.mono hmem)))
      rwa [(hF_lsc (m + (ε : ℝ≥0∞))).closure_eq] at hcl_mem
  rcases hex_F with ⟨μ, hμ⟩
  refine ⟨μ, le_antisymm ?_ (iInf_le _ μ)⟩
  refine le_iInf fun ν => ?_
  have hsupp : ∀ ρ : ProbabilityMeasure K, toComplexMeasure ρ (closedBall (0 : ℂ) R)ᶜ = 0 := fun ρ =>
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed ρ)
  rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ (hsupp μ) (hsupp μ),
    ← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ (hsupp ν) (hsupp ν)]
  exact ereal_coe_ennreal_sub_le_sub_right (hμ.le.trans (iInf_le F ν))

/-- Convex combination of two probability measures on `K`. -/
noncomputable def convexCombProb {K : Set ℂ} (μ₁ μ₂ : ProbabilityMeasure K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbabilityMeasure K :=
  ⟨ENNReal.ofReal (1 - t) • μ₁.toMeasure + ENNReal.ofReal t • μ₂.toMeasure, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    norm_num⟩

lemma toComplexMeasure_convexCombProb {K : Set ℂ} (μ₁ μ₂ : ProbabilityMeasure K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    toComplexMeasure (convexCombProb μ₁ μ₂ ht0 ht1) =
      ENNReal.ofReal (1 - t) • toComplexMeasure μ₁ + ENNReal.ofReal t • toComplexMeasure μ₂ := by
  change Measure.map ((↑) : K → ℂ)
      (ENNReal.ofReal (1 - t) • μ₁.toMeasure + ENNReal.ofReal t • μ₂.toMeasure) = _
  rw [Measure.map_add _ _ continuous_subtype_val.measurable, Measure.map_smul, Measure.map_smul]
  rfl

/-- Expansion of `logEnergy` of a convex combination of two compactly supported finite-energy
probability measures. -/
lemma logEnergy_convexComb
    (ν₁ ν₂ : Measure ℂ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {R : ℝ} (hsupp₁ : ν₁ (closedBall (0 : ℂ) R)ᶜ = 0) (hsupp₂ : ν₂ (closedBall (0 : ℂ) R)ᶜ = 0)
    (hfin₁ : logEnergy ν₁ ≠ ⊤) (hfin₂ : logEnergy ν₂ ≠ ⊤)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    logEnergy (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂) ≠ ⊤ ∧
      (logEnergy (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂)).toReal =
        (1 - t) ^ 2 * (logEnergy ν₁).toReal +
        2 * t * (1 - t) * (mutualLogEnergy ν₁ ν₂).toReal +
        t ^ 2 * (logEnergy ν₂).toReal := by
  set ρ : Measure ℂ := ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂
  have : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    norm_num
  have hsupp_ρ : ρ (closedBall (0 : ℂ) R)ᶜ = 0 := by
    simp [ρ, hsupp₁, hsupp₂]
  set D := 2 * max R 1
  have hmut_nt : mutualLogEnergy ν₁ ν₂ ≠ ⊤ :=
    (mutualLogEnergy_ne_top_and_le ν₁ ν₂ hsupp₁ hsupp₂ hfin₁ hfin₂).1
  have hK_eq : ∀ (σ₁ σ₂ : Measure ℂ) [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂],
      σ₁ (closedBall (0 : ℂ) R)ᶜ = 0 → σ₂ (closedBall (0 : ℂ) R)ᶜ = 0 →
      mutualLogEnergy σ₁ σ₂ ≠ ⊤ →
      (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(σ₁.prod σ₂) ≠ ⊤) ∧
        (mutualLogEnergy σ₁ σ₂).toReal =
          (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(σ₁.prod σ₂)).toReal - Real.log D := by
    intro σ₁ σ₂ _ _ hs₁ hs₂ hnt
    have heq := mutualLogEnergy_eq_lintegral_logKernelENN σ₁ σ₂ hs₁ hs₂
    set Kval := ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(σ₁.prod σ₂)
    have hK_nt : Kval ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
      exact hnt heq
    refine ⟨hK_nt, ?_⟩
    rw [heq, ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub, EReal.toReal_coe]
  have ⟨hK11_nt, hK11_r⟩ := hK_eq ν₁ ν₁ hsupp₁ hsupp₁ hfin₁
  have ⟨hK22_nt, hK22_r⟩ := hK_eq ν₂ ν₂ hsupp₂ hsupp₂ hfin₂
  have ⟨hK12_nt, hK12_r⟩ := hK_eq ν₁ ν₂ hsupp₁ hsupp₂ hmut_nt
  have hsymm : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₂.prod ν₁) =
      ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂) := by
    rw [lintegral_prod _ (measurable_logKernelENN D).aemeasurable,
      lintegral_prod _ (measurable_logKernelENN D).aemeasurable]
    have hcomm : ∀ x y : ℂ, logKernelENN D y x = logKernelENN D x y := fun x y => by
      unfold logKernelENN
      by_cases h : y = x
      · simp [h]
      · simp [h, Ne.symm h, norm_sub_rev]
    calc ∫⁻ x, ∫⁻ y, logKernelENN D x y ∂ν₁ ∂ν₂
        = ∫⁻ y, ∫⁻ x, logKernelENN D x y ∂ν₂ ∂ν₁ :=
            lintegral_lintegral_swap (measurable_logKernelENN D).aemeasurable
      _ = ∫⁻ y, ∫⁻ x, logKernelENN D y x ∂ν₂ ∂ν₁ := by
            congr 1; ext y; congr 1; ext x; exact hcomm y x
  set a := ENNReal.ofReal (1 - t)
  set b := ENNReal.ofReal t
  have ha_nt : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb_nt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprod_expand : ρ.prod ρ =
      (a * a) • (ν₁.prod ν₁) + (a * b) • (ν₁.prod ν₂) +
      (b * a) • (ν₂.prod ν₁) + (b * b) • (ν₂.prod ν₂) := by
    have : IsFiniteMeasure (a • ν₁) := ⟨by simp [a]⟩
    have : IsFiniteMeasure (b • ν₂) := ⟨by simp [b]⟩
    dsimp [ρ]
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
      measure_smul_prod a ha_nt, measure_prod_smul a ha_nt, measure_smul_prod a ha_nt, measure_prod_smul b hb_nt,
      measure_smul_prod b hb_nt, measure_prod_smul a ha_nt, measure_smul_prod b hb_nt, measure_prod_smul b hb_nt,
      smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  have hKρ : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ρ.prod ρ) =
      (a * a) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₁)) +
      (a * b) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
      (b * a) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)) +
      (b * b) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₂.prod ν₂)) := by
    rw [hprod_expand, lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
      hsymm]
    simp [smul_eq_mul]
  have hKρ_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ρ.prod ρ) ≠ ⊤ := by
    rw [hKρ]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt ha_nt) hK12_nt
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt hb_nt) hK22_nt
  have hρ_nt : logEnergy ρ ≠ ⊤ := by
    rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN ρ ρ hsupp_ρ hsupp_ρ,
      ereal_coe_ennreal_eq_toReal hKρ_nt, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  refine ⟨hρ_nt, ?_⟩
  have ⟨_, hKρ_r⟩ := hK_eq ρ ρ hsupp_ρ hsupp_ρ hρ_nt
  rw [mutualLogEnergy_self] at hKρ_r hK11_r hK22_r
  have hKρ_toReal : (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ρ.prod ρ)).toReal =
      (1 - t) ^ 2 * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₁)).toReal +
      2 * t * (1 - t) * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₁.prod ν₂)).toReal +
      t ^ 2 * (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(ν₂.prod ν₂)).toReal := by
    rw [hKρ,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt,
         ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt ha_nt) hK12_nt⟩)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt hb_nt) hK22_nt),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt,
         ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt⟩)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb_nt ha_nt) hK12_nt),
      ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt ha_nt) hK11_nt)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha_nt hb_nt) hK12_nt)]
    simp only [ENNReal.toReal_mul, a, b, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
      ENNReal.toReal_ofReal ht0]
    ring
  rw [hKρ_r, hKρ_toReal, hK11_r, hK12_r, hK22_r]
  ring

/-- Uniqueness of the equilibrium measure on any compact nonpolar `K ⊂ ℂ`. -/
theorem eq_of_isMin_logEnergy {K : Set ℂ} (hK : IsCompact K) (hcap : robinConst K ≠ ⊤)
    {μ₁ μ₂ : ProbabilityMeasure K}
    (h₁ : logEnergy (toComplexMeasure μ₁) = robinConst K)
    (h₂ : logEnergy (toComplexMeasure μ₂) = robinConst K) :
    μ₁ = μ₂ := by
  rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
  have hsupp₁ : toComplexMeasure μ₁ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ₁)
  have hsupp₂ : toComplexMeasure μ₂ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ₂)
  have hfin₁ : logEnergy (toComplexMeasure μ₁) ≠ ⊤ := h₁.symm ▸ hcap
  have hfin₂ : logEnergy (toComplexMeasure μ₂) ≠ ⊤ := h₂.symm ▸ hcap
  have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
  have ht0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let ρ := convexCombProb μ₁ μ₂ ht0 ht1
  have hρ_exp := logEnergy_convexComb (toComplexMeasure μ₁) (toComplexMeasure μ₂)
    hsupp₁ hsupp₂ hfin₁ hfin₂ ht0 ht1
  rw [← toComplexMeasure_convexCombProb μ₁ μ₂ ht0 ht1] at hρ_exp
  have hmin_ρ : robinConst K ≤ logEnergy (toComplexMeasure ρ) := iInf_le _ ρ
  have hmin_real : (robinConst K).toReal ≤ (logEnergy (toComplexMeasure ρ)).toReal :=
    EReal.toReal_le_toReal hmin_ρ hV_nb hρ_exp.1
  have hle_mut := (mutualLogEnergy_ne_top_and_le (toComplexMeasure μ₁) (toComplexMeasure μ₂)
    hsupp₁ hsupp₂ hfin₁ hfin₂).2
  have hzero : (logEnergy (toComplexMeasure μ₁)).toReal + (logEnergy (toComplexMeasure μ₂)).toReal -
      2 * (mutualLogEnergy (toComplexMeasure μ₁) (toComplexMeasure μ₂)).toReal = 0 := by
    have hρ_val : (logEnergy (toComplexMeasure ρ)).toReal =
        (1 - 1 / 2) ^ 2 * (robinConst K).toReal +
          2 * (1 / 2) * (1 - 1 / 2) * (mutualLogEnergy (toComplexMeasure μ₁) (toComplexMeasure μ₂)).toReal +
          (1 / 2) ^ 2 * (robinConst K).toReal := by
      have h := hρ_exp.2
      rw [h₁, h₂] at h
      exact h
    rw [h₁, h₂] at hle_mut ⊢
    linarith
  have hEqC := eq_of_energy_diff_eq_zero (toComplexMeasure μ₁) (toComplexMeasure μ₂)
    hsupp₁ hsupp₂ hfin₁ hfin₂ hzero
  exact toComplexMeasure_injective hK.isClosed hEqC

/-- The equilibrium measure of a nonempty compact set `K ⊂ ℂ`. -/
noncomputable def equilibMeasure {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ProbabilityMeasure K :=
  (exists_logEnergy_minimizer hK hne).choose

lemma logEnergy_equilibMeasure {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    logEnergy (toComplexMeasure (equilibMeasure hK hne)) = robinConst K :=
  (exists_logEnergy_minimizer hK hne).choose_spec

lemma logCap_pos_iff {K : Set ℂ} (hK : IsCompact K) :
    0 < logCap K ↔ K.Nonempty ∧ robinConst K ≠ ⊤ := by
  unfold logCap
  constructor
  · intro h
    split_ifs at h with hcond
    · exact ⟨hcond.1, hcond.2.1⟩
    · linarith
  · rintro ⟨hne, hnt⟩
    have hnb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
    rw [if_pos ⟨hne, hnt, hnb⟩]
    exact Real.exp_pos _

lemma log_logCap {K : Set ℂ} (hK : IsCompact K) (hcap : 0 < logCap K) :
    Real.log (logCap K) = -(robinConst K).toReal := by
  rcases (logCap_pos_iff hK).mp hcap with ⟨hne, hnt⟩
  have hnb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
  unfold logCap
  rw [if_pos ⟨hne, hnt, hnb⟩, Real.log_exp]

/-! ## Section 2: Fekete–Szegő Theorem (`compactTransfiniteDiam K = logCap K`) -/

/-- For a probability measure `μ`, the `(i, j)`-marginal of the `n`-fold product measure `μ^⊗n`
for `i ≠ j` is `μ × μ`. -/
private lemma map_pair_pi_eq_prod {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun x : Fin n → ℂ => (x i, x j)) = μ.prod μ := by
  have hmeas : Measurable (fun x : Fin n → ℂ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply hmeas (hA.prod hB)]
  have hpre : (fun x : Fin n → ℂ => (x i, x j)) ⁻¹' (A ×ˢ B) =
      Set.univ.pi (fun k : Fin n => if k = i then A else if k = j then B else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hxi, hxj⟩ k
      split_ifs with h1 h2
      · rwa [h1]
      · rwa [h2]
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ k : Fin n, μ (if k = i then A else if k = j then B else Set.univ) =
      μ A * μ B := by
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert i (insert j ((Finset.univ.erase i).erase j)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff, and_true]
      by_cases h1 : k = i
      · left; exact h1
      · by_cases h2 : k = j
        · right; left; exact h2
        · right; right; exact ⟨h2, h1⟩
    have hi_not : i ∉ insert j ((Finset.univ.erase i).erase j) := by simp [hij]
    have hj_not : j ∉ (Finset.univ.erase i).erase j := by simp
    rw [hsplit, Finset.prod_insert hi_not, Finset.prod_insert hj_not]
    simp only [↓reduceIte, hij.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        μ (if k = i then A else if k = j then B else Set.univ) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, mul_one]
  exact hprod

/-- Counting the strictly ordered pairs in `Fin n`. -/
private lemma card_lt_pairs (n : ℕ) :
    (∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card = n * (n - 1) := by
    have hsum : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card +
        (Finset.univ.filter (fun j : Fin n => j < i)).card = n - 1 := by
      intro i
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
          (Finset.univ.filter (fun j : Fin n => j < i)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2
      have hunion : Finset.univ.filter (fun j : Fin n => i < j) ∪
          Finset.univ.filter (fun j : Fin n => j < i) = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro (h | h)
          · exact ne_of_gt h
          · exact ne_of_lt h
        · intro hne
          rcases lt_or_gt_of_ne hne with h | h
          · right; exact h
          · left; exact h
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hsymm : ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => j < i)).card =
        ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    calc 2 * ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card
        = (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card) +
          (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => j < i)).card) := by rw [hsymm, two_mul]
      _ = ∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card +
            (Finset.univ.filter (fun j : Fin n => j < i)).card) := (Finset.sum_add_distrib).symm
      _ = ∑ _i : Fin n, (n - 1) := Finset.sum_congr rfl fun i _ => hsum i
      _ = n * (n - 1) := by simp
  rcases n with _ | m
  · simp
  · have hcast : (2 : ℝ) * ∑ i : Fin (m + 1), ((Finset.univ.filter (fun j : Fin (m + 1) => i < j)).card : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith

/-- First half of Fekete–Szegő: `logCap K ≤ compactTransfiniteDiam K`. -/
theorem logCap_le_compactTransfiniteDiam {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    logCap K ≤ compactTransfiniteDiam K := by
  by_cases hcap : 0 < logCap K
  · rcases (logCap_pos_iff hK).mp hcap with ⟨_, hnt⟩
    rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
    set D := 2 * max R 1
    let μ := equilibMeasure hK hne
    let μC := toComplexMeasure μ
    have hsuppK : μC Kᶜ = 0 := toComplexMeasure_compl_eq_zero hK.isClosed μ
    have hsuppR : μC (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hKR) hsuppK
    have hE_eq : logEnergy μC = robinConst K := logEnergy_equilibMeasure hK hne
    unfold compactTransfiniteDiam
    refine le_ciInf fun k => ?_
    set n := k + 2
    have hn2 : 2 ≤ n := by omega
    have hn_r2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
    let P : Measure (Fin n → ℂ) := Measure.pi (fun _ : Fin n => μC)
    have hP_K : ∀ᵐ x : Fin n → ℂ ∂P, ∀ i : Fin n, x i ∈ K := by
      rw [ae_all_iff]
      intro i
      have h1 : P {x : Fin n → ℂ | x i ∈ Kᶜ} = 0 := by
        have hpre : {x : Fin n → ℂ | x i ∈ Kᶜ} =
            Set.univ.pi (fun j : Fin n => if j = i then Kᶜ else Set.univ) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          constructor
          · intro hx j; split_ifs with h; exact h ▸ hx; trivial
          · intro h; simpa using h i
        rw [hpre, Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hsuppK])
      simpa [ae_iff] using h1
    have hK_fin : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) ≠ ⊤ := by
      have heq := mutualLogEnergy_eq_lintegral_logKernelENN μC μC hsuppR hsuppR
      rw [mutualLogEnergy_self, hE_eq] at heq
      intro htop
      rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at heq
      exact hnt heq
    have hmeas_pair : ∀ (i j : Fin n), Measurable fun x : Fin n → ℂ => logKernelENN D (x i) (x j) :=
      fun i j => (measurable_logKernelENN D).comp (f := fun x : Fin n → ℂ => (x i, x j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have hsum_int : ∫⁻ x : Fin n → ℂ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) ∂P =
        ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) := by
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hmeas_pair i j]
      have hterm : ∀ i : Fin n, ∫⁻ x : Fin n → ℂ,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) ∂P =
          ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ≥0∞) *
            ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) := by
        intro i
        rw [lintegral_finsetSum _ fun j _ => hmeas_pair i j]
        have hpair : ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            ∫⁻ x : Fin n → ℂ, logKernelENN D (x i) (x j) ∂P =
              ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC) := by
          intro j hj
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
          rw [← map_pair_pi_eq_prod μC hij,
            lintegral_map (measurable_logKernelENN D) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      rw [← card_lt_pairs n, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      congr 1; ext i; exact (ENNReal.ofReal_natCast _).symm
    have hsum_lt_top : ∫⁻ x : Fin n → ℂ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) ∂P < ⊤ := by
      rw [hsum_int]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_fin.lt_top
    have hae_fin : ∀ᵐ x : Fin n → ℂ ∂P,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j)) ≠ ⊤ :=
      (ae_lt_top (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        hmeas_pair i j) hsum_lt_top.ne).mono fun _ hx => hx.ne
    have hdist_of_fin : ∀ x : Fin n → ℂ,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j)) ≠ ⊤ →
        ∀ i j : Fin n, i < j → x i ≠ x j := by
      intro x hxfin i j hij hEq
      have htop : logKernelENN D (x i) (x j) = ⊤ := by simp [logKernelENN, hEq]
      have hle1 : logKernelENN D (x i) (x j) ≤
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i < j'), logKernelENN D (x i) (x j') :=
        Finset.single_le_sum (f := fun j' => logKernelENN D (x i) (x j')) (fun _ _ => bot_le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      have hle2 : (∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i < j'), logKernelENN D (x i) (x j')) ≤
          ∑ i' : Fin n, ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i' < j'), logKernelENN D (x i') (x j') :=
        Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.univ.filter (fun j' : Fin n => i' < j'), logKernelENN D (x i') (x j'))
          (fun _ _ => bot_le) (Finset.mem_univ i)
      rw [htop] at hle1
      exact hxfin (top_unique (hle1.trans hle2))
    have hd_pos : 0 < nthDiam K n := by
      rcases (hP_K.and hae_fin).exists with ⟨x, hxK, hxfin⟩
      have hdist := hdist_of_fin x hxfin
      have hvp_pos : 0 < vandermondeProd x := by
        unfold vandermondeProd
        exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))
      have hle_d : (vandermondeProd x) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiam K n :=
        le_csSup (nthDiam_bddAbove hK.isBounded n) ⟨x, hxK, rfl⟩
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hvp_pos _) hle_d
    have hpt_ge : ∀ᵐ x : Fin n → ℂ ∂P,
        ENNReal.ofReal (((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (nthDiam K n))) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j) := by
      filter_upwards [hP_K, hae_fin] with x hxK hxfin
      have hdist := hdist_of_fin x hxfin
      have hnorm_le : ∀ i j : Fin n, ‖x i - x j‖ ≤ D := fun i j => by
        have h1 : ‖x i‖ ≤ R := by simpa using hKR (hxK i)
        have h2 : ‖x j‖ ≤ R := by simpa using hKR (hxK j)
        calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add h1 h2
          _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
      have hterm_nn : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          0 ≤ Real.log D - Real.log ‖x i - x j‖ := fun i j hj => by
        have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))
        exact sub_nonneg.mpr (Real.log_le_log hpos (hnorm_le i j))
      have hsum_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), logKernelENN D (x i) (x j)) =
          ENNReal.ofReal (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (Real.log D - Real.log ‖x i - x j‖)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (hterm_nn i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (hterm_nn i)]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [logKernelENN, hdist i j (Finset.mem_filter.mp hj).2]
      rw [hsum_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvp_pos : 0 < vandermondeProd x := by
        unfold vandermondeProd
        exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))
      have hvp_le : (vandermondeProd x) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiam K n :=
        le_csSup (nthDiam_bddAbove hK.isBounded n) ⟨x, hxK, rfl⟩
      have hlog_vp : Real.log (vandermondeProd x) ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log (nthDiam K n) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hvp_pos _) hvp_le
        rw [Real.log_rpow hvp_pos] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have hcancel : ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) = 1 := by
          have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn_ne, hn1_ne]
        linarith [show ((n : ℝ) * ((n : ℝ) - 1) / 2) * (((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * Real.log (vandermondeProd x)) =
            Real.log (vandermondeProd x) by rw [← mul_assoc, hcancel, one_mul]]
      have hlog_sum : Real.log (vandermondeProd x) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), Real.log ‖x i - x j‖ := by
        unfold vandermondeProd
        rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j hj =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))).ne')]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Real.log_prod fun j hj =>
          (norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (Finset.mem_filter.mp hj).2))).ne'
      have hsum_split : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (Real.log D - Real.log ‖x i - x j‖)) =
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log D - Real.log (vandermondeProd x) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
          card_lt_pairs n, hlog_sum]
      rw [hsum_split]
      linarith
    have hint_ge := lintegral_mono_ae hpt_ge
    rw [lintegral_const, measure_univ, mul_one, hsum_int] at hint_ge
    have hK_real : Real.log D - Real.log (nthDiam K n) ≤
        (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC)).toReal := by
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin) hint_ge
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn_pos.le] at htoReal
      by_cases hsign : 0 ≤ Real.log D - Real.log (nthDiam K n)
      · rw [ENNReal.toReal_ofReal (mul_nonneg hn_pos.le hsign)] at htoReal
        exact (mul_le_mul_iff_right₀ hn_pos).mp htoReal
      · push Not at hsign
        exact le_trans hsign.le ENNReal.toReal_nonneg
    have hE_real : (robinConst K).toReal =
        (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂(μC.prod μC)).toReal - Real.log D := by
      have heq := mutualLogEnergy_eq_lintegral_logKernelENN μC μC hsuppR hsuppR
      rw [mutualLogEnergy_self, hE_eq] at heq
      rw [heq, ereal_coe_ennreal_eq_toReal hK_fin, ← EReal.coe_sub, EReal.toReal_coe]
    have hlog_le : Real.log (logCap K) ≤ Real.log (nthDiam K n) := by
      rw [log_logCap hK hcap, hE_real]; linarith
    exact (Real.log_le_log_iff hcap hd_pos).mp hlog_le
  · push Not at hcap
    exact le_trans hcap (compactTransfiniteDiam_nonneg hne)

/-- Existence of Fekete points achieving `nthDiam K n` for `n ≥ 2` on compact nonempty `K`. -/
private lemma exists_fekete_points {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : Fin n → K,
      (vandermondeProd (fun i => (z i : ℂ))) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) =
        nthDiam K n := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  have hexp_nn : 0 ≤ (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by norm_num) (by nlinarith)
  let f : (Fin n → K) → ℝ := fun z =>
    (vandermondeProd (fun i => (z i : ℂ))) ^ ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
  have hf_cont : Continuous f := by
    have hvp_cont : Continuous (fun z : Fin n → K => vandermondeProd (fun i => (z i : ℂ))) := by
      unfold vandermondeProd
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      exact ((continuous_subtype_val.comp (continuous_apply i)).sub
        (continuous_subtype_val.comp (continuous_apply j))).norm
    exact hvp_cont.rpow_const fun _ => Or.inr hexp_nn
  obtain ⟨z, -, hz_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  refine ⟨z, le_antisymm ?_ ?_⟩
  · exact le_csSup (nthDiam_bddAbove hK.isBounded n) ⟨fun i => (z i : ℂ), fun i => (z i).2, rfl⟩
  · refine csSup_le ?_ ?_
    · rcases hne with ⟨x₀, hx₀⟩
      exact ⟨_, fun _ => x₀, fun _ => hx₀, rfl⟩
    · rintro r ⟨w, hwK, rfl⟩
      have hmax := hz_max (Set.mem_univ (fun i : Fin n => (⟨w i, hwK i⟩ : K)))
      exact hmax

/-- Second half of Fekete–Szegő: `compactTransfiniteDiam K ≤ logCap K`. -/
theorem compactTransfiniteDiam_le_logCap {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    compactTransfiniteDiam K ≤ logCap K := by
  by_cases hd : 0 < compactTransfiniteDiam K
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hne.to_subtype
    rcases hK.isBounded.subset_closedBall (0 : ℂ) with ⟨R, hKR⟩
    set D := 2 * max R 1
    have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right R (1 : ℝ)]
    have hfek : ∀ k : ℕ, ∃ z : Fin (k + 2) → K,
        (vandermondeProd (fun i => (z i : ℂ))) ^ ((2 : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) =
          nthDiam K (k + 2) := fun k => exists_fekete_points hK hne (by omega)
    choose zF hzF using hfek
    let μs : ℕ → ProbabilityMeasure K := fun k => empiricalProb (by omega : 0 < k + 2) (zF k)
    obtain ⟨μ, -, hcl⟩ := (isCompact_univ (X := ProbabilityMeasure K)).exists_clusterPt
      (f := Filter.map μs atTop) (by simp)
    have htrunc_bound : ∀ L : ℕ,
        ∫ p : K × K, logKernelTrunc D (L : ℝ) p.1.1 p.2.1 ∂(μ.toMeasure.prod μ.toMeasure) ≤
          Real.log D - Real.log (compactTransfiniteDiam K) := by
      intro L
      let gL : C(K × K, ℝ) :=
        ⟨fun p => logKernelTrunc D (L : ℝ) p.1.1 p.2.1,
          (continuous_logKernelTrunc D L hD_pos).comp
            (continuous_subtype_val.prodMap continuous_subtype_val)⟩
      have hcont := continuous_integral_prod_of_continuous hK gL
      have hk_bound : ∀ k : ℕ,
          ∫ p : K × K, gL p ∂((μs k).toMeasure.prod (μs k).toMeasure) ≤
            (L : ℝ) / ((k + 2 : ℕ) : ℝ) +
              ((((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) *
                (Real.log D - Real.log (compactTransfiniteDiam K)) := by
        intro k
        set n := k + 2
        have hn_pos : 0 < n := by omega
        have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hd_ge : compactTransfiniteDiam K ≤ nthDiam K n :=
          compactTransfiniteDiam_le_nthDiam hne (by omega : 2 ≤ n)
        have hd_n_pos : 0 < nthDiam K n := lt_of_lt_of_le hd hd_ge
        have hint_emp : ∫ p : K × K, gL p ∂((μs k).toMeasure.prod (μs k).toMeasure) =
            ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
              ∑ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) := by
          have hint_g : Integrable gL ((μs k).toMeasure.prod (μs k).toMeasure) :=
            Integrable.of_bound gL.continuous.aestronglyMeasurable ‖gL‖
              (Filter.Eventually.of_forall fun p => gL.norm_coe_le_norm p)
          rw [integral_prod _ hint_g]
          have hinner : ∀ x : K, ∫ y : K, gL (x, y) ∂(μs k).toMeasure =
              (n : ℝ)⁻¹ * ∑ j : Fin n, gL (x, zF k j) := by
            intro x
            let fx : BoundedContinuousFunction K ℝ :=
              BoundedContinuousFunction.mkOfCompact ⟨fun y => gL (x, y),
                gL.continuous.comp (continuous_const.prodMk continuous_id)⟩
            exact integral_empiricalProb hn_pos (zF k) fx
          simp_rw [hinner]
          let fouter : BoundedContinuousFunction K ℝ :=
            BoundedContinuousFunction.mkOfCompact
              ⟨fun x => (n : ℝ)⁻¹ * ∑ j : Fin n, gL (x, zF k j),
                continuous_const.mul (continuous_finsetSum _ fun j _ =>
                  gL.continuous.comp (continuous_id.prodMk continuous_const))⟩
          have h2 := integral_empiricalProb hn_pos (zF k) fouter
          simpa [fouter, Finset.mul_sum, mul_assoc] using h2
        rw [hint_emp]
        have hvp_pos : 0 < vandermondeProd (fun i => (zF k i : ℂ)) := by
          by_contra hle
          push Not at hle
          have h0 : vandermondeProd (fun i => (zF k i : ℂ)) = 0 :=
            le_antisymm hle (vandermondeProd_nonneg _)
          have hexp_ne : (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
            exact (div_pos (by norm_num) hden).ne'
          have hz0 : nthDiam K n = 0 := by rw [← hzF k, h0, Real.zero_rpow hexp_ne]
          linarith
        have hdist : ∀ i j : Fin n, i ≠ j → (zF k i : ℂ) ≠ (zF k j : ℂ) := by
          intro i j hij hEq
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h0 : vandermondeProd (fun i => (zF k i : ℂ)) = 0 := by
              unfold vandermondeProd
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by simp [hEq])
            linarith
          · have h0 : vandermondeProd (fun i => (zF k i : ℂ)) = 0 := by
              unfold vandermondeProd
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (by simp [hEq])
            linarith
        have hsplit : ∑ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) =
            (n : ℝ) * (L : ℝ) +
              2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                gL (zF k i, zF k j) := by
          have hrow : ∀ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) =
              (L : ℝ) + (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), gL (zF k i, zF k j)) +
                (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), gL (zF k i, zF k j)) := by
            intro i
            have h1 : ∑ j : Fin n, gL (zF k i, zF k j) =
                gL (zF k i, zF k i) + ∑ j ∈ Finset.univ.erase i, gL (zF k i, zF k j) :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
            rw [h1]
            have hdiag : gL (zF k i, zF k i) = (L : ℝ) := by simp [gL, logKernelTrunc]
            rw [hdiag]
            have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
                (Finset.univ.filter (fun j : Fin n => j < i)) :=
              Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2
            have hunion : Finset.univ.filter (fun j : Fin n => i < j) ∪
                Finset.univ.filter (fun j : Fin n => j < i) = Finset.univ.erase i := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, and_true]
              constructor
              · rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
              · intro hne; rcases lt_or_gt_of_ne hne with h | h; right; exact h; left; exact h
            rw [← hunion, Finset.sum_union hdisj, add_assoc]
          simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hsymm : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), gL (zF k i, zF k j) =
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), gL (zF k i, zF k j) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i < j
            · simp only [h, ↓reduceIte]
              change logKernelTrunc D (L : ℝ) (zF k j : ℂ) (zF k i : ℂ) =
                logKernelTrunc D (L : ℝ) (zF k i : ℂ) (zF k j : ℂ)
              unfold logKernelTrunc
              by_cases hEq : (zF k i : ℂ) = (zF k j : ℂ)
              · simp [hEq]
              · simp [hEq, Ne.symm hEq, norm_sub_rev]
            · simp [h]
          rw [hsymm]; ring
        have hoff_le : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              gL (zF k i, zF k j) ≤
            ((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (nthDiam K n)) := by
          have hpt : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              gL (zF k i, zF k j) ≤ Real.log D - Real.log ‖(zF k i : ℂ) - (zF k j : ℂ)‖ := fun i j hj => by
            have hij : (zF k i : ℂ) ≠ (zF k j : ℂ) := hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)
            simp [gL, logKernelTrunc, hij]
          calc ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), gL (zF k i, zF k j)
              ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  (Real.log D - Real.log ‖(zF k i : ℂ) - (zF k j : ℂ)‖) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpt i j hj
            _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log D -
                  Real.log (vandermondeProd (fun i => (zF k i : ℂ))) := by
                have hlog_sum : Real.log (vandermondeProd (fun i => (zF k i : ℂ))) =
                    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                      Real.log ‖(zF k i : ℂ) - (zF k j : ℂ)‖ := by
                  unfold vandermondeProd
                  rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j hj =>
                    norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)))).ne')]
                  refine Finset.sum_congr rfl fun i _ => Real.log_prod fun j hj =>
                    (norm_pos_iff.mpr (sub_ne_zero.mpr (hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)))).ne'
                simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
                  card_lt_pairs n, hlog_sum]
            _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (nthDiam K n)) := by
                have hlog_n : Real.log (nthDiam K n) =
                    ((2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * Real.log (vandermondeProd (fun i => (zF k i : ℂ))) := by
                  rw [← hzF k, Real.log_rpow hvp_pos]
                have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
                  linarith
                rw [hlog_n]
                field_simp [hn_rpos.ne', hn1_ne]
        have hlog_mono : Real.log D - Real.log (nthDiam K n) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) :=
          sub_le_sub_left (Real.log_le_log hd hd_ge) _
        have hcomb : ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n, gL (zF k i, zF k j) ≤
            ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ((n : ℝ) * (L : ℝ) +
              2 * (((n : ℝ) * ((n : ℝ) - 1) / 2) * (Real.log D - Real.log (compactTransfiniteDiam K)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsplit]
          have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
            nlinarith
          have hstep := hoff_le.trans (mul_le_mul_of_nonneg_left hlog_mono hnn)
          linarith
        refine hcomb.trans_eq ?_
        field_simp [hn_rpos.ne']
      have hlim : Tendsto (fun k : ℕ =>
          (L : ℝ) / ((k + 2 : ℕ) : ℝ) +
            ((((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) *
              (Real.log D - Real.log (compactTransfiniteDiam K)))
          atTop (𝓝 (Real.log D - Real.log (compactTransfiniteDiam K))) := by
        have h1 : Tendsto (fun k : ℕ => (L : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        have h2 : Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
          have hrew : (fun k : ℕ => (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ)) =
              fun k : ℕ => 1 - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
            ext k
            have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk]
          rw [hrew]
          have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
          simpa using tendsto_const_nhds.sub hinv
        simpa using h1.add (h2.mul_const (Real.log D - Real.log (compactTransfiniteDiam K)))
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev_k : ∀ᶠ k in atTop,
          ∫ p : K × K, gL p ∂((μs k).toMeasure.prod (μs k).toMeasure) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) + ε := by
        filter_upwards [(tendsto_order.mp hlim).2 _ (lt_add_of_pos_right _ hε)] with k hk
        exact (hk_bound k).trans hk.le
      have hclosed : IsClosed {ν : ProbabilityMeasure K |
          ∫ p : K × K, gL p ∂(ν.toMeasure.prod ν.toMeasure) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) + ε} :=
        isClosed_le hcont continuous_const
      have hmem : μ ∈ closure {ν : ProbabilityMeasure K |
          ∫ p : K × K, gL p ∂(ν.toMeasure.prod ν.toMeasure) ≤
            Real.log D - Real.log (compactTransfiniteDiam K) + ε} := by
        rw [mem_closure_iff_clusterPt]
        exact hcl.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev_k))
      rwa [hclosed.closure_eq] at hmem
    have hK_le : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ)) ≤
        ENNReal.ofReal (Real.log D - Real.log (compactTransfiniteDiam K)) := by
      rw [lintegral_logKernelENN_eq_iSup_trunc hK hKR μ]
      exact iSup_le fun L => ENNReal.ofReal_le_ofReal (htrunc_bound L)
    have hsuppμ : toComplexMeasure μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hKR) (toComplexMeasure_compl_eq_zero hK.isClosed μ)
    have hK_nt : ∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hK_le ENNReal.ofReal_lt_top)
    have hE_le : logEnergy (toComplexMeasure μ) ≤ (-Real.log (compactTransfiniteDiam K) : EReal) := by
      rw [← mutualLogEnergy_self, mutualLogEnergy_eq_lintegral_logKernelENN _ _ hsuppμ hsuppμ,
        ereal_coe_ennreal_eq_toReal hK_nt, ← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      have h1 : (∫⁻ p : ℂ × ℂ, logKernelENN D p.1 p.2 ∂((toComplexMeasure μ).prod (toComplexMeasure μ))).toReal ≤
          (ENNReal.ofReal (Real.log D - Real.log (compactTransfiniteDiam K))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_le
      have hd_le_D : compactTransfiniteDiam K ≤ D := by
        refine (compactTransfiniteDiam_le_nthDiam hne le_rfl).trans ?_
        refine csSup_le ?_ ?_
        · rcases hne with ⟨x₀, hx₀⟩; exact ⟨_, fun _ => x₀, fun _ => hx₀, rfl⟩
        · rintro r ⟨w, hwK, rfl⟩
          have h01 : ‖w 0 - w 1‖ ≤ D := by
            have h1' : ‖w 0‖ ≤ R := by simpa using hKR (hwK 0)
            have h2' : ‖w 1‖ ≤ R := by simpa using hKR (hwK 1)
            calc ‖w 0 - w 1‖ ≤ ‖w 0‖ + ‖w 1‖ := norm_sub_le _ _
              _ ≤ R + R := add_le_add h1' h2'
              _ ≤ D := by dsimp [D]; linarith [le_max_left R (1 : ℝ)]
          have hvp2 : vandermondeProd w = ‖w 0 - w 1‖ := by
            unfold vandermondeProd
            rw [Fin.prod_univ_two]
            have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
            have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
            rw [hf0, hf1]; simp
          rw [hvp2, show (2 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 by norm_num, Real.rpow_one]
          exact h01
      have hdiff_nn : 0 ≤ Real.log D - Real.log (compactTransfiniteDiam K) :=
        sub_nonneg.mpr (Real.log_le_log hd hd_le_D)
      rw [ENNReal.toReal_ofReal hdiff_nn] at h1
      linarith
    have hV_le : robinConst K ≤ (-Real.log (compactTransfiniteDiam K) : EReal) :=
      (iInf_le _ μ).trans hE_le
    have hV_nt : robinConst K ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hV_le (EReal.coe_lt_top _))
    have hV_nb : robinConst K ≠ ⊥ := robinConst_ne_bot hK.isBounded hK.isClosed
    have hcap_pos : 0 < logCap K := (logCap_pos_iff hK).mpr ⟨hne, hV_nt⟩
    have hV_real : (robinConst K).toReal ≤ -Real.log (compactTransfiniteDiam K) := by
      simpa using EReal.toReal_le_toReal hV_le hV_nb (EReal.coe_ne_top _)
    have hlog_le : Real.log (compactTransfiniteDiam K) ≤ Real.log (logCap K) := by
      rw [log_logCap hK hcap_pos]; linarith
    exact (Real.log_le_log_iff hd hcap_pos).mp hlog_le
  · push Not at hd
    exact le_trans hd (logCap_nonneg K)

/-- **Fekete–Szegő Theorem**: For every nonempty compact set `K ⊂ ℂ`,
its transfinite diameter equals its logarithmic capacity. -/
theorem compactTransfiniteDiam_eq_logCap {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    compactTransfiniteDiam K = logCap K :=
  le_antisymm (compactTransfiniteDiam_le_logCap hK hne) (logCap_le_compactTransfiniteDiam hK hne)

theorem transfiniteDiam_eq_logCap {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    transfiniteDiam K = logCap K := by
  rw [transfiniteDiam_eq_compactTransfiniteDiam hK hne, compactTransfiniteDiam_eq_logCap hK hne]

end Jsp0863
