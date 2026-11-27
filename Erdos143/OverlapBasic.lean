import Erdos143.Basic
import Erdos143.AnalyticNT
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Measure-Theoretic Setup, Paley–Zygmund, Disjointness & Haight's Lemma (Sections 2.1–2.3 of KLL25)

Implements:
- `MSet`, `IsRough`, `NSet`, `PT`, `kappa`
- Disjointness & density deduction (`Eq:IntersectionNeighborhood1`, `Eq:IntersectionNeighborhood2`)
- `paley_zygmund` (Lemma 2.1 / `Lem:SecondMomentMethod`)
- Exact periodicity asymptotics for `PT T (MSet α)` and `PT T (NSet α)`
- `no_diagonal_rough` (Lemma 2.7 / `lem:erdos for rationals`)
- `NSet_disjoint_of_bracket_le_one` (Lemma 2.6 / `lem:R<1`)
- Weyl equidistribution on `AddCircle 1` (`span_fourier_closure_eq_top`)
- `PT_MSet_inter_tendsto_irrational` (Haight's Lemma, `Eq:HaightIntersection`)
- `PT_NSet_inter_tendsto_irrational` (Lemma 2.8 / `lem:overlap estimate for irrational ratios`)
-/

namespace Erdos143

open Finset Nat Real MeasureTheory Filter Topology
open scoped Classical

/-! ### Part 1: Basic Definitions (`MSet`, `IsRough`, `NSet`, `PT`, `kappa`) -/

/-- `M_α = ⋃_{n ≥ 1} (nα - 1/2, nα + 1/2)`. -/
def MSet (α : ℝ) : Set ℝ :=
  ⋃ n ∈ {n : ℕ | 1 ≤ n}, Set.Ioo ((n : ℝ) * α - 1 / 2) ((n : ℝ) * α + 1 / 2)

/-- `IsRough α n` means `n ≥ 1` and every prime factor of `n` is strictly greater than `α`
(`P⁻(n) > α`). -/
def IsRough (α : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → α < (p : ℝ)

/-- `N_α = ⋃_{n ≥ 1, P⁻(n) > α} (nα - 1/2, nα + 1/2)`. -/
def NSet (α : ℝ) : Set ℝ :=
  ⋃ n ∈ {n : ℕ | IsRough α n}, Set.Ioo ((n : ℝ) * α - 1 / 2) ((n : ℝ) * α + 1 / 2)

/-- Normalized Lebesgue measure on `[0, T]`: `P_T(S) = meas(S ∩ [0, T]) / T`. -/
noncomputable def PT (T : ℝ) (S : Set ℝ) : ℝ :=
  (volume (S ∩ Set.Icc (0 : ℝ) T)).toReal / T

/-- Asymptotic density `κ(α) = (1 / α) * ∏_{p ≤ α} (1 - 1/p)`. -/
noncomputable def kappa (α : ℝ) : ℝ :=
  (1 / α) * ∏ p ∈ primesLE ⌊α⌋₊, (1 - (1 : ℝ) / p)

lemma NSet_subset_MSet (α : ℝ) : NSet α ⊆ MSet α := by
  intro t ht
  simp only [NSet, MSet, Set.mem_iUnion, Set.mem_ofPred_eq] at ht ⊢
  obtain ⟨n, hn, hmem⟩ := ht
  exact ⟨n, hn.1, hmem⟩

lemma MSet_measurableSet (α : ℝ) : MeasurableSet (MSet α) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma NSet_measurableSet (α : ℝ) : MeasurableSet (NSet α) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma kappa_pos {α : ℝ} (hα : 1 ≤ α) : 0 < kappa α := by
  refine mul_pos (by positivity) (prod_pos fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
  have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

lemma PT_nonneg {T : ℝ} (hT : 0 ≤ T) (S : Set ℝ) : 0 ≤ PT T S :=
  div_nonneg ENNReal.toReal_nonneg hT

lemma PT_mono {T : ℝ} (hT : 0 < T) {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂) : PT T S₁ ≤ PT T S₂ := by
  refine div_le_div_of_nonneg_right ?_ hT.le
  refine ENNReal.toReal_mono (measure_ne_top_of_subset Set.inter_subset_right (by simp)) ?_
  exact measure_mono (Set.inter_subset_inter_left _ h)

lemma PT_le_one {T : ℝ} (hT : 0 < T) (S : Set ℝ) : PT T S ≤ 1 := by
  rw [PT, div_le_one hT]
  have hle : volume (S ∩ Set.Icc (0 : ℝ) T) ≤ volume (Set.Icc (0 : ℝ) T) :=
    measure_mono Set.inter_subset_right
  have h1 := ENNReal.toReal_mono (by simp : volume (Set.Icc (0 : ℝ) T) ≠ ⊤) hle
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
  linarith

lemma isRough_iff_coprime_primorial {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    IsRough α n ↔ n.Coprime (∏ p ∈ primesLE ⌊α⌋₊, p) := by
  constructor
  · intro h
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpp := (mem_primesLE.mp hp).2
    refine (hpp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hgt := h.2 p hpp hdvd
    have hle : (p : ℝ) ≤ α := (Nat.cast_le.mpr (mem_primesLE.mp hp).1).trans (Nat.floor_le hα)
    linarith
  · intro hcop
    refine ⟨hn, fun p hpp hdvd => ?_⟩
    by_contra hle; push Not at hle
    have hp_mem : p ∈ primesLE ⌊α⌋₊ := mem_primesLE.mpr ⟨Nat.le_floor hle, hpp⟩
    have hp_dvd_prod : p ∣ ∏ q ∈ primesLE ⌊α⌋₊, q := dvd_prod_of_mem _ hp_mem
    exact hpp.not_dvd_one (Nat.dvd_gcd hdvd hp_dvd_prod |>.trans (by rw [hcop.gcd_eq_one]))

/-- Squarefree inclusion-exclusion over a finite set of primes:
`∑_{D ⊆ S, (∏_{p ∈ D} p) ∣ n} (-1)^|D| = 1_{∀ p ∈ S, ¬ p ∣ n}`. -/
lemma sum_powerset_neg_one_pow_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ∑ D ∈ S.powerset.filter (fun D => (∏ p ∈ D, p) ∣ n), (-1 : ℝ) ^ D.card =
      if ∀ p ∈ S, ¬ p ∣ n then 1 else 0 := by
  set F := S.filter (fun p => p ∣ n)
  have hfilt : S.powerset.filter (fun D => (∏ p ∈ D, p) ∣ n) = F.powerset := by
    ext D
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hDS, hdvd⟩ p hpD
      exact mem_filter.mpr ⟨hDS hpD, (dvd_prod_of_mem _ hpD).trans hdvd⟩
    · intro hDF
      have hDS : D ⊆ S := fun p hp => (mem_filter.mp (hDF hp)).1
      refine ⟨hDS, ?_⟩
      induction D using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha]
        have haF := hDF (mem_insert_self a s)
        have ha_pr := hS a (mem_filter.mp haF).1
        have ha_dvd := (mem_filter.mp haF).2
        have hs_dvd := ih (fun p hp => hDF (mem_insert_of_mem hp)) (fun p hp => hDS (mem_insert_of_mem hp))
        have hcop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_pr (hS p (hDS (mem_insert_of_mem hp)))).mpr fun heq => ha (heq ▸ hp)
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  rw [hfilt]
  have hsum : ∑ D ∈ F.powerset, (-1 : ℝ) ^ D.card = (1 + (-1 : ℝ)) ^ F.card := by
    have h1 := Finset.prod_one_add (s := F) (f := fun _ : ℕ => (-1 : ℝ))
    simp only [prod_const] at h1
    exact h1.symm
  rw [hsum, add_neg_cancel]
  by_cases hF : F = ∅
  · rw [hF, card_empty, pow_zero, if_pos]
    intro p hp hdvd
    have : p ∈ F := mem_filter.mpr ⟨hp, hdvd⟩
    rw [hF] at this; exact notMem_empty _ this
  · have hpos : F.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hF)
    rw [zero_pow hpos, if_neg]
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    rw [mem_filter] at hp
    push Not; exact ⟨p, hp.1, hp.2⟩

/-- Product identity: `∑_{D ⊆ S} (-1)^|D| / (∏_{p ∈ D} p) = ∏_{p ∈ S} (1 - 1/p)`. -/
lemma sum_powerset_neg_one_div_prod (S : Finset ℕ) :
    ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card / ((∏ p ∈ D, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
  have h1 := Finset.prod_one_add (s := S) (f := fun p : ℕ => -((1 : ℝ) / p))
  have h2 : ∏ p ∈ S, (1 + -((1 : ℝ) / p)) = ∏ p ∈ S, (1 - (1 : ℝ) / p) :=
    prod_congr rfl fun _ _ => by ring
  rw [← h2, h1]
  refine sum_congr rfl fun D _ => ?_
  rw [Nat.cast_prod, prod_neg, prod_div_distrib, prod_const_one, ← mul_div_assoc, mul_one]

/-! ### Part 2: Disjointness & Density Deduction (`Eq:IntersectionNeighborhood1`, `2`) -/

/-- `Eq:IntersectionNeighborhood1`: If `A` is well-separated (`|k x - y| ≥ 1` for `x ≠ y, k ≥ 1`)
and `A' ⊆ A`, then `⋃_{α ∈ A \ A'} (α - 1/2, α + 1/2)` is disjoint from `⋃_{α ∈ A'} M_α`. -/
lemma disjoint_Ioo_of_wellSeparated {A : Set ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y|)
    {A' : Set ℝ} (hA' : A' ⊆ A) :
    Disjoint (⋃ α ∈ A \ A', Set.Ioo (α - 1 / 2) (α + 1 / 2)) (⋃ β ∈ A', MSet β) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_Ioo] at ht1
  simp only [MSet, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Ioo] at ht2
  obtain ⟨α, ⟨hαA, hαnot⟩, hα1, hα2⟩ := ht1
  obtain ⟨β, hβA', k, hk1, hk1', hk2'⟩ := ht2
  have hne : β ≠ α := fun h => hαnot (h ▸ hβA')
  have h1 := hsep β (hA' hβA') α hαA hne k hk1
  have hlt : |(k : ℝ) * β - α| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- `Eq:IntersectionNeighborhood2`: Deduces upper bound on `#(A ∩ [1, T])` from large measure
of `⋃_{α ∈ A'} M_α`. -/
lemma card_le_of_PT_union_MSet {A : Set ℝ}
    (hA2 : ∀ x ∈ A, 2 ≤ x)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y|)
    {A' : Finset ℝ} (hA' : (A' : Set ℝ) ⊆ A) {T ε : ℝ} (hT : 2 ≤ T)
    (hPT : 1 - ε ≤ PT T (⋃ α ∈ (A' : Set ℝ), MSet α)) :
    ((A ∩ Set.Icc 1 T).ncard : ℝ) ≤ ε * T + (A'.card : ℝ) + 2 := by
  -- First show `A ∩ [1, T]` is finite since it is 1-spaced inside `[1, T]`
  have h1spaced : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ |x - y| := fun x hx y hy hne => by
    simpa using hsep x hx y hy hne 1 le_rfl
  have hfin : (A ∩ Set.Icc (1 : ℝ) T).Finite := by
    have hinj : Set.InjOn (fun x : ℝ => ⌊x⌋₊) (A ∩ Set.Icc 1 T) := by
      intro x hx y hy hfl
      dsimp at hfl
      by_contra hne
      have h1 := h1spaced x hx.1 y hy.1 hne
      have hx1 : (⌊x⌋₊ : ℝ) ≤ x ∧ x < (⌊x⌋₊ : ℝ) + 1 :=
        ⟨Nat.floor_le (by linarith [hx.2.1]), Nat.lt_floor_add_one x⟩
      have hy1 : (⌊y⌋₊ : ℝ) ≤ y ∧ y < (⌊y⌋₊ : ℝ) + 1 :=
        ⟨Nat.floor_le (by linarith [hy.2.1]), Nat.lt_floor_add_one y⟩
      rw [hfl] at hx1
      have hlt : |x - y| < 1 := by rw [abs_lt]; constructor <;> linarith
      linarith
    have hmaps : Set.MapsTo (fun x : ℝ => ⌊x⌋₊) (A ∩ Set.Icc 1 T) (Icc 0 ⌊T⌋₊ : Set ℕ) := fun x hx => by
      simp only [mem_coe, mem_Icc]
      exact ⟨Nat.zero_le _, Nat.floor_mono hx.2.2⟩
    exact Set.Finite.of_finite_image ((Finset.finite_toSet (Icc 0 ⌊T⌋₊)).subset hmaps.image_subset) hinj
  set S : Finset ℝ := hfin.toFinset
  have hS_card : (A ∩ Set.Icc (1 : ℝ) T).ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hS_card]
  -- Consider `S_in = (S \ A').filter (fun α => α ≤ T - 1)`, whose 1/2-neighborhoods lie inside `[0, T]`
  -- and are pairwise disjoint and disjoint from `U = ⋃_{α ∈ A'} MSet α`
  set S_in : Finset ℝ := (S \ A').filter (fun α => α ≤ T - 1)
  have hS_sub : S.card ≤ S_in.card + A'.card + 2 := by
    have h1 : S.card ≤ (S \ A').card + A'.card := by
      have : S ⊆ (S \ A') ∪ A' := fun x hx => by
        by_cases h : x ∈ A'
        · exact mem_union_right _ h
        · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (card_le_card this).trans (card_union_le _ _)
    have htail : ((S \ A').filter (fun α => ¬ α ≤ T - 1)).card ≤ 2 := by
      set R := (S \ A').filter (fun α => ¬ α ≤ T - 1)
      have hR_sub : ∀ α ∈ R, T - 1 < α ∧ α ≤ T := fun α hα => by
        rw [mem_filter, Finset.mem_sdiff] at hα
        have hmem := hfin.mem_toFinset.mp hα.1.1
        exact ⟨lt_of_not_ge hα.2, hmem.2.2⟩
      by_contra hgt; push Not at hgt
      -- If `R.card ≥ 3`, take min, max, and a middle element: span ≥ 2 > 1
      have hne : R.Nonempty := Finset.card_pos.mp (by omega)
      set m := R.min' hne
      set M := R.max' hne
      have hmR : m ∈ R := min'_mem R hne
      have hMR : M ∈ R := max'_mem R hne
      have hRmM : (R.erase m |>.erase M).Nonempty := by
        rw [← Finset.card_pos]
        have h1' : (R.erase m).card = R.card - 1 := card_erase_of_mem hmR
        have h2' : ((R.erase m).erase M).card ≥ (R.erase m).card - 1 := pred_card_le_card_erase
        omega
      obtain ⟨mid, hmid⟩ := hRmM
      have hmid_ne_M : mid ≠ M := (mem_erase.mp hmid).1
      have hmid_ne_m : mid ≠ m := (mem_erase.mp (mem_erase.mp hmid).2).1
      have hmidR : mid ∈ R := (mem_erase.mp (mem_erase.mp hmid).2).2
      have hm_le : m ≤ mid := min'_le R mid hmidR
      have hmid_le : mid ≤ M := le_max' R mid hmidR
      have hA_of : ∀ α ∈ R, α ∈ A := fun α hα => (hfin.mem_toFinset.mp (Finset.mem_sdiff.mp (mem_filter.mp hα).1).1).1
      have h1_m := h1spaced mid (hA_of mid hmidR) m (hA_of m hmR) hmid_ne_m
      have h1_M := h1spaced M (hA_of M hMR) mid (hA_of mid hmidR) hmid_ne_M.symm
      rw [abs_of_nonneg (by linarith)] at h1_m h1_M
      have hm_gt := (hR_sub m hmR).1
      have hM_le := (hR_sub M hMR).2
      linarith
    have hsplit : (S \ A').card = S_in.card + ((S \ A').filter (fun α => ¬ α ≤ T - 1)).card :=
      (card_filter_add_card_filter_not _).symm
    omega
  -- Now bound `S_in.card ≤ ε * T` via Lebesgue measure inside `[0, T]`
  set U : Set ℝ := ⋃ α ∈ (A' : Set ℝ), MSet α
  set V : Set ℝ := ⋃ α ∈ S_in, Set.Ioo (α - 1 / 2) (α + 1 / 2)
  have hV_sub_Icc : V ⊆ Set.Icc (0 : ℝ) T := by
    intro t ht
    simp only [V, Set.mem_iUnion, Set.mem_Ioo] at ht
    obtain ⟨α, hα, h1, h2⟩ := ht
    rw [mem_filter, Finset.mem_sdiff] at hα
    have hαA := (hfin.mem_toFinset.mp hα.1.1).1
    have hα2 := hA2 α hαA
    exact ⟨by linarith, by linarith⟩
  have hdisj_UV : Disjoint V U := by
    refine Disjoint.mono_left ?_ (disjoint_Ioo_of_wellSeparated hsep hA')
    intro t ht
    simp only [V, Set.mem_iUnion] at ht
    obtain ⟨α, hα, htα⟩ := ht
    rw [mem_filter, Finset.mem_sdiff] at hα
    exact Set.mem_iUnion₂.mpr ⟨α, ⟨(hfin.mem_toFinset.mp hα.1.1).1, hα.1.2⟩, htα⟩
  have hV_meas : MeasurableSet V :=
    MeasurableSet.biUnion S_in.countable_toSet fun _ _ => measurableSet_Ioo
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion A'.countable_toSet fun _ _ => MSet_measurableSet _
  have hvol_V : volume V = (S_in.card : ENNReal) := by
    have hpw : (S_in : Set ℝ).PairwiseDisjoint (fun α => Set.Ioo (α - 1 / 2) (α + 1 / 2)) := by
      intro α hα β hβ hne
      show Disjoint _ _
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_Ioo] at ht1 ht2
      have hαA := (hfin.mem_toFinset.mp (Finset.mem_sdiff.mp (mem_filter.mp hα).1).1).1
      have hβA := (hfin.mem_toFinset.mp (Finset.mem_sdiff.mp (mem_filter.mp hβ).1).1).1
      have h1 := h1spaced α hαA β hβA hne
      have hlt : |α - β| < 1 := by rw [abs_lt]; constructor <;> linarith
      linarith
    simp only [V]
    rw [measure_biUnion_finset hpw fun _ _ => measurableSet_Ioo]
    have hterm : ∀ α ∈ S_in, volume (Set.Ioo (α - 1 / 2) (α + 1 / 2)) = 1 := fun α _ => by
      rw [Real.volume_Ioo]; norm_num
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
  have hsum_vol : volume V + volume (U ∩ Set.Icc (0 : ℝ) T) ≤ ENNReal.ofReal T := by
    have hdisj' : Disjoint V (U ∩ Set.Icc (0 : ℝ) T) := hdisj_UV.mono_right Set.inter_subset_left
    have hunion_sub : V ∪ (U ∩ Set.Icc (0 : ℝ) T) ⊆ Set.Icc (0 : ℝ) T :=
      Set.union_subset hV_sub_Icc Set.inter_subset_right
    calc volume V + volume (U ∩ Set.Icc (0 : ℝ) T)
        = volume (V ∪ (U ∩ Set.Icc (0 : ℝ) T)) := (measure_union hdisj' (hU_meas.inter measurableSet_Icc)).symm
      _ ≤ volume (Set.Icc (0 : ℝ) T) := measure_mono hunion_sub
      _ = ENNReal.ofReal T := by rw [Real.volume_Icc, sub_zero]
  have hSin_le : (S_in.card : ℝ) ≤ ε * T := by
    have htoReal := ENNReal.toReal_mono (by simp : ENNReal.ofReal T ≠ ⊤) hsum_vol
    rw [ENNReal.toReal_add (by rw [hvol_V]; exact ENNReal.natCast_ne_top _)
        (measure_ne_top_of_subset Set.inter_subset_right (by simp)),
        hvol_V, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at htoReal
    have hU_ge : (1 - ε) * T ≤ (volume (U ∩ Set.Icc (0 : ℝ) T)).toReal := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < T)).mp hPT
      exact this
    linarith
  have hcast : (S.card : ℝ) ≤ (S_in.card : ℝ) + (A'.card : ℝ) + 2 := by exact_mod_cast hS_sub
  linarith

/-! ### Part 3: Paley–Zygmund / Second Moment Method (`Lem:SecondMomentMethod`) -/

/-- **Lemma 2.1 (`Lem:SecondMomentMethod`)**: For measurable sets `E_i` (`i ∈ I`) and `T > 0`,
`(∑_{i ∈ I} P_T(E_i))^2 / (∑_{i,j ∈ I} P_T(E_i ∩ E_j)) ≤ P_T(⋃_{i ∈ I} E_i)`. -/
theorem paley_zygmund {ι : Type*} (I : Finset ι) (E : ι → Set ℝ)
    (hE : ∀ i ∈ I, MeasurableSet (E i)) {T : ℝ} (hT : 0 < T)
    (hden : 0 < ∑ i ∈ I, ∑ j ∈ I, PT T (E i ∩ E j)) :
    (∑ i ∈ I, PT T (E i)) ^ 2 / (∑ i ∈ I, ∑ j ∈ I, PT T (E i ∩ E j)) ≤
      PT T (⋃ i ∈ I, E i) := by
  set U : Set ℝ := ⋃ i ∈ I, E i
  set K : Set ℝ := Set.Icc (0 : ℝ) T
  set μ : Measure ℝ := volume.restrict K
  have : IsFiniteMeasure μ := ⟨by simp [μ, K]⟩
  have hU_meas : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet hE
  -- Express `PT T S = (∫ t, S.indicator 1 t ∂μ) / T`
  have hPT_int : ∀ S : Set ℝ, MeasurableSet S →
      PT T S = (∫ t, S.indicator (1 : ℝ → ℝ) t ∂μ) / T := fun S hS => by
    rw [integral_indicator_one hS]
    simp only [PT, μ, Measure.restrict_apply hS, K, Measure.real]
  -- Define `X(t) = ∑_{i ∈ I} 1_{E i}(t)` and `Y(t) = 1_U(t)`
  let X : ℝ → ℝ := fun t => ∑ i ∈ I, (E i).indicator (1 : ℝ → ℝ) t
  let Y : ℝ → ℝ := U.indicator (1 : ℝ → ℝ)
  have hXi_int : ∀ i ∈ I, Integrable (fun t => (E i).indicator (1 : ℝ → ℝ) t) μ :=
    fun i hi => (integrable_const (1 : ℝ)).indicator (hE i hi)
  have hX_int : Integrable X μ := integrable_finsetSum I hXi_int
  have hY_int : Integrable Y μ := (integrable_const (1 : ℝ)).indicator hU_meas
  have hXsq_int : Integrable (fun t => X t ^ 2) μ := by
    have hX_eq : (fun t => X t ^ 2) =
        fun t => ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator (1 : ℝ → ℝ) t := by
      ext t
      simp only [X, sq, sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : t ∈ E i <;> by_cases hj : t ∈ E j <;> simp [hi, hj]
    rw [hX_eq]
    exact integrable_finsetSum I fun i hi => integrable_finsetSum I fun j hj =>
      (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj))
  have hXY_eq : ∀ t, X t * Y t = X t := fun t => by
    by_cases hU : t ∈ U
    · simp [Y, hU]
    · simp only [Y, Set.indicator_of_notMem hU, mul_zero, X]
      symm
      refine sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h => hU (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)) _
  have hYsq_eq : ∀ t, Y t ^ 2 = Y t := fun t => by
    by_cases hU : t ∈ U <;> simp [Y, hU]
  have hInt_X : ∫ t, X t ∂μ = T * ∑ i ∈ I, PT T (E i) := by
    rw [integral_finsetSum I hXi_int, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hPT_int (E i) (hE i hi), mul_div_cancel₀ _ hT.ne']
  have hInt_Y : ∫ t, Y t ∂μ = T * PT T U := by
    rw [hPT_int U hU_meas, mul_div_cancel₀ _ hT.ne']
  have hInt_Xsq : ∫ t, X t ^ 2 ∂μ = T * ∑ i ∈ I, ∑ j ∈ I, PT T (E i ∩ E j) := by
    have hInt_ij : ∀ i ∈ I, ∀ j ∈ I, Integrable (fun t => (E i ∩ E j).indicator (1 : ℝ → ℝ) t) μ :=
      fun i hi j hj => (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj))
    have hX_eq : (fun t => X t ^ 2) =
        fun t => ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator (1 : ℝ → ℝ) t := by
      ext t
      simp only [X, sq, sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : t ∈ E i <;> by_cases hj : t ∈ E j <;> simp [hi, hj]
    rw [hX_eq, integral_finsetSum I (fun i hi => integrable_finsetSum I (hInt_ij i hi)), mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum I (hInt_ij i hi), mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hPT_int (E i ∩ E j) ((hE i hi).inter (hE j hj)), mul_div_cancel₀ _ hT.ne']
  -- Cauchy-Schwarz via `0 ≤ ∫ (X - c * Y)^2 ∂μ` for all `c : ℝ`:
  have hquad : ∀ c : ℝ, 0 ≤ ∫ t, X t ^ 2 ∂μ - 2 * c * ∫ t, X t ∂μ + c ^ 2 * ∫ t, Y t ∂μ := by
    intro c
    have hexp : ∀ t, (X t - c * Y t) ^ 2 = X t ^ 2 - 2 * c * X t + c ^ 2 * Y t := fun t => by
      have h1 := hXY_eq t; have h2 := hYsq_eq t
      calc (X t - c * Y t) ^ 2 = X t ^ 2 - 2 * c * (X t * Y t) + c ^ 2 * Y t ^ 2 := by ring
        _ = X t ^ 2 - 2 * c * X t + c ^ 2 * Y t := by rw [h1, h2]
    have hnn : 0 ≤ ∫ t, (X t - c * Y t) ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg _
    have hint1 : Integrable (fun t => X t ^ 2 - 2 * c * X t) μ := hXsq_int.sub (hX_int.const_mul (2 * c))
    have hint2 : Integrable (fun t => c ^ 2 * Y t) μ := hY_int.const_mul (c ^ 2)
    have hsplit : ∫ t, (X t - c * Y t) ^ 2 ∂μ =
        ∫ t, X t ^ 2 ∂μ - 2 * c * ∫ t, X t ∂μ + c ^ 2 * ∫ t, Y t ∂μ := by
      simp_rw [hexp]
      rw [integral_add hint1 hint2, integral_sub hXsq_int (hX_int.const_mul (2 * c)),
          integral_const_mul, integral_const_mul]
    linarith
  -- Plug in `c = (∑ PT(E_i)) / PT(U)` if `PT(U) > 0`; if `PT(U) = 0`, then `∑ PT(E_i) = 0`.
  rcases eq_or_lt_of_le (PT_nonneg hT.le U) with hU0 | hUpos
  · have hsum0 : ∑ i ∈ I, PT T (E i) = 0 := by
      refine sum_eq_zero fun i hi => le_antisymm ?_ (PT_nonneg hT.le _)
      calc PT T (E i) ≤ PT T U := PT_mono hT (Set.subset_biUnion_of_mem hi)
        _ = 0 := hU0.symm
    rw [hsum0, sq, zero_mul, zero_div, ← hU0]
  · set c : ℝ := (∑ i ∈ I, PT T (E i)) / PT T U
    have hq := hquad c
    rw [hInt_Xsq, hInt_X, hInt_Y] at hq
    have hcancel : c * (T * PT T U) = T * ∑ i ∈ I, PT T (E i) := by
      simp only [c]; field_simp [hUpos.ne']
    have hq2 : 0 ≤ T * (∑ i ∈ I, ∑ j ∈ I, PT T (E i ∩ E j)) -
        T * ((∑ i ∈ I, PT T (E i)) ^ 2 / PT T U) := by
      have : c ^ 2 * (T * PT T U) = T * ((∑ i ∈ I, PT T (E i)) ^ 2 / PT T U) := by
        simp only [c]; field_simp [hUpos.ne']
      have : 2 * c * (T * ∑ i ∈ I, PT T (E i)) = 2 * (T * ((∑ i ∈ I, PT T (E i)) ^ 2 / PT T U)) := by
        simp only [c]; field_simp [hUpos.ne']
      linarith
    have hq3 : (∑ i ∈ I, PT T (E i)) ^ 2 / PT T U ≤ ∑ i ∈ I, ∑ j ∈ I, PT T (E i ∩ E j) := by
      nlinarith
    rw [div_le_iff₀ hden]
    rw [div_le_iff₀ hUpos] at hq3
    linarith

/-! ### Part 4: Overlap Integral Formula & Exact Periodicity for `PT T (NSet α)` -/

/-- Exact measure of the intersection of two unit-length open intervals:
`meas((a - 1/2, a + 1/2) ∩ (b - 1/2, b + 1/2)) = max 0 (1 - |a - b|)`. -/
lemma volume_Ioo_inter_Ioo (a b : ℝ) :
    (volume (Set.Ioo (a - 1 / 2) (a + 1 / 2) ∩ Set.Ioo (b - 1 / 2) (b + 1 / 2))).toReal =
      max 0 (1 - |a - b|) := by
  rw [Set.Ioo_inter_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm]
  congr 1
  rcases le_or_gt a b with hab | hab
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_pos (by linarith)]; ring

/-- Pairwise disjointness of intervals `(nα - 1/2, nα + 1/2)` for `α ≥ 1` and distinct `n : ℕ`. -/
lemma pairwiseDisjoint_Ioo_mul {α : ℝ} (hα : 1 ≤ α) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) fun n => Set.Ioo ((n : ℝ) * α - 1 / 2) ((n : ℝ) * α + 1 / 2) := by
  intro m _ n _ hne
  show Disjoint _ _
  rw [Set.disjoint_left]
  intro t hm hn
  simp only [Set.mem_Ioo] at hm hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    nlinarith
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    nlinarith

/-- General overlap identity for two subsets `L₁, L₂ ⊆ {n ≥ 1}` with spacings `α, β ≥ 1`:
`P_T(⋃_{m ∈ L₁} I_m(α) ∩ ⋃_{n ∈ L₂} I_n(β))` equals
`(1/T) ∑_{n ∈ L₂, n ≤ T/β} ∑_{m ∈ L₁, m ≤ (T+1)/α} max 0 (1 - |mα - nβ|) + O(1/T)`. -/
lemma PT_union_inter_eq_sum {α β T : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hT : 1 ≤ T)
    (L₁ L₂ : ℕ → Prop) (hL₁ : ∀ m, L₁ m → 1 ≤ m) (hL₂ : ∀ n, L₂ n → 1 ≤ n) :
    let U₁ := ⋃ m ∈ {m : ℕ | L₁ m}, Set.Ioo ((m : ℝ) * α - 1 / 2) ((m : ℝ) * α + 1 / 2)
    let U₂ := ⋃ n ∈ {n : ℕ | L₂ n}, Set.Ioo ((n : ℝ) * β - 1 / 2) ((n : ℝ) * β + 1 / 2)
    |PT T (U₁ ∩ U₂) - (1 / T) *
      ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter L₂, ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter L₁,
        max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|)| ≤ 4 / T := by
  intro U₁ U₂
  set I_m : ℕ → Set ℝ := fun m => Set.Ioo ((m : ℝ) * α - 1 / 2) ((m : ℝ) * α + 1 / 2)
  set J_n : ℕ → Set ℝ := fun n => Set.Ioo ((n : ℝ) * β - 1 / 2) ((n : ℝ) * β + 1 / 2)
  set N₂ := ⌊T / β⌋₊
  set N₁ := ⌊(T + 1) / α⌋₊
  set S₂ := (Icc 1 N₂).filter L₂
  set S₁ := (Icc 1 N₁).filter L₁
  set K := Set.Icc (0 : ℝ) T
  -- Show `(U₁ ∩ U₂) ∩ K` differs from `⋃_{n ∈ S₂} ⋃_{m ∈ S₁} (I_m ∩ J_n)` by a set of measure `≤ 4`!
  -- Specifically: every `t ∈ [0, T]` with `t ∈ J_n` has `nβ - 1/2 < T`, so `n ≤ ⌊(T + 1/2)/β⌋₊ ≤ N₂ + 1`;
  -- and every `t ∈ J_n` (`n ≤ N₂`) has `t < T + 1/2`, so `t ∈ I_m` forces `mα < T + 1`, so `m ≤ N₁`.
  -- Moreover, for `1 ≤ n ≤ N₂ - 1`, `J_n ⊆ [0, T]` (since `nβ ≥ 1 > 1/2` and `nβ + 1/2 ≤ T - β + 1/2 ≤ T`).
  -- And for `n = N₂`, `J_{N₂}` has measure 1; for `n = N₂ + 1`, `J_{N₂ + 1}` has measure 1.
  -- Thus the symmetric difference lies inside `J_{N₂} ∪ J_{N₂ + 1}` (plus `I_m ∩ J_n` for `n = N₂`), total measure `≤ 2`!
  set A_fin : Set ℝ := ⋃ n ∈ S₂, ⋃ m ∈ S₁, (I_m m ∩ J_n n)
  have hA_vol : (volume A_fin).toReal =
      ∑ n ∈ S₂, ∑ m ∈ S₁, max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) := by
    have hpw_n : (S₂ : Set ℕ).PairwiseDisjoint (fun n => ⋃ m ∈ S₁, (I_m m ∩ J_n n)) := by
      intro n₁ _ n₂ _ hne
      refine Disjoint.mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
        (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
        (pairwiseDisjoint_Ioo_mul hβ trivial trivial hne)
    have hmeas_n : ∀ n ∈ S₂, MeasurableSet (⋃ m ∈ S₁, (I_m m ∩ J_n n)) := fun n _ =>
      MeasurableSet.biUnion S₁.countable_toSet fun _ _ => measurableSet_Ioo.inter measurableSet_Ioo
    simp only [A_fin]
    rw [measure_biUnion_finset hpw_n hmeas_n]
    have hfin_n : ∀ n ∈ S₂, volume (⋃ m ∈ S₁, (I_m m ∩ J_n n)) ≠ ⊤ := fun n _ => by
      refine measure_ne_top_of_subset (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) ?_
      simp [J_n]
    rw [ENNReal.toReal_sum hfin_n]
    refine sum_congr rfl fun n _ => ?_
    have hpw_m : (S₁ : Set ℕ).PairwiseDisjoint (fun m => I_m m ∩ J_n n) := fun m₁ _ m₂ _ hne =>
      (pairwiseDisjoint_Ioo_mul hα trivial trivial hne).mono Set.inter_subset_left Set.inter_subset_left
    rw [measure_biUnion_finset hpw_m (fun _ _ => measurableSet_Ioo.inter measurableSet_Ioo)]
    rw [ENNReal.toReal_sum (fun m _ => measure_ne_top_of_subset Set.inter_subset_left (by simp [I_m]))]
    exact sum_congr rfl fun m _ => volume_Ioo_inter_Ioo _ _
  -- Show: `(U₁ ∩ U₂) ∩ K ⊆ A_fin ∪ J_n (N₂ + 1)` and `A_fin ⊆ ((U₁ ∩ U₂) ∩ K) ∪ J_n N₂`!
  have hsub1 : (U₁ ∩ U₂) ∩ K ⊆ A_fin ∪ J_n (N₂ + 1) := by
    intro t ⟨⟨ht1, ht2⟩, htK⟩
    simp only [U₁, U₂, Set.mem_iUnion, Set.mem_ofPred_eq] at ht1 ht2
    obtain ⟨m, hmL, htm⟩ := ht1
    obtain ⟨n, hnL, htn⟩ := ht2
    have hn1 : 1 ≤ n := hL₂ n hnL
    have hm1 : 1 ≤ m := hL₁ m hmL
    have hn_le : n ≤ N₂ + 1 := by
      have h1 : (n : ℝ) * β < T + 1 / 2 := by linarith [htn.1, htK.2]
      have h2 : (n : ℝ) < T / β + 1 := by
        have hβ_pos : 0 < β := by linarith
        rw [show T / β + 1 = (T + β) / β by field_simp, lt_div_iff₀ hβ_pos]; linarith
      have h3 : (n : ℝ) < (N₂ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (T / β)]
      have h4 : n < N₂ + 2 := by exact_mod_cast h3
      omega
    rcases eq_or_lt_of_le hn_le with rfl | hn_lt
    · exact Set.mem_union_right _ htn
    · left
      have hnS₂ : n ∈ S₂ := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, by omega⟩, hnL⟩
      have hmS₁ : m ∈ S₁ := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, Nat.le_floor ?_⟩, hmL⟩
        rw [le_div_iff₀ (by linarith)]
        linarith [htm.1, htK.2]
      exact Set.mem_iUnion₂.mpr ⟨n, hnS₂, Set.mem_iUnion₂.mpr ⟨m, hmS₁, htm, htn⟩⟩
  have hsub2 : A_fin ⊆ ((U₁ ∩ U₂) ∩ K) ∪ J_n N₂ := by
    intro t ht
    simp only [A_fin, Set.mem_iUnion] at ht
    obtain ⟨n, hnS₂, m, hmS₁, htm, htn⟩ := ht
    have hnL : L₂ n := (mem_filter.mp hnS₂).2
    have hmL : L₁ m := (mem_filter.mp hmS₁).2
    have hnIcc := mem_Icc.mp (mem_filter.mp hnS₂).1
    rcases eq_or_lt_of_le hnIcc.2 with rfl | hn_lt
    · exact Set.mem_union_right _ htn
    · left
      refine ⟨⟨Set.mem_iUnion₂.mpr ⟨m, hmL, htm⟩, Set.mem_iUnion₂.mpr ⟨n, hnL, htn⟩⟩, ?_, ?_⟩
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnIcc.1
        nlinarith [htn.1]
      · have hn_le : (n : ℝ) + 1 ≤ N₂ := by exact_mod_cast hn_lt
        have hN₂ : (N₂ : ℝ) ≤ T / β := Nat.floor_le (by positivity)
        have hmul : ((n : ℝ) + 1) * β ≤ T := by
          have := (le_div_iff₀ (by linarith)).mp (hn_le.trans hN₂)
          linarith
        nlinarith [htn.2]
  have hvol_J : ∀ n : ℕ, volume (J_n n) = 1 := fun n => by
    simp only [J_n, Real.volume_Ioo]; norm_num
  have hle1 : (volume ((U₁ ∩ U₂) ∩ K)).toReal ≤ (volume A_fin).toReal + 1 := by
    have h1 := measure_mono (μ := volume) hsub1
    have h2 := h1.trans (measure_union_le (μ := volume) A_fin (J_n (N₂ + 1)))
    rw [hvol_J] at h2
    have hA_nt : volume A_fin ≠ ⊤ := by
      have hsub_tot : A_fin ⊆ ⋃ n ∈ (S₂ : Set ℕ), J_n n :=
        Set.iUnion₂_subset fun n hn => Set.iUnion₂_subset fun _ _ => Set.inter_subset_right.trans (Set.subset_biUnion_of_mem hn)
      refine measure_ne_top_of_subset hsub_tot ?_
      exact ne_top_of_le_ne_top (by simp : (∑ _n ∈ S₂, (1 : ENNReal)) ≠ ⊤)
        ((measure_biUnion_finset_le (μ := volume) S₂ J_n).trans (by simp [hvol_J]))
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_nt, ENNReal.one_ne_top⟩) h2
    rwa [ENNReal.toReal_add hA_nt ENNReal.one_ne_top, ENNReal.toReal_one] at h3
  have hle2 : (volume A_fin).toReal ≤ (volume ((U₁ ∩ U₂) ∩ K)).toReal + 1 := by
    have h1 := measure_mono (μ := volume) hsub2
    have h2 := h1.trans (measure_union_le (μ := volume) ((U₁ ∩ U₂) ∩ K) (J_n N₂))
    rw [hvol_J] at h2
    have hK_nt : volume ((U₁ ∩ U₂) ∩ K) ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right (by simp [K])
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_nt, ENNReal.one_ne_top⟩) h2
    rwa [ENNReal.toReal_add hK_nt ENNReal.one_ne_top, ENNReal.toReal_one] at h3
  have hT_pos : 0 < T := by linarith
  rw [PT, ← hA_vol, one_div_mul_eq_div, ← sub_div, abs_div, abs_of_pos hT_pos]
  refine div_le_div_of_nonneg_right ?_ hT_pos.le
  rw [abs_le]; constructor <;> linarith

/-- Exact periodicity count of `n ∈ [1, N]` satisfying a `P`-periodic predicate:
for `P ≥ 1` and `R ⊆ ZMod P`, `|#{n ∈ [1, N] : (n : ZMod P) ∈ R} - (N / P) * #R| ≤ P`. -/
lemma card_periodic_Icc {P : ℕ} (hP : 1 ≤ P) (R : Finset (ZMod P)) (N : ℕ) :
    |(((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card : ℝ) -
      ((N : ℝ) / P) * (R.card : ℝ)| ≤ (P : ℝ) := by
  have : NeZero P := ⟨by omega⟩
  set q := N / P
  set r := N % P
  have hN : N = q * P + r := by rw [mul_comm]; exact (Nat.div_add_mod N P).symm
  have hr : r < P := Nat.mod_lt N (by omega)
  -- Each complete block `Icc (j * P + 1) ((j + 1) * P)` maps bijectively to `ZMod P`, hence has `R.card` hits!
  have hblock : ∀ j : ℕ,
      ((Icc (j * P + 1) ((j + 1) * P)).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card = R.card := by
    intro j
    have hjp : (j + 1) * P = j * P + P := by ring
    refine Finset.card_bij (fun n _ => (n : ZMod P))
      (fun n hn => (mem_filter.mp hn).2)
      (fun a ha b hb hab => by
        rw [mem_filter, mem_Icc, hjp] at ha hb
        set u := a - j * P
        set v := b - j * P
        have ha_eq : a = j * P + u := by omega
        have hb_eq : b = j * P + v := by omega
        have hu : 1 ≤ u ∧ u ≤ P := by omega
        have hv : 1 ≤ v ∧ v ≤ P := by omega
        have hmod : u % P = v % P := by
          have h1 := congrArg ZMod.val hab
          rw [ZMod.val_natCast, ZMod.val_natCast, ha_eq, hb_eq,
              Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h1
          exact h1
        have huv : u = v := by
          rcases eq_or_lt_of_le hu.2 with huP | hu_lt
          · rw [huP, Nat.mod_self] at hmod
            rcases eq_or_lt_of_le hv.2 with hvP | hv_lt
            · omega
            · rw [Nat.mod_eq_of_lt hv_lt] at hmod; omega
          · rw [Nat.mod_eq_of_lt hu_lt] at hmod
            rcases eq_or_lt_of_le hv.2 with hvP | hv_lt
            · rw [hvP, Nat.mod_self] at hmod; omega
            · rw [Nat.mod_eq_of_lt hv_lt] at hmod; omega
        omega)
      (fun z hz => by
        by_cases hz0 : z.val = 0
        · refine ⟨(j + 1) * P, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩, ?_⟩
          · have hcast : (((j + 1) * P : ℕ) : ZMod P) = z := by
              apply ZMod.val_injective P
              rw [ZMod.val_natCast, Nat.mul_mod_left, hz0]
            rwa [hcast]
          · apply ZMod.val_injective P
            rw [ZMod.val_natCast, Nat.mul_mod_left, hz0]
        · refine ⟨j * P + z.val, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := z.val_lt; nlinarith⟩, ?_⟩, ?_⟩
          · have hcast : ((j * P + z.val : ℕ) : ZMod P) = z := by
              apply ZMod.val_injective P
              rw [ZMod.val_natCast, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.val_lt]
            rwa [hcast]
          · apply ZMod.val_injective P
            rw [ZMod.val_natCast, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.val_lt])
  have hq_blocks : ∀ m : ℕ,
      ((Icc 1 (m * P)).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card = m * R.card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdisj : Disjoint (Icc 1 (m * P)) (Icc (m * P + 1) ((m + 1) * P)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_Icc] at h1 h2; omega
      have hunion : Icc 1 ((m + 1) * P) = Icc 1 (m * P) ∪ Icc (m * P + 1) ((m + 1) * P) := by
        have hmp : (m + 1) * P = m * P + P := by ring
        ext x; simp only [mem_Icc, mem_union, hmp]; omega
      rw [hunion, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
          ih, hblock m, add_mul, one_mul]
  have hlo : q * R.card ≤ ((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card := by
    rw [← hq_blocks q]
    exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (by omega)))
  have hhi : ((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card ≤ q * R.card + r := by
    have hsub : (Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R) ⊆
        (Icc 1 (q * P)).filter (fun n : ℕ => (n : ZMod P) ∈ R) ∪ Icc (q * P + 1) N := by
      intro x hx
      rw [mem_filter, mem_Icc] at hx
      by_cases h : x ≤ q * P
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hx.1.1, h⟩, hx.2⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hx.1.2⟩)
    calc ((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card
        ≤ ((Icc 1 (q * P)).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card + (Icc (q * P + 1) N).card :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ = q * R.card + r := by rw [hq_blocks q, Nat.card_Icc]; omega
  have hR_le : (R.card : ℝ) ≤ P := by
    have : R.card ≤ Fintype.card (ZMod P) := Finset.card_le_univ R
    rw [ZMod.card P] at this; exact_mod_cast this
  have hN_cast : (N : ℝ) = (q : ℝ) * P + r := by exact_mod_cast hN
  have hdiv : (N : ℝ) / P = (q : ℝ) + (r : ℝ) / P := by
    rw [hN_cast, add_div, mul_div_cancel_right₀ _ (by positivity)]
  have hr_lt : (r : ℝ) < P := by exact_mod_cast hr
  have hloR : (q : ℝ) * (R.card : ℝ) ≤ (((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R)).card : ℝ) ≤ (q : ℝ) * (R.card : ℝ) + r := by
    exact_mod_cast hhi
  have hr_prod : (r : ℝ) / P * (R.card : ℝ) ≤ r := by
    have : (R.card : ℝ) / P ≤ 1 := (div_le_one (by positivity)).mpr hR_le
    nlinarith [show (r : ℝ) / P * (R.card : ℝ) = (r : ℝ) * ((R.card : ℝ) / P) by ring]
  have hr_nn : 0 ≤ (r : ℝ) / P * (R.card : ℝ) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [hdiv, add_mul, abs_le]
  constructor <;> linarith

/-- CRT cardinality of units in `ZMod (∏_{p ∈ S} p)` for a finite set of primes `S`:
`#{x : ZMod P : Coprime x.val P} = P * ∏_{p ∈ S} (1 - 1/p)`. -/
lemma card_coprime_primorial (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (∏ p ∈ S, p)] :
    (((Finset.univ : Finset (ZMod (∏ p ∈ S, p))).filter
        (fun x : ZMod (∏ p ∈ S, p) => Nat.Coprime x.val (∏ p ∈ S, p))).card : ℝ) =
      ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
  have hpf_aux : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hp ih =>
      intro hT
      have hpp := hT p (mem_insert_self p s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
      have hs_ne : (∏ q ∈ s, q) ≠ 0 := (prod_pos fun q hq => (hs_pr q hq).pos).ne'
      rw [prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hs_ne, hpp.primeFactors, ih hs_pr]
      ext q; simp
  set P := ∏ p ∈ S, p
  -- Biject with `(Icc 1 P).filter (fun n => n.Coprime P)` which has card `Nat.totient P`
  have hcard_tot : ((Finset.univ : Finset (ZMod P)).filter (fun x : ZMod P => Nat.Coprime x.val P)).card =
      Nat.totient P := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun x _ => x.val)
      (fun x hx => mem_filter.mpr ⟨mem_range.mpr x.val_lt, (mem_filter.mp hx).2.symm⟩)
      (fun a _ b _ h => ZMod.val_injective P h)
      (fun n hn => by
        rw [mem_filter, mem_range] at hn
        refine ⟨(n : ZMod P), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]; exact hn.2.symm
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1])
  rw [hcard_tot]
  have hrat : (Nat.totient P : ℚ) = (P : ℚ) * ∏ p ∈ P.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors P
  have hreal := congrArg (fun x : ℚ => (x : ℝ)) hrat
  push_cast at hreal
  rw [hreal, hpf_aux S hS]
  congr 1; refine prod_congr rfl fun p _ => by rw [one_div]

/-- `PT T (NSet α) → κ(α)` as `T → ∞` (Equation `eq:measure of N_alpha`). -/
lemma PT_NSet_tendsto {α : ℝ} (hα : 1 ≤ α) :
    Tendsto (fun T => PT T (NSet α)) atTop (nhds (kappa α)) := by
  set S := primesLE ⌊α⌋₊
  set P := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_primesLE.mp hp).2
  have hPpos : 1 ≤ P := prod_pos fun p hp => (hS p hp).pos
  have : NeZero P := ⟨by omega⟩
  set R : Finset (ZMod P) := (Finset.univ : Finset (ZMod P)).filter (fun x => Nat.Coprime x.val P)
  have hR_card : (R.card : ℝ) = (P : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := card_coprime_primorial S hS
  -- For `T ≥ 2`: `|PT T (NSet α) - κ(α)| ≤ (P + 4) / T`
  have hbound : ∀ T : ℝ, 2 ≤ T → |PT T (NSet α) - kappa α| ≤ ((P : ℝ) + 4) / T := by
    intro T hT
    -- Express `PT T (NSet α)` via `PT_union_inter_eq_sum` with `U₁ = U₂ = NSet α`, OR directly:
    -- `NSet α ∩ [0, T]` has volume equal to `#((Icc 1 ⌊T/α⌋₊).filter (IsRough α)) ± 2`!
    set N := ⌊T / α⌋₊
    set C := (Icc 1 N).filter (IsRough α)
    have hvol_diff : |(volume (NSet α ∩ Set.Icc (0 : ℝ) T)).toReal - (C.card : ℝ)| ≤ 2 := by
      set A_fin : Set ℝ := ⋃ n ∈ C, Set.Ioo ((n : ℝ) * α - 1 / 2) ((n : ℝ) * α + 1 / 2)
      have hA_vol : (volume A_fin).toReal = (C.card : ℝ) := by
        simp only [A_fin]
        rw [measure_biUnion_finset (fun a _ b _ h => pairwiseDisjoint_Ioo_mul hα trivial trivial h)
            (fun _ _ => measurableSet_Ioo)]
        have h1 : ∀ n ∈ C, volume (Set.Ioo ((n : ℝ) * α - 1 / 2) ((n : ℝ) * α + 1 / 2)) = 1 := fun _ _ => by
          rw [Real.volume_Ioo]; norm_num
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]
      have hsub1 : NSet α ∩ Set.Icc (0 : ℝ) T ⊆ A_fin ∪ Set.Ioo (((N + 1 : ℕ) : ℝ) * α - 1 / 2) (((N + 1 : ℕ) : ℝ) * α + 1 / 2) := by
        intro t ⟨htN, htK⟩
        simp only [NSet, Set.mem_iUnion, Set.mem_ofPred_eq] at htN
        obtain ⟨n, hnR, htn⟩ := htN
        have hn_le : n ≤ N + 1 := by
          have h1 : (n : ℝ) * α < T + α := by linarith [htn.1, htK.2]
          have h2 : (n : ℝ) < T / α + 1 := by
            rw [show T / α + 1 = (T + α) / α by field_simp, lt_div_iff₀ (by linarith)]
            linarith
          have h3 : (n : ℝ) < (N : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (T / α)]
          have h4 : n < N + 2 := by exact_mod_cast h3
          omega
        rcases eq_or_lt_of_le hn_le with rfl | hlt
        · exact Set.mem_union_right _ htn
        · exact Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hnR.1, by omega⟩, hnR⟩, htn⟩)
      have hsub2 : A_fin ⊆ (NSet α ∩ Set.Icc (0 : ℝ) T) ∪ Set.Ioo ((N : ℝ) * α - 1 / 2) ((N : ℝ) * α + 1 / 2) := by
        intro t ht
        simp only [A_fin, Set.mem_iUnion] at ht
        obtain ⟨n, hnC, htn⟩ := ht
        have hnI := mem_Icc.mp (mem_filter.mp hnC).1
        have hnR := (mem_filter.mp hnC).2
        rcases eq_or_lt_of_le hnI.2 with rfl | hlt
        · exact Set.mem_union_right _ htn
        · left
          refine ⟨Set.mem_iUnion₂.mpr ⟨n, hnR, htn⟩, ?_, ?_⟩
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hnI.1
            nlinarith [htn.1]
          · have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hlt
            have h2 : (N : ℝ) ≤ T / α := Nat.floor_le (by positivity)
            have h3 : ((n : ℝ) + 1) * α ≤ T := (le_div_iff₀ (by linarith)).mp (h1.trans h2)
            nlinarith [htn.2]
      have hvol1 : volume (Set.Ioo (((N + 1 : ℕ) : ℝ) * α - 1 / 2) (((N + 1 : ℕ) : ℝ) * α + 1 / 2)) = 1 := by
        rw [Real.volume_Ioo]; norm_num
      have hvol2 : volume (Set.Ioo ((N : ℝ) * α - 1 / 2) ((N : ℝ) * α + 1 / 2)) = 1 := by
        rw [Real.volume_Ioo]; norm_num
      have hA_nt : volume A_fin ≠ ⊤ := by
        have h := measure_biUnion_finset_le (μ := volume) C (fun n => Set.Ioo ((n : ℝ) * α - 1 / 2) ((n : ℝ) * α + 1 / 2))
        refine ne_top_of_le_ne_top ?_ h
        exact ENNReal.sum_lt_top.mpr (fun _ _ => by rw [Real.volume_Ioo]; simp) |>.ne
      have hK_nt : volume (NSet α ∩ Set.Icc (0 : ℝ) T) ≠ ⊤ :=
        measure_ne_top_of_subset Set.inter_subset_right (by simp)
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_nt, ENNReal.one_ne_top⟩)
        ((measure_mono hsub1).trans (by rw [← hvol1]; exact measure_union_le _ _))
      rw [ENNReal.toReal_add hA_nt ENNReal.one_ne_top, ENNReal.toReal_one, hA_vol] at h1
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_nt, ENNReal.one_ne_top⟩)
        ((measure_mono hsub2).trans (by rw [← hvol2]; exact measure_union_le _ _))
      rw [ENNReal.toReal_add hK_nt ENNReal.one_ne_top, ENNReal.toReal_one, hA_vol] at h2
      rw [abs_le]; constructor <;> linarith
    have hC_eq : C = (Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R) := by
      ext n; simp only [C, mem_filter, mem_Icc, R, mem_univ, true_and]
      refine and_congr_right fun hn => ?_
      rw [isRough_iff_coprime_primorial (by linarith) hn.1, ZMod.val_natCast]
      have hgcd : (n % P).gcd P = n.gcd P := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      simp only [Nat.Coprime, hgcd]; rfl
    have hper := card_periodic_Icc hPpos R N
    rw [← hC_eq, hR_card] at hper
    have hN_err : |(N : ℝ) - T / α| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Nat.floor_le (show 0 ≤ T / α by positivity), Nat.lt_floor_add_one (T / α)]
    have hprod_le1 : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 1 :=
      prod_le_one (fun p hp => by
        have : (1 : ℝ) / p ≤ 1 := (div_le_one (by exact_mod_cast (hS p hp).pos)).mpr (by exact_mod_cast (hS p hp).one_le)
        linarith) (fun p _ => by linarith [show (0 : ℝ) ≤ (1 : ℝ) / p by positivity])
    have hprod_nn : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) :=
      prod_nonneg fun p hp => by
        have : (1 : ℝ) / p ≤ 1 := (div_le_one (by exact_mod_cast (hS p hp).pos)).mpr (by exact_mod_cast (hS p hp).one_le)
        linarith
    have hmain_eq : ((N : ℝ) / P) * ((P : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p)) =
        (N : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := by field_simp
    rw [hmain_eq] at hper
    have hkappa_T : T * kappa α = (T / α) * ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
      simp only [kappa, S]; ring
    have hdiff_tot : |(volume (NSet α ∩ Set.Icc (0 : ℝ) T)).toReal - T * kappa α| ≤ (P : ℝ) + 4 := by
      rw [hkappa_T]
      have h1 := abs_le.mp hvol_diff
      have h2 := abs_le.mp hper
      have h3 := abs_le.mp hN_err
      have h4 : |((N : ℝ) - T / α) * ∏ p ∈ S, (1 - (1 : ℝ) / p)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hprod_nn]
        nlinarith
      have h5 := abs_le.mp h4
      rw [abs_le]; constructor <;> linarith
    have hT_pos : 0 < T := by linarith
    rw [PT, show (volume (NSet α ∩ Set.Icc (0 : ℝ) T)).toReal / T - kappa α =
        ((volume (NSet α ∩ Set.Icc (0 : ℝ) T)).toReal - T * kappa α) / T by field_simp,
        abs_div, abs_of_pos hT_pos]
    exact div_le_div_of_nonneg_right hdiff_tot hT_pos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (((P : ℝ) + 4) / ε + 1), fun T hT => ?_⟩
  rw [Real.dist_eq]
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT_big : ((P : ℝ) + 4) / ε < T := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hT)
  calc |PT T (NSet α) - kappa α| ≤ ((P : ℝ) + 4) / T := hbound T hT2
    _ < ε := by rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hε] at hT_big; linarith

/-! ### Part 5: No Overlap When `[α, β] ≤ 1` (Lemmas 2.6 & 2.7) -/

/-- **Lemma 2.7 (`lem:erdos for rationals`)**: If `α > β ≥ 1`, `α/β ∉ ℕ`, and `[α, β] ≤ α/β`,
then `m α ≠ n β` for all `m, n ≥ 1` with `P⁻(m) > α`. -/
lemma no_diagonal_rough {α β : ℝ} (hβ : 1 ≤ β) (hβα : β < α)
    (hnotN : ∀ k : ℕ, α ≠ (k : ℝ) * β) (hR : bracket α β ≤ α / β)
    {m n : ℕ} (hm : IsRough α m) (_hn : 1 ≤ n) :
    (m : ℝ) * α ≠ (n : ℝ) * β := by
  intro heq
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hrat : ∃ q : ℚ, (q : ℝ) = α / β := ⟨(n : ℚ) / (m : ℚ), by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by have := hm.1; omega : m ≠ 0)
    push_cast; field_simp; linarith⟩
  obtain ⟨q, hq⟩ := hrat
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hα_pos hβ_pos
    exact_mod_cast this
  set s : ℕ := q.num.natAbs
  set t : ℕ := q.den
  have hs_pos : 0 < s := rat_num_pos_of_pos hq_pos
  have ht_pos : 0 < t := q.den_pos
  have hcop : Nat.Coprime s t := q.reduced
  have hq_eq : α / β = (s : ℝ) / (t : ℝ) := by
    have h1 := congrArg (fun x : ℚ => (x : ℝ)) (rat_eq_div_num_den hq_pos)
    push_cast at h1; linarith
  have hbr : bracket α β = (t : ℝ) / β := (bracket_of_reduced hα_pos hβ_pos hs_pos ht_pos hcop hq_eq).2
  have ht_le_α : (t : ℝ) ≤ α := by
    rw [hbr] at hR
    exact (div_le_div_iff_of_pos_right hβ_pos).mp hR
  -- From `m α = n β` and `α/β = s/t`, we get `m * s = n * t`, hence `t ∣ m`
  have hms_nt : m * s = n * t := by
    have hreal : (m : ℝ) * s = (n : ℝ) * t := by
      have : (m : ℝ) * (α / β) = (n : ℝ) := by rw [mul_div_assoc', heq, mul_div_cancel_right₀ _ hβ_pos.ne']
      rw [hq_eq] at this
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp at this; linarith
    exact_mod_cast hreal
  have ht_dvd_m : t ∣ m := hcop.symm.dvd_of_dvd_mul_right ⟨n, by linarith⟩
  -- Since `P⁻(m) > α` and `t ≤ α` with `t ∣ m`, `t` has no prime factors, so `t = 1`
  have ht1 : t = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd hne
    have hp_le : (p : ℝ) ≤ α := (Nat.cast_le.mpr (Nat.le_of_dvd ht_pos hpt)).trans ht_le_α
    have hp_gt : α < (p : ℝ) := hm.2 p hp (hpt.trans ht_dvd_m)
    linarith
  -- Thus `α/β = s ∈ ℕ`, contradicting `hnotN`
  rw [ht1, Nat.cast_one, div_one] at hq_eq
  exact hnotN s ((div_eq_iff hβ_pos.ne').mp hq_eq)

/-- **Lemma 2.6 (`lem:R<1`)**: If `α > β ≥ 1`, `α/β ∈ ℚ \ ℕ`, and `[α, β] ≤ 1`, then `N_α ∩ N_β = ∅`. -/
lemma NSet_disjoint_of_bracket_le_one {α β : ℝ} (hβ : 1 ≤ β) (hβα : β < α)
    (hrat : RatioRat α β) (hnotN : ∀ k : ℕ, α ≠ (k : ℝ) * β) (hR : bracket α β ≤ 1) :
    Disjoint (NSet α) (NSet β) := by
  rw [Set.disjoint_left]
  intro x hxα hxβ
  simp only [NSet, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Ioo] at hxα hxβ
  obtain ⟨m, hm, hm1, hm2⟩ := hxα
  obtain ⟨n, hn, hn1, hn2⟩ := hxβ
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlt1 : |(m : ℝ) * α - (n : ℝ) * β| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hR_le_ratio : bracket α β ≤ α / β :=
    hR.trans ((one_le_div hβ_pos).mpr hβα.le)
  have hne : (m : ℝ) * α ≠ (n : ℝ) * β := no_diagonal_rough hβ hβα hnotN hR_le_ratio hm hn.1
  obtain ⟨q, hq⟩ := hrat
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hα_pos hβ_pos
    exact_mod_cast this
  set s : ℕ := q.num.natAbs
  set t : ℕ := q.den
  have hs_pos : 0 < s := rat_num_pos_of_pos hq_pos
  have ht_pos : 0 < t := q.den_pos
  have hcop : Nat.Coprime s t := q.reduced
  have hq_eq : α / β = (s : ℝ) / (t : ℝ) := by
    have h1 := congrArg (fun x : ℚ => (x : ℝ)) (rat_eq_div_num_den hq_pos)
    push_cast at h1; linarith
  have hbr : bracket α β = (t : ℝ) / β := (bracket_of_reduced hα_pos hβ_pos hs_pos ht_pos hcop hq_eq).2
  have hms_ne_nt : (m : ℤ) * (s : ℤ) ≠ (n : ℤ) * (t : ℤ) := by
    intro heq
    apply hne
    have hreal : (m : ℝ) * (s : ℝ) = (n : ℝ) * (t : ℝ) := by exact_mod_cast heq
    have hα_eq : α = β * ((s : ℝ) / (t : ℝ)) := by rw [← hq_eq]; field_simp
    rw [hα_eq]
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    field_simp; linarith
  have hint_ge1 : (1 : ℝ) ≤ |((m : ℤ) * (s : ℤ) - (n : ℤ) * (t : ℤ) : ℤ)| := by
    have hne0 : (m : ℤ) * (s : ℤ) - (n : ℤ) * (t : ℤ) ≠ 0 := sub_ne_zero.mpr hms_ne_nt
    have h1 : (1 : ℤ) ≤ |(m : ℤ) * (s : ℤ) - (n : ℤ) * (t : ℤ)| := Int.one_le_abs hne0
    exact_mod_cast h1
  have hident : |(m : ℝ) * α - (n : ℝ) * β| =
      |((m : ℤ) * (s : ℤ) - (n : ℤ) * (t : ℤ) : ℤ)| / bracket α β := by
    rw [hbr]
    have hα_eq : α = β * ((s : ℝ) / (t : ℝ)) := by rw [← hq_eq]; field_simp
    rw [hα_eq]
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) * (β * ((s : ℝ) / (t : ℝ))) - (n : ℝ) * β =
        (((m : ℤ) * (s : ℤ) - (n : ℤ) * (t : ℤ) : ℤ) : ℝ) / ((t : ℝ) / β) := by
      push_cast; field_simp
    rw [h1, abs_div, abs_of_pos (div_pos (by positivity) hβ_pos), Int.cast_abs]
  have hbr_pos : 0 < bracket α β := by rw [hbr]; exact div_pos (by positivity) hβ_pos
  have hge1 : 1 ≤ |(m : ℝ) * α - (n : ℝ) * β| := by
    rw [hident, one_le_div hbr_pos]
    exact hR.trans hint_ge1
  linarith

/-! ### Part 6: Weyl Equidistribution on `AddCircle 1` & Haight's Lemma (Lemma 2.8) -/

/-- Geometric sum bound for nonzero Fourier characters at an irrational rotation `θ`. -/
lemma norm_sum_fourier_le {θ : ℝ} (hθ : ¬ ∃ q : ℚ, (q : ℝ) = θ) {k : ℤ} (hk : k ≠ 0) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, fourier (T := (1 : ℝ)) k (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))‖ ≤
      2 / ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) - 1‖ := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      have h1' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero h1') Complex.I_ne_zero
    have hkm : ((k : ℝ) * θ : ℂ) = (m : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I) * ((k : ℂ) * (θ : ℂ)) = (2 * Real.pi * Complex.I) * (m : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((k : ℂ) * (θ : ℂ))
            = 2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have := mul_left_cancel₀ hpi hmul
      simpa using this
    have hreal : (k : ℝ) * θ = (m : ℝ) := by
      have := congrArg Complex.re hkm
      simpa using this
    have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact hθ ⟨(m : ℚ) / (k : ℚ), by push_cast; rw [div_eq_iff hk0]; linarith⟩
  have hnorm_z : ‖z‖ = 1 := by
    simp only [z]
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ) = (((2 * Real.pi * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsum_eq : ∑ n ∈ Icc 1 N, fourier (T := (1 : ℝ)) k (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) =
      ∑ n ∈ Icc 1 N, z ^ n := by
    refine sum_congr rfl fun n _ => ?_
    simp only [fourier_coe_apply, z, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_eq]
  have hgeom : ∀ M : ℕ, (∑ n ∈ Icc 1 M, z ^ n) * (z - 1) = z ^ (M + 1) - z := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), add_mul, ih]
      ring
  have hnorm_rhs : ‖z ^ (N + 1) - z‖ ≤ 2 := by
    calc ‖z ^ (N + 1) - z‖ ≤ ‖z ^ (N + 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = ‖z‖ ^ (N + 1) + ‖z‖ := by rw [norm_pow]
      _ = 2 := by rw [hnorm_z, one_pow]; norm_num
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  rw [le_div_iff₀ hpos, ← norm_mul, hgeom N]
  exact hnorm_rhs

/-- Weyl equidistribution on `AddCircle 1` for continuous functions (via `span_fourier_closure_eq_top`). -/
theorem weyl_equidist_addCircle {θ : ℝ} (hθ : ¬ ∃ q : ℚ, (q : ℝ) = θ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)))
      atTop (nhds (∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Approximate `f` uniformly within `ε / 4` by a finite linear combination of `fourier k`
  have hf_mem : f ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    have htop : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]; trivial
    exact htop
  rw [Metric.mem_closure_iff] at hf_mem
  obtain ⟨P, hP_span, hPf⟩ := hf_mem (ε / 4) (by linarith)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, rfl⟩ := hP_span
  set P : C(AddCircle (1 : ℝ), ℂ) := c.sum fun k a => a • fourier k
  have hP_dist : ∀ x : AddCircle (1 : ℝ), ‖f x - P x‖ < ε / 4 := fun x => by
    have hle : ‖f x - P x‖ ≤ ‖f - P‖ := ContinuousMap.norm_coe_le_norm (f - P) x
    rw [dist_eq_norm] at hPf
    exact lt_of_le_of_lt hle hPf
  -- Integral of `P` equals `c 0`
  have hInt_P : ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle = c 0 := by
    simp only [P, Finsupp.sum]
    have hP_eval : (fun x => (∑ k ∈ c.support, c k • fourier (T := (1 : ℝ)) k) x) =
        fun x => ∑ k ∈ c.support, c k * fourier (T := (1 : ℝ)) k x := by
      ext x; simp [ContinuousMap.coe_sum, Finset.sum_apply]
    rw [hP_eval, integral_finsetSum _ (fun k _ => ((fourier k).continuous.const_mul (c k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hterm : ∀ k ∈ c.support, ∫ x : AddCircle (1 : ℝ), c k * fourier (T := (1 : ℝ)) k x ∂AddCircle.haarAddCircle =
        if k = 0 then c 0 else 0 := fun k _ => by
      rw [integral_const_mul]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg hk]
        have hzero : ∫ x : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) k x ∂AddCircle.haarAddCircle = 0 := by
          rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
          have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 (fourier (T := (1 : ℝ)) k)
          rw [zero_add] at hpre
          rw [← hpre]
          set w : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
          have hw_ne : w ≠ 0 := by
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hkC
          have hcongr : ∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) =
              ∫ t in (0 : ℝ)..1, Complex.exp (w * (t : ℂ)) := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            simp only [fourier_coe_apply, w]; congr 1; simp
          rw [hcongr]
          have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun x : ℝ => Complex.exp (w * (x : ℂ)) / w) (Complex.exp (w * (t : ℂ))) t := by
            intro t _
            have h1 : HasDerivAt (fun x : ℝ => w * (x : ℂ)) w t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
            have h2 := (Complex.hasDerivAt_exp (w * (t : ℂ))).comp t h1
            have h3 := h2.div_const w
            rwa [mul_div_cancel_right₀ _ hw_ne] at h3
          have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (w * (x : ℂ))) volume 0 1 :=
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
          simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          have hexp1 : Complex.exp w = 1 := by
            rw [Complex.exp_eq_one_iff]
            exact ⟨k, by simp only [w]; ring⟩
          rw [hexp1, sub_self]
        rw [hzero, mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq']
    by_cases h0 : (0 : ℤ) ∈ c.support
    · rw [if_pos h0]
    · rw [if_neg h0]; exact (Finsupp.notMem_support_iff.mp h0).symm
  -- Integral difference `‖∫ f - ∫ P‖ ≤ ε / 4`
  have hInt_diff : ‖∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle -
      ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle‖ ≤ ε / 4 := by
    rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x : AddCircle (1 : ℝ), (f x - P x) ∂AddCircle.haarAddCircle‖
        ≤ ∫ x : AddCircle (1 : ℝ), ‖f x - P x‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : AddCircle (1 : ℝ), (ε / 4) ∂AddCircle.haarAddCircle :=
          integral_mono (f.continuous.sub P.continuous |>.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) (fun x => (hP_dist x).le)
      _ = ε / 4 := by simp
  -- Bound the tail sum over `k ∈ c.support.erase 0`
  set B : ℝ := ∑ k ∈ c.support.erase 0, ‖c k‖ * (2 / ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) - 1‖)
  have hB_nn : 0 ≤ B := sum_nonneg fun k _ => by positivity
  refine ⟨max 1 (Nat.ceil (4 * B / ε) + 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hB_N : B / (N : ℝ) < ε / 4 := by
    have hN_gt : 4 * B / ε < (N : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hN)))
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hN_gt
    linarith
  -- Split `avg(f) - ∫ f = (avg(f) - avg(P)) + (avg(P) - c 0) + (∫ P - ∫ f)`
  have havg_fP : ‖((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) -
      ((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε / 4 := by
    rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Icc 1 N, (f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) - P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)))‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, ‖f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) - P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Icc 1 N, (ε / 4) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => (hP_dist _).le) (by positivity)
      _ = ε / 4 := by simp [Nat.card_Icc]; field_simp
  have havg_P : ‖((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) - c 0‖ ≤ B / (N : ℝ) := by
    have hP_sum : ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) =
        (N : ℂ) * c 0 + ∑ k ∈ c.support.erase 0, c k * ∑ n ∈ Icc 1 N, fourier (T := (1 : ℝ)) k (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 : ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) =
          ∑ k ∈ c.support, c k * ∑ n ∈ Icc 1 N, fourier (T := (1 : ℝ)) k (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) := by
        simp only [P, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => (mul_sum _ _ _).symm
      rw [h1]
      by_cases h0 : (0 : ℤ) ∈ c.support
      · rw [← add_sum_erase _ _ h0]
        congr 1
        simp [Nat.card_Icc, mul_comm]
      · rw [Finsupp.notMem_support_iff.mp h0, mul_zero, zero_add, erase_eq_of_notMem h0]
    rw [hP_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul, add_sub_cancel_left,
        norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc ‖∑ k ∈ c.support.erase 0, c k * ∑ n ∈ Icc 1 N, fourier (T := (1 : ℝ)) k (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))‖
        ≤ ∑ k ∈ c.support.erase 0, ‖c k * ∑ n ∈ Icc 1 N, fourier (T := (1 : ℝ)) k (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ B := sum_le_sum fun k hk => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_fourier_le hθ (mem_erase.mp hk).1 N) (norm_nonneg _)
  rw [dist_eq_norm]
  have hInt_diff' : ‖∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle -
      ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle‖ ≤ ε / 4 := by
    rwa [norm_sub_rev]
  calc ‖((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) -
          ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle‖
      = ‖(((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) -
          ((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))) +
        (((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) - c 0) +
        (∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle -
          ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle)‖ := by rw [hInt_P]; congr 1; ring
    _ ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, f (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) -
          ((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))‖ +
        ‖((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N, P (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ)) - c 0‖ +
        ‖∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle -
          ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε / 4 + B / (N : ℝ) + ε / 4 := by linarith
    _ < ε := by linarith

/-- Periodized tent function on `AddCircle 1`:
`Φ_α(x) = max 0 (1 - α * dist_Z(x))`, where `dist_Z(t) = min (fract t) (1 - fract t)`.
For `α ≥ 1` and `t ∈ ℝ`, `Φ_α(t) = ∑_{m ∈ ℤ} max 0 (1 - α |t - m|)`. -/
noncomputable def tentFn (α : ℝ) (t : ℝ) : ℝ :=
  max 0 (1 - α * min (Int.fract t) (1 - Int.fract t))

lemma tentFn_periodic (α : ℝ) : Function.Periodic (tentFn α) 1 := by
  intro t; simp [tentFn, Int.fract_add_one]

lemma tentFn_eq_of_Icc {α t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tentFn α t = max 0 (1 - α * min t (1 - t)) := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp [tentFn]
  · simp [tentFn, Int.fract_eq_self.mpr ⟨ht0, hlt⟩]

lemma tentFn_continuous (α : ℝ) : Continuous (tentFn α) := by
  -- `min (fract t) (1 - fract t) = |fract (t + 1/2) - 1/2|`? Even simpler: `min (fract t) (1 - fract t)`
  -- is continuous on every `[k, k+1]` and agrees at integer endpoints (value `0`)!
  have hd_cont : Continuous (fun t : ℝ => min (Int.fract t) (1 - Int.fract t)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ∃ k : ℤ, (k : ℝ) = x
    · obtain ⟨k, rfl⟩ := hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have hk0 : min (Int.fract (k : ℝ)) (1 - Int.fract (k : ℝ)) = 0 := by simp
      rw [hk0, sub_zero]
      have hnn : 0 ≤ min (Int.fract y) (1 - Int.fract y) :=
        le_min (Int.fract_nonneg y) (by linarith [Int.fract_lt_one y])
      rw [abs_of_nonneg hnn]
      rcases le_or_gt (k : ℝ) y with hle | hgt
      · have hlt1 : y < (k : ℝ) + 1 := by
          have : y - (k : ℝ) < 1 / 2 := (le_abs_self _).trans_lt (hy.trans_le (min_le_left _ _))
          linarith
        have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hle, hlt1⟩
        have hfr : Int.fract y = y - (k : ℝ) := by rw [Int.fract, hfl]
        calc min (Int.fract y) (1 - Int.fract y) ≤ Int.fract y := min_le_left _ _
          _ = |y - (k : ℝ)| := by rw [hfr, abs_of_nonneg (by linarith)]
          _ < ε := hy.trans_le (min_le_right _ _)
      · have hge : ((k - 1 : ℤ) : ℝ) ≤ y := by
          have : (k : ℝ) - y < 1 / 2 := by
            have := lt_of_lt_of_le hy (min_le_left _ _)
            rw [abs_of_neg (by linarith)] at this; linarith
          push_cast; linarith
        have hfl : ⌊y⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨hge, by push_cast; linarith⟩
        have hfr : 1 - Int.fract y = (k : ℝ) - y := by rw [Int.fract, hfl]; push_cast; ring
        calc min (Int.fract y) (1 - Int.fract y) ≤ 1 - Int.fract y := min_le_right _ _
          _ = |y - (k : ℝ)| := by rw [hfr, abs_of_neg (by linarith)]; ring
          _ < ε := hy.trans_le (min_le_right _ _)
    · -- `x` is not an integer, so `⌊x⌋ < x < ⌊x⌋ + 1` and `Int.fract` is locally `y - ⌊x⌋`
      set k : ℤ := ⌊x⌋
      have hk1 : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨k, h⟩
      have hk2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
      have hev : (fun y : ℝ => min (Int.fract y) (1 - Int.fract y)) =ᶠ[𝓝 x]
          (fun y : ℝ => min (y - (k : ℝ)) (1 - (y - (k : ℝ)))) := by
        have hopen : Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∈ 𝓝 x := Ioo_mem_nhds hk1 hk2
        filter_upwards [hopen] with y hy
        have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
        simp only [Int.fract, hfl]
      exact ((continuous_id.sub continuous_const).min (continuous_const.sub (continuous_id.sub continuous_const))).continuousAt.congr hev.symm
  exact continuous_const.max (continuous_const.sub (continuous_const.mul hd_cont))

/-- Integral of `tentFn α` over `[0, 1]` equals `1 / α` for `α ≥ 2`. -/
lemma integral_tentFn_eq_inv {α : ℝ} (hα : 2 ≤ α) :
    ∫ t in (0 : ℝ)..1, tentFn α t = 1 / α := by
  have hα_pos : 0 < α := by linarith
  have hinv_le : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hα
  have hcont : Continuous (tentFn α) := tentFn_continuous α
  -- Split `[0, 1]` into `[0, 1/α]`, `[1/α, 1 - 1/α]`, `[1 - 1/α, 1]`
  have h1 : ∫ t in (0 : ℝ)..1, tentFn α t =
      (∫ t in (0 : ℝ)..(1 / α), tentFn α t) +
      (∫ t in (1 / α)..(1 - 1 / α), tentFn α t) +
      (∫ t in (1 - 1 / α)..1, tentFn α t) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (1 / α)) (hcont.intervalIntegrable (μ := volume) (1 / α) (1 - 1 / α))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (1 - 1 / α)) (hcont.intervalIntegrable (μ := volume) (1 - 1 / α) 1)
    linarith
  rw [h1]
  have hinv_pos : 0 < 1 / α := by positivity
  have hint_id : ∀ a b : ℝ, ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := fun a b => by
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := fun t _ => by
      have h := (hasDerivAt_pow 2 t).div_const 2
      simpa using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
    ring
  have hpart1 : ∫ t in (0 : ℝ)..(1 / α), tentFn α t = 1 / (2 * α) := by
    have hcongr : ∫ t in (0 : ℝ)..(1 / α), tentFn α t = ∫ t in (0 : ℝ)..(1 / α), (1 - α * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by positivity)] at ht
      have ht1 := ht.1; have ht2 := ht.2
      rw [tentFn_eq_of_Icc ht1 (by linarith), min_eq_left (by linarith)]
      have hmul : α * t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ht2 hα_pos.le
        rwa [mul_one_div_cancel hα_pos.ne'] at this
      exact max_eq_right (by linarith)
    have hint : IntervalIntegrable (fun t : ℝ => α * t) volume 0 (1 / α) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_id]
    simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp; ring
  have hpart2 : ∫ t in (1 / α)..(1 - 1 / α), tentFn α t = 0 := by
    have hcongr : ∫ t in (1 / α)..(1 - 1 / α), tentFn α t = ∫ _t in (1 / α)..(1 - 1 / α), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht1 := ht.1; have ht2 := ht.2
      rw [tentFn_eq_of_Icc (by linarith) (by linarith)]
      have hmin_ge : 1 / α ≤ min t (1 - t) := le_min ht1 (by linarith)
      have hmul : 1 ≤ α * min t (1 - t) := by
        have := mul_le_mul_of_nonneg_left hmin_ge hα_pos.le
        rwa [mul_one_div_cancel hα_pos.ne'] at this
      exact max_eq_left (by linarith)
    rw [hcongr]; simp
  have hpart3 : ∫ t in (1 - 1 / α)..1, tentFn α t = 1 / (2 * α) := by
    have hcongr : ∫ t in (1 - 1 / α)..1, tentFn α t = ∫ t in (1 - 1 / α)..1, (1 - α * (1 - t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht1 := ht.1; have ht2 := ht.2
      rw [tentFn_eq_of_Icc (by linarith) ht2, min_eq_right (by linarith)]
      have hmul : α * (1 - t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 / α by linarith) hα_pos.le
        rwa [mul_one_div_cancel hα_pos.ne'] at this
      exact max_eq_right (by linarith)
    rw [hcongr]
    have hlin : (fun t : ℝ => 1 - α * (1 - t)) = fun t => (1 - α) + α * t := by ext t; ring
    have hint : IntervalIntegrable (fun t : ℝ => α * t) volume (1 - 1 / α) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [hlin, intervalIntegral.integral_add intervalIntegrable_const hint,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_id]
    simp only [smul_eq_mul]
    field_simp; ring
  rw [hpart1, hpart2, hpart3]; ring

/-- For `α ≥ 2`, `n ≥ 1`, and `N₁ ≥ ⌊(n*β + 1)/α⌋₊`, the sum over `m ∈ Icc 1 N₁` of
`max 0 (1 - |m*α - n*β|)` equals `tentFn α (n * β / α)` whenever `n * β ≥ 1`! -/
lemma sum_tent_eq_tentFn {α β : ℝ} (hα : 2 ≤ α) (hβ : 1 ≤ β) {n N₁ : ℕ}
    (hn : 1 ≤ n) (hN₁ : ⌊((n : ℝ) * β + 1) / α⌋₊ ≤ N₁) :
    ∑ m ∈ Icc 1 N₁, max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) = tentFn α ((n : ℝ) * β / α) := by
  have hα_pos : 0 < α := by linarith
  set t : ℝ := (n : ℝ) * β / α
  have ht_pos : 0 < t := by positivity
  -- Nearest integer `m₀ = ⌊t + 1/2⌋₊`
  set m₀ : ℕ := ⌊t + 1 / 2⌋₊
  have hm₀_bound : |t - (m₀ : ℝ)| = min (Int.fract t) (1 - Int.fract t) := by
    set k : ℕ := ⌊t⌋₊
    have hk : (k : ℝ) ≤ t ∧ t < (k : ℝ) + 1 := ⟨Nat.floor_le ht_pos.le, Nat.lt_floor_add_one t⟩
    have hfr : Int.fract t = t - (k : ℝ) := by
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩]; push_cast; rfl
    rcases lt_or_ge (Int.fract t) (1 / 2) with hlt | hge
    · have hm₀_eq : m₀ = k := Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
      rw [hm₀_eq, min_eq_left (by linarith), hfr, abs_of_nonneg (by linarith)]
    · have hm₀_eq : m₀ = k + 1 := Nat.floor_eq_iff (by positivity) |>.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hm₀_eq, min_eq_right (by linarith), hfr]; push_cast
      rw [abs_of_nonpos (by linarith)]; ring
  -- Any `m ≠ m₀` has `|m * α - n * β| ≥ 1`, so its term is `0`!
  have hother : ∀ m : ℕ, m ≠ m₀ → max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) = 0 := by
    intro m hne
    refine max_eq_left ?_
    have hdist : 1 / 2 ≤ |t - (m : ℝ)| := by
      have hm₀_le : (m₀ : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by positivity)
      have hm₀_gt : t + 1 / 2 < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (m : ℝ) + 1 ≤ m₀ := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h1 : (m₀ : ℝ) + 1 ≤ m := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; linarith
    have hmul : |(m : ℝ) * α - (n : ℝ) * β| = α * |t - (m : ℝ)| := by
      have : (m : ℝ) * α - (n : ℝ) * β = -(α * (t - (m : ℝ))) := by simp only [t]; field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hα_pos]
    rw [hmul]; nlinarith
  have hm₀_eq_val : max 0 (1 - |(m₀ : ℝ) * α - (n : ℝ) * β|) = tentFn α t := by
    have hmul : |(m₀ : ℝ) * α - (n : ℝ) * β| = α * |t - (m₀ : ℝ)| := by
      have : (m₀ : ℝ) * α - (n : ℝ) * β = -(α * (t - (m₀ : ℝ))) := by simp only [t]; field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hα_pos]
    rw [hmul, hm₀_bound, tentFn]
  -- Check whether `m₀ ∈ Icc 1 N₁`:
  by_cases hm₀_0 : m₀ = 0
  · have hLHS : ∑ m ∈ Icc 1 N₁, max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) = 0 :=
      sum_eq_zero fun m hm => hother m (by have := (mem_Icc.mp hm).1; omega)
    rw [hLHS, ← hm₀_eq_val, hm₀_0, Nat.cast_zero, zero_mul, zero_sub, abs_neg, abs_of_pos (by positivity)]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) * β := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact (max_eq_left (by linarith)).symm
  · by_cases hm₀_le : m₀ ≤ N₁
    · have hm₀_mem : m₀ ∈ Icc 1 N₁ := mem_Icc.mpr ⟨by omega, hm₀_le⟩
      rw [sum_eq_single m₀ (fun m _ hne => hother m hne) (fun h => absurd hm₀_mem h), hm₀_eq_val]
    · -- If `m₀ > N₁ ≥ ⌊(n*β + 1)/α⌋₊`, then `m₀ * α - n * β > 1`, so both sides are `0`!
      have hLHS : ∑ m ∈ Icc 1 N₁, max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) = 0 :=
        sum_eq_zero fun m hm => hother m (by have := (mem_Icc.mp hm).2; omega)
      rw [hLHS, ← hm₀_eq_val]
      have hgt : ((n : ℝ) * β + 1) / α < (m₀ : ℝ) := by
        have h1 : ⌊((n : ℝ) * β + 1) / α⌋₊ < m₀ := by omega
        have h2 : ((n : ℝ) * β + 1) / α < (⌊((n : ℝ) * β + 1) / α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (⌊((n : ℝ) * β + 1) / α⌋₊ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h1
        linarith
      have hmul : (n : ℝ) * β + 1 < (m₀ : ℝ) * α := (div_lt_iff₀ hα_pos).mp hgt
      have habs : 1 ≤ |(m₀ : ℝ) * α - (n : ℝ) * β| := by
        rw [abs_of_pos (by linarith)]; linarith
      exact (max_eq_left (by linarith)).symm

/-- **Haight's Lemma (`Eq:HaightIntersection`)**: For `α, β ≥ 2` with `α/β` irrational,
`PT T (MSet α ∩ MSet β) → (1 / α) * (1 / β)` as `T → ∞`. -/
theorem PT_MSet_inter_tendsto_irrational {α β : ℝ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hirr : ¬ RatioRat α β) :
    Tendsto (fun T => PT T (MSet α ∩ MSet β)) atTop (nhds ((1 / α) * (1 / β))) := by
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hθ_irr : ¬ ∃ q : ℚ, (q : ℝ) = β / α := by
    intro ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, Rat.cast_zero] at hq
      exact (div_pos hβ_pos hα_pos).ne' hq.symm
    exact hirr ⟨q⁻¹, by rw [Rat.cast_inv, hq, inv_div]⟩
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hper_C : Function.Periodic (fun t : ℝ => (tentFn α t : ℂ)) 1 := fun t => by
    simp [tentFn_periodic α t]
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hper_C.lift, by
      refine continuous_quot_lift _ ?_
      exact Complex.continuous_ofReal.comp (tentFn_continuous α)⟩
  have hF_coe : ∀ t : ℝ, F (t : AddCircle (1 : ℝ)) = (tentFn α t : ℂ) := fun _ => rfl
  have hInt : ∫ x : AddCircle (1 : ℝ), F x ∂AddCircle.haarAddCircle = ((1 / α : ℝ) : ℂ) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 F
    rw [zero_add] at hpre
    rw [← hpre]
    simp_rw [hF_coe]
    rw [intervalIntegral.integral_ofReal, integral_tentFn_eq_inv hα]
  have hWeyl_C := weyl_equidist_addCircle hθ_irr F
  rw [hInt] at hWeyl_C
  -- Extract real part: `(1 / N) * ∑_{n=1}^N tentFn α (n * β / α) → 1 / α`
  have hWeyl_R : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Icc 1 N, tentFn α ((n : ℝ) * β / α))
      atTop (nhds (1 / α)) := by
    have hre := (Complex.continuous_re.tendsto _).comp hWeyl_C
    refine hre.congr fun N => ?_
    simp only [Function.comp_apply]
    have hsum : ∑ n ∈ Icc 1 N, F (((n : ℝ) * (β / α) : ℝ) : AddCircle (1 : ℝ)) =
        ((∑ n ∈ Icc 1 N, tentFn α ((n : ℝ) * β / α) : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun n _ => ?_
      rw [hF_coe, mul_div_assoc']
    rw [hsum]
    have hinv : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Now transfer from `N = ⌊T / β⌋₊` to `PT T (MSet α ∩ MSet β)`
  rw [Metric.tendsto_atTop] at hWeyl_R ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hWeyl_R (ε * β / 2) (by positivity)
  refine ⟨max (max (2 * β) (β * ((N₀ : ℝ) + 1))) (12 / ε + 1), fun T hT => ?_⟩
  have hT_2β : 2 * β ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_1 : 1 ≤ T := by linarith
  have hT_big : 12 / ε < T := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hT)
  set N := ⌊T / β⌋₊
  have hN_ge : N₀ ≤ N := by
    have h1 : β * ((N₀ : ℝ) + 1) ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have h2 : (N₀ : ℝ) + 1 ≤ T / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
    exact Nat.le_floor (by linarith)
  have hN_pos : 0 < N := by
    have : 2 ≤ T / β := (le_div_iff₀ hβ_pos).mpr (by linarith)
    exact lt_of_lt_of_le (by norm_num) (Nat.le_floor this)
  have hsum_eq : ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 ⌊(T + 1) / α⌋₊,
        max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) =
      ∑ n ∈ Icc 1 N, tentFn α ((n : ℝ) * β / α) := by
    refine sum_congr rfl fun n hn => ?_
    have hnI := mem_Icc.mp hn
    have hnb : (n : ℝ) * β ≤ T := by
      have : (n : ℝ) ≤ T / β := (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by positivity))
      exact (le_div_iff₀ hβ_pos).mp this
    exact sum_tent_eq_tentFn hα (by linarith) hnI.1 (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hα_pos.le))
  have hPT_err := PT_union_inter_eq_sum (α := α) (β := β) (T := T) (by linarith) (by linarith) hT_1
    (fun m => 1 ≤ m) (fun n => 1 ≤ n) (fun _ h => h) (fun _ h => h)
  dsimp only at hPT_err
  have hfilt_eq : ∀ (K : ℕ) (dec : DecidablePred (fun n : ℕ => 1 ≤ n)),
      @Finset.filter ℕ (fun n => 1 ≤ n) dec (Icc 1 K) = Icc 1 K := fun K dec =>
    @Finset.filter_true_of_mem ℕ (fun n => 1 ≤ n) dec (Icc 1 K) (fun n hn => (mem_Icc.mp hn).1)
  rw [show (⋃ m ∈ {m : ℕ | 1 ≤ m}, Set.Ioo ((m : ℝ) * α - 1 / 2) ((m : ℝ) * α + 1 / 2)) = MSet α from rfl,
      show (⋃ n ∈ {n : ℕ | 1 ≤ n}, Set.Ioo ((n : ℝ) * β - 1 / 2) ((n : ℝ) * β + 1 / 2)) = MSet β from rfl,
      hfilt_eq ⌊T / β⌋₊ _, hfilt_eq ⌊(T + 1) / α⌋₊ _, hsum_eq] at hPT_err
  have hW := hN₀ N hN_ge
  rw [Real.dist_eq] at hW ⊢
  set S_tent : ℝ := ∑ n ∈ Icc 1 N, tentFn α ((n : ℝ) * β / α)
  have hS_le : S_tent ≤ N := by
    calc S_tent ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n _ => by
            simp only [tentFn]
            have hnn : 0 ≤ min (Int.fract ((n : ℝ) * β / α)) (1 - Int.fract ((n : ℝ) * β / α)) :=
              le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one ((n : ℝ) * β / α)])
            exact max_le (by norm_num) (by nlinarith)
      _ = N := by simp [Nat.card_Icc]
  have hS_nn : 0 ≤ S_tent := sum_nonneg fun _ _ => le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hNT_diff : |(N : ℝ) / T - 1 / β| ≤ 1 / T := by
    have h1 : (N : ℝ) ≤ T / β ∧ T / β < (N : ℝ) + 1 := ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    have h2 : (N : ℝ) / T - 1 / β = ((N : ℝ) - T / β) / T := by field_simp
    rw [h2, abs_div, abs_of_pos hT_pos]
    refine div_le_div_of_nonneg_right ?_ hT_pos.le
    rw [abs_le]; constructor <;> linarith
  have h1_err : |(1 / T) * S_tent - (N : ℝ) / T * (1 / α)| < ε / 2 := by
    have h1 : (1 / T) * S_tent - (N : ℝ) / T * (1 / α) =
        ((N : ℝ) / T) * ((N : ℝ)⁻¹ * S_tent - 1 / α) := by
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp
    have hNT_pos : 0 < (N : ℝ) / T := div_pos (by exact_mod_cast hN_pos) hT_pos
    rw [h1, abs_mul, abs_of_pos hNT_pos]
    have hNT_le : (N : ℝ) / T ≤ 1 / β := by
      rw [div_le_div_iff₀ (by linarith) hβ_pos]
      have hfl : (N : ℝ) ≤ T / β := Nat.floor_le (by positivity)
      exact (le_div_iff₀ hβ_pos).mp hfl |>.trans_eq (by ring)
    calc (N : ℝ) / T * |(N : ℝ)⁻¹ * S_tent - 1 / α|
        ≤ (1 / β) * |(N : ℝ)⁻¹ * S_tent - 1 / α| := mul_le_mul_of_nonneg_right hNT_le (abs_nonneg _)
      _ < (1 / β) * (ε * β / 2) := mul_lt_mul_of_pos_left hW (by positivity)
      _ = ε / 2 := by field_simp
  have h2_err : |(N : ℝ) / T * (1 / α) - (1 / α) * (1 / β)| ≤ 1 / T := by
    have h1 : (N : ℝ) / T * (1 / α) - (1 / α) * (1 / β) = (1 / α) * ((N : ℝ) / T - 1 / β) := by ring
    have h1α_pos : 0 < 1 / α := by positivity
    rw [h1, abs_mul, abs_of_pos h1α_pos]
    have hα1 : 1 / α ≤ 1 := (div_le_one hα_pos).mpr (by linarith)
    calc 1 / α * |(N : ℝ) / T - 1 / β| ≤ 1 * (1 / T) := mul_le_mul hα1 hNT_diff (abs_nonneg _) (by norm_num)
      _ = 1 / T := one_mul _
  have h5T : 5 / T < ε / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hT_big
    linarith
  have h41 : 4 / T + 1 / T = 5 / T := by ring
  have htri1 := abs_le.mp hPT_err
  have htri2 := abs_lt.mp h1_err
  have htri3 := abs_le.mp h2_err
  rw [abs_lt]; constructor <;> linarith

/-- **Lemma 2.8 (`lem:overlap estimate for irrational ratios`)**:
For `α, β ≥ 2` with `α/β` irrational, `PT T (NSet α ∩ NSet β) → κ(α) * κ(β)` as `T → ∞`. -/
theorem PT_NSet_inter_tendsto_irrational {α β : ℝ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hirr : ¬ RatioRat α β) :
    Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds (kappa α * kappa β)) := by
  set S₁ := primesLE ⌊α⌋₊
  set S₂ := primesLE ⌊β⌋₊
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => (mem_primesLE.mp hp).2
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => (mem_primesLE.mp hp).2
  -- Define `d D = ∏ p ∈ D, p`
  let d : Finset ℕ → ℕ := fun D => ∏ p ∈ D, p
  have hd_pos : ∀ D ∈ S₁.powerset, 1 ≤ d D := fun D hD =>
    prod_pos fun p hp => (hS₁ p (mem_powerset.mp hD hp)).pos
  have hd_pos₂ : ∀ D ∈ S₂.powerset, 1 ≤ d D := fun D hD =>
    prod_pos fun p hp => (hS₂ p (mem_powerset.mp hD hp)).pos
  -- Finite inclusion-exclusion sum of `PT T (MSet (d₁ α) ∩ MSet (d₂ β))`:
  let G : ℝ → ℝ := fun T =>
    ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset,
      (-1 : ℝ) ^ (D₁.card + D₂.card) * PT T (MSet ((d D₁ : ℝ) * α) ∩ MSet ((d D₂ : ℝ) * β))
  -- Step 1: `G T → κ(α) * κ(β)` by Haight's Lemma applied to each pair `(D₁, D₂)`!
  have hG_lim : Tendsto G atTop (nhds (kappa α * kappa β)) := by
    have hterm_lim : ∀ D₁ ∈ S₁.powerset, ∀ D₂ ∈ S₂.powerset,
        Tendsto (fun T => (-1 : ℝ) ^ (D₁.card + D₂.card) * PT T (MSet ((d D₁ : ℝ) * α) ∩ MSet ((d D₂ : ℝ) * β)))
          atTop (nhds ((-1 : ℝ) ^ (D₁.card + D₂.card) * ((1 / ((d D₁ : ℝ) * α)) * (1 / ((d D₂ : ℝ) * β))))) := by
      intro D₁ hD₁ D₂ hD₂
      have hd₁ : (1 : ℝ) ≤ d D₁ := by exact_mod_cast hd_pos D₁ hD₁
      have hd₂ : (1 : ℝ) ≤ d D₂ := by exact_mod_cast hd_pos₂ D₂ hD₂
      have hirr' : ¬ RatioRat ((d D₁ : ℝ) * α) ((d D₂ : ℝ) * β) := by
        intro ⟨q, hq⟩
        exact hirr ⟨q * (d D₂ : ℚ) / (d D₁ : ℚ), by
          push_cast; rw [hq]; field_simp [show (d D₁ : ℝ) ≠ 0 by linarith, show (d D₂ : ℝ) ≠ 0 by linarith]⟩
      exact (PT_MSet_inter_tendsto_irrational (by nlinarith) (by nlinarith) hirr').const_mul _
    have hsum_lim := tendsto_finsetSum S₁.powerset fun D₁ hD₁ =>
      tendsto_finsetSum S₂.powerset fun D₂ hD₂ => hterm_lim D₁ hD₁ D₂ hD₂
    have hval : ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset,
        (-1 : ℝ) ^ (D₁.card + D₂.card) * ((1 / ((d D₁ : ℝ) * α)) * (1 / ((d D₂ : ℝ) * β))) =
        kappa α * kappa β := by
      have h1 : ∀ D₁ D₂ : Finset ℕ,
          (-1 : ℝ) ^ (D₁.card + D₂.card) * ((1 / ((d D₁ : ℝ) * α)) * (1 / ((d D₂ : ℝ) * β))) =
          ((1 / α) * ((-1 : ℝ) ^ D₁.card / (d D₁ : ℝ))) * ((1 / β) * ((-1 : ℝ) ^ D₂.card / (d D₂ : ℝ))) := fun D₁ D₂ => by
        rw [pow_add]; ring
      simp_rw [h1, ← mul_sum]
      rw [← sum_mul]
      simp_rw [← mul_sum]
      rw [sum_powerset_neg_one_div_prod, sum_powerset_neg_one_div_prod]
      rfl
    rwa [hval] at hsum_lim
  -- Step 2: `|PT T (NSet α ∩ NSet β) - G T| ≤ C / T` for `T ≥ 1` via `PT_union_inter_eq_sum`!
  set C : ℝ := 4 + 4 * ((S₁.powerset.card : ℝ) * (S₂.powerset.card : ℝ))
  have hdiff_le : ∀ T : ℝ, 1 ≤ T → |PT T (NSet α ∩ NSet β) - G T| ≤ C / T := by
    intro T hT
    have hN_err := PT_union_inter_eq_sum (α := α) (β := β) (T := T) (by linarith) (by linarith) hT
      (IsRough α) (IsRough β) (fun _ h => h.1) (fun _ h => h.1)
    change |PT T (NSet α ∩ NSet β) - (1 / T) *
      ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter (IsRough β), ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α),
        max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|)| ≤ 4 / T at hN_err
    -- Inclusion-exclusion on the finite double sum!
    have hie : ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter (IsRough β), ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α),
          max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) =
        ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset, (-1 : ℝ) ^ (D₁.card + D₂.card) *
          ∑ n ∈ Icc 1 ⌊T / ((d D₂ : ℝ) * β)⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊,
            max 0 (1 - |(m : ℝ) * ((d D₁ : ℝ) * α) - (n : ℝ) * ((d D₂ : ℝ) * β)|) := by
      have hrough_ind : ∀ (γ : ℝ), 1 ≤ γ → ∀ (n : ℕ), 1 ≤ n →
          (if IsRough γ n then (1 : ℝ) else 0) =
          ∑ D ∈ (primesLE ⌊γ⌋₊).powerset.filter (fun D => d D ∣ n), (-1 : ℝ) ^ D.card := fun γ hγ n hn => by
        rw [sum_powerset_neg_one_pow_dvd (fun p hp => (mem_primesLE.mp hp).2) n]
        congr 1; apply propext
        rw [isRough_iff_coprime_primorial (by linarith) hn]
        constructor
        · intro hcop p hp hdvd
          exact (mem_primesLE.mp hp).2.not_dvd_one
            (Nat.dvd_gcd hdvd (dvd_prod_of_mem _ hp) |>.trans (by rw [hcop.gcd_eq_one]))
        · intro hnd
          exact Nat.Coprime.prod_right fun p hp => ((mem_primesLE.mp hp).2.coprime_iff_not_dvd.mpr (hnd p hp)).symm
      rw [sum_filter]
      have hinner : ∀ n ∈ Icc 1 ⌊T / β⌋₊,
          (if IsRough β n then ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α),
              max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) else 0) =
          ∑ m ∈ Icc 1 ⌊(T + 1) / α⌋₊,
            (∑ D₁ ∈ S₁.powerset.filter (fun D => d D ∣ m), (-1 : ℝ) ^ D₁.card) *
            (∑ D₂ ∈ S₂.powerset.filter (fun D => d D ∣ n), (-1 : ℝ) ^ D₂.card) *
            max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) := by
        intro n hn
        rw [sum_filter]
        have hn1 := (mem_Icc.mp hn).1
        have hbn := hrough_ind β (by linarith) n hn1
        by_cases hR : IsRough β n
        · rw [if_pos hR] at hbn ⊢
          refine sum_congr rfl fun m hm => ?_
          have ham := hrough_ind α (by linarith) m (mem_Icc.mp hm).1
          rw [← hbn, ← ham]; split_ifs <;> ring
        · rw [if_neg hR] at hbn ⊢
          symm
          refine sum_eq_zero fun m _ => by rw [← hbn]; ring
      rw [sum_congr rfl hinner]
      -- Swap sums to put `D₁, D₂` outside, then reindex `m = d₁ * m'`, `n = d₂ * n'`!
      have hswap : ∑ n ∈ Icc 1 ⌊T / β⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / α⌋₊,
            (∑ D₁ ∈ S₁.powerset.filter (fun D => d D ∣ m), (-1 : ℝ) ^ D₁.card) *
            (∑ D₂ ∈ S₂.powerset.filter (fun D => d D ∣ n), (-1 : ℝ) ^ D₂.card) *
            max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) =
          ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset, (-1 : ℝ) ^ (D₁.card + D₂.card) *
            ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter (fun n => d D₂ ∣ n),
              ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (fun m => d D₁ ∣ m),
                max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) := by
        have hstep : ∀ n m : ℕ,
            (∑ D₁ ∈ S₁.powerset.filter (fun D => d D ∣ m), (-1 : ℝ) ^ D₁.card) *
            (∑ D₂ ∈ S₂.powerset.filter (fun D => d D ∣ n), (-1 : ℝ) ^ D₂.card) *
            max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) =
            ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset,
              if d D₁ ∣ m ∧ d D₂ ∣ n then (-1 : ℝ) ^ (D₁.card + D₂.card) * max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) else 0 := by
          intro n m
          simp_rw [sum_filter, sum_mul, mul_sum, sum_mul]
          refine sum_congr rfl fun D₁ _ => sum_congr rfl fun D₂ _ => ?_
          by_cases h1 : d D₁ ∣ m <;> by_cases h2 : d D₂ ∣ n <;> simp [h1, h2, pow_add]
        simp_rw [hstep]
        rw [sum_comm]
        conv_lhs => arg 2; ext D₁; rw [sum_comm]
        rw [sum_comm]
        conv_lhs => arg 2; ext D₁; rw [sum_comm]
        refine sum_congr rfl fun D₁ _ => ?_
        conv_lhs => arg 2; ext m; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun D₂ _ => ?_
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun n _ => ?_
        rw [mul_sum, sum_filter]
        by_cases h2 : d D₂ ∣ n
        · rw [if_pos h2]; refine sum_congr rfl fun m _ => by by_cases h1 : d D₁ ∣ m <;> simp [h1, h2]
        · rw [if_neg h2]; exact sum_eq_zero fun m _ => if_neg fun h => h2 h.2
      rw [hswap]
      refine sum_congr rfl fun D₁ hD₁ => sum_congr rfl fun D₂ hD₂ => ?_
      congr 1
      have hd₁_pos : 1 ≤ d D₁ := hd_pos D₁ hD₁
      have hd₂_pos : 1 ≤ d D₂ := hd_pos₂ D₂ hD₂
      -- Reindex `n = d D₂ * n'` and `m = d D₁ * m'`
      have hbij_n : ∀ (B : ℝ) (k : ℕ), 0 ≤ B → 1 ≤ k →
          ∀ g : ℕ → ℝ, ∑ n ∈ (Icc 1 ⌊B⌋₊).filter (fun n => k ∣ n), g n =
            ∑ n' ∈ Icc 1 ⌊B / (k : ℝ)⌋₊, g (k * n') := fun B k hB hk g => by
        refine (sum_nbij (fun n' => k * n')
          (fun n' hn' => by
            rw [mem_Icc] at hn'
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩, dvd_mul_right k n'⟩
            have : (n' : ℝ) ≤ B / k := (Nat.cast_le.mpr hn'.2).trans (Nat.floor_le (by positivity))
            have hk_pos : (0 : ℝ) < k := by positivity
            have := (le_div_iff₀ hk_pos).mp this
            push_cast; linarith)
          (fun a _ b _ h => Nat.mul_left_cancel (by omega) h)
          (fun n hn => by
            rw [mem_coe, mem_filter, mem_Icc] at hn
            obtain ⟨n', rfl⟩ := hn.2
            refine ⟨n', mem_coe.mpr (mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩), rfl⟩
            have hk_pos : (0 : ℝ) < k := by positivity
            rw [le_div_iff₀ hk_pos]
            have hle : ((k * n' : ℕ) : ℝ) ≤ B := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le hB)
            push_cast at hle; linarith)
          (fun _ _ => rfl)).symm
      rw [hbij_n (T / β) (d D₂) (by positivity) hd₂_pos]
      have hdiv2 : T / β / (d D₂ : ℝ) = T / ((d D₂ : ℝ) * β) := by ring
      rw [hdiv2]
      refine sum_congr rfl fun n' _ => ?_
      rw [hbij_n ((T + 1) / α) (d D₁) (by positivity) hd₁_pos]
      have hdiv1 : (T + 1) / α / (d D₁ : ℝ) = (T + 1) / ((d D₁ : ℝ) * α) := by ring
      rw [hdiv1]
      refine sum_congr rfl fun m' _ => by push_cast; ring_nf
    -- Bound each `(D₁, D₂)` term by `4 / T` using `PT_union_inter_eq_sum`!
    have hG_err : |G T - (1 / T) * ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset, (-1 : ℝ) ^ (D₁.card + D₂.card) *
          ∑ n ∈ Icc 1 ⌊T / ((d D₂ : ℝ) * β)⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊,
            max 0 (1 - |(m : ℝ) * ((d D₁ : ℝ) * α) - (n : ℝ) * ((d D₂ : ℝ) * β)|)| ≤
        4 * ((S₁.powerset.card : ℝ) * (S₂.powerset.card : ℝ)) / T := by
      have hrew : (1 / T) * ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset, (-1 : ℝ) ^ (D₁.card + D₂.card) *
            ∑ n ∈ Icc 1 ⌊T / ((d D₂ : ℝ) * β)⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊,
              max 0 (1 - |(m : ℝ) * ((d D₁ : ℝ) * α) - (n : ℝ) * ((d D₂ : ℝ) * β)|) =
          ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset, (1 / T) * ((-1 : ℝ) ^ (D₁.card + D₂.card) *
            ∑ n ∈ Icc 1 ⌊T / ((d D₂ : ℝ) * β)⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊,
              max 0 (1 - |(m : ℝ) * ((d D₁ : ℝ) * α) - (n : ℝ) * ((d D₂ : ℝ) * β)|)) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_sum ..
      dsimp only [G]
      rw [hrew, ← sum_sub_distrib]
      calc |∑ D₁ ∈ S₁.powerset, (∑ D₂ ∈ S₂.powerset, (-1 : ℝ) ^ (D₁.card + D₂.card) *
              PT T (MSet ((d D₁ : ℝ) * α) ∩ MSet ((d D₂ : ℝ) * β)) -
            ∑ D₂ ∈ S₂.powerset, (1 / T) * ((-1 : ℝ) ^ (D₁.card + D₂.card) *
              ∑ n ∈ Icc 1 ⌊T / ((d D₂ : ℝ) * β)⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊,
                max 0 (1 - |(m : ℝ) * ((d D₁ : ℝ) * α) - (n : ℝ) * ((d D₂ : ℝ) * β)|)))|
          ≤ ∑ D₁ ∈ S₁.powerset, |∑ D₂ ∈ S₂.powerset, ((-1 : ℝ) ^ (D₁.card + D₂.card) *
              (PT T (MSet ((d D₁ : ℝ) * α) ∩ MSet ((d D₂ : ℝ) * β)) -
               (1 / T) * ∑ n ∈ Icc 1 ⌊T / ((d D₂ : ℝ) * β)⌋₊, ∑ m ∈ Icc 1 ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊,
                max 0 (1 - |(m : ℝ) * ((d D₁ : ℝ) * α) - (n : ℝ) * ((d D₂ : ℝ) * β)|)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D₁ _ => ?_)
            rw [← sum_sub_distrib]
            exact le_of_eq (congrArg abs (sum_congr rfl fun D₂ _ => by ring))
        _ ≤ ∑ D₁ ∈ S₁.powerset, ∑ D₂ ∈ S₂.powerset, (4 / T) := by
            refine sum_le_sum fun D₁ hD₁ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D₂ hD₂ => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hd₁ : (1 : ℝ) ≤ d D₁ := by exact_mod_cast hd_pos D₁ hD₁
            have hd₂ : (1 : ℝ) ≤ d D₂ := by exact_mod_cast hd_pos₂ D₂ hD₂
            have hM := PT_union_inter_eq_sum (α := (d D₁ : ℝ) * α) (β := (d D₂ : ℝ) * β) (T := T)
              (by nlinarith) (by nlinarith) hT (fun m => 1 ≤ m) (fun n => 1 ≤ n) (fun _ h => h) (fun _ h => h)
            dsimp only at hM
            have hfilt_eq : ∀ (K : ℕ) (dec : DecidablePred (fun n : ℕ => 1 ≤ n)),
                @Finset.filter ℕ (fun n => 1 ≤ n) dec (Icc 1 K) = Icc 1 K := fun K dec =>
              @Finset.filter_true_of_mem ℕ (fun n => 1 ≤ n) dec (Icc 1 K) (fun n hn => (mem_Icc.mp hn).1)
            rw [show (⋃ m ∈ {m : ℕ | 1 ≤ m}, Set.Ioo ((m : ℝ) * ((d D₁ : ℝ) * α) - 1 / 2) ((m : ℝ) * ((d D₁ : ℝ) * α) + 1 / 2)) =
                  MSet ((d D₁ : ℝ) * α) from rfl,
                show (⋃ n ∈ {n : ℕ | 1 ≤ n}, Set.Ioo ((n : ℝ) * ((d D₂ : ℝ) * β) - 1 / 2) ((n : ℝ) * ((d D₂ : ℝ) * β) + 1 / 2)) =
                  MSet ((d D₂ : ℝ) * β) from rfl,
                hfilt_eq ⌊T / ((d D₂ : ℝ) * β)⌋₊ _, hfilt_eq ⌊(T + 1) / ((d D₁ : ℝ) * α)⌋₊ _] at hM
            exact hM
        _ = 4 * ((S₁.powerset.card : ℝ) * (S₂.powerset.card : ℝ)) / T := by
            simp [sum_const, nsmul_eq_mul]; ring
    rw [hie] at hN_err
    have h1 := abs_le.mp hN_err
    have h2 := abs_le.mp hG_err
    rw [abs_le]; simp only [C, add_div]; constructor <;> linarith
  -- Conclude `PT T (NSet α ∩ NSet β) → κ(α) * κ(β)` from `G T → κ(α) * κ(β)` and `|PT - G| ≤ C / T`!
  rw [Metric.tendsto_atTop] at hG_lim ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hG_lim (ε / 2) (by linarith)
  refine ⟨max (max 1 T₀) (2 * C / ε + 1), fun T hT => ?_⟩
  have hT1 : 1 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_big : 2 * C / ε < T := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hT)
  have hC_nn : 0 ≤ C := by positivity
  have hCT : C / T < ε / 2 := by
    rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hε] at hT_big; linarith
  have h1 := abs_le.mp (hdiff_le T hT1)
  have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hT₀ T hTT₀)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Erdos143
