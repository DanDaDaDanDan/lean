import Erdos338.Defs

/-!
# Kneser's Asymptotic Addition Theorem (1953) — Supercritical AP Form

Clean-room Lean 4 formalization of Martin Kneser's proof of Statement IV from
*Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953), 459–484
(§§1–3, pp. 468–480), yielding `kneser_supercritical_ap` as required by Lemma 4 of
Chen–Yang–Zhao (`arXiv:2611.33191`).

## Architecture
1. Counting functions on `Set ℤ`, joint lower asymptotic density `jointDens`, and
   `liminf` perturbation/subsampling lemmas.
2. Elementary `e`-transformations and finite derivations `Derived` (Kneser §1, (12)–(17)).
3. Statement VII / Hilfssatz 3 (Van der Corput–Dyson inequality for `n + 1` sets, §2, pp. 474–476).
4. Statement VIII (lower density bound when `A 0` contains `k` consecutive integers, §2, pp. 476–478).
5. `setGcd`, `minDiff`, Hilfssatz 5, Hilfssatz 4, and Statement VI (§3, pp. 478–480).
6. Residue-class compression V → VI (§1, pp. 472–474), Statement IV (§1, pp. 470–471),
   and the main corollary `kneser_supercritical_ap`.
-/

namespace Erdos338

open Filter
open scoped BigOperators

namespace Kneser

/-! ### Section 1: Counting, Sumsets, and Joint Lower Asymptotic Density on `ℤ` -/

/-- Number of elements of `X ⊆ ℤ` in the closed integer interval `[a, b]`. -/
noncomputable def countIcc (X : Set ℤ) (a b : ℤ) : ℕ :=
  by classical exact ((Finset.Icc a b).filter (· ∈ X)).card

/-- Sumset of an `(n + 1)`-tuple of subsets of `ℤ`. -/
def sysSum {n : ℕ} (A : Fin (n + 1) → Set ℤ) : Set ℤ :=
  {z | ∃ f : Fin (n + 1) → ℤ, (∀ i, f i ∈ A i) ∧ ∑ i, f i = z}

/-- Lower asymptotic density `liminf_{x → ∞} |C ∩ [1, x]| / x` of `C ⊆ ℤ`. -/
noncomputable def setDens (C : Set ℤ) : ℝ :=
  liminf (fun x : ℕ ↦ (countIcc C 1 (x : ℤ) : ℝ) / (x : ℝ)) atTop

/-- Joint lower asymptotic density `liminf_{x → ∞} (1 / x) ∑_i |A_i ∩ [1, x]|`. -/
noncomputable def jointDens {n : ℕ} (A : Fin (n + 1) → Set ℤ) : ℝ :=
  liminf (fun x : ℕ ↦ (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ)) atTop

/-- `g`-periodic extension `C^{(g)} = {z ∈ ℤ | ∃ c ∈ C, g ∣ (z - c)}`. -/
def periodicHull (C : Set ℤ) (g : ℕ) : Set ℤ :=
  {z | ∃ c ∈ C, (g : ℤ) ∣ z - c}

/-- `C` and `D` eventually coincide (`C ~ D` in Kneser's notation). -/
def EvEq (C D : Set ℤ) : Prop :=
  ∃ M : ℤ, ∀ z ≥ M, z ∈ C ↔ z ∈ D

/-- `C` contains all sufficiently large integers (`C ~ ℤ`). -/
def EvAll (C : Set ℤ) : Prop :=
  ∃ M : ℤ, ∀ z ≥ M, z ∈ C

lemma countIcc_eq_zero_of_gt {X : Set ℤ} {a b : ℤ} (h : b < a) : countIcc X a b = 0 := by
  classical
  simp [countIcc, Finset.Icc_eq_empty_of_lt h]

lemma countIcc_mono_set {X Y : Set ℤ} (hXY : X ⊆ Y) (a b : ℤ) :
    countIcc X a b ≤ countIcc Y a b := by
  classical
  exact Finset.card_le_card fun z hz ↦
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hXY (Finset.mem_filter.1 hz).2⟩

lemma countIcc_mono_right {X : Set ℤ} {a b₁ b₂ : ℤ} (hb : b₁ ≤ b₂) :
    countIcc X a b₁ ≤ countIcc X a b₂ := by
  classical
  exact Finset.card_le_card fun z hz ↦ by
    rcases Finset.mem_filter.1 hz with ⟨hI, hX⟩
    rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2.trans hb⟩, hX⟩

lemma countIcc_le_length (X : Set ℤ) (a b : ℤ) :
    countIcc X a b ≤ (b + 1 - a).toNat := by
  classical
  have h1 : countIcc X a b ≤ (Finset.Icc a b).card := Finset.card_filter_le _ _
  simpa [Int.card_Icc] using h1

lemma countIcc_one_le (X : Set ℤ) (x : ℕ) : countIcc X 1 (x : ℤ) ≤ x := by
  have h := countIcc_le_length X 1 (x : ℤ)
  have hEq : ((x : ℤ) + 1 - 1).toNat = x := by omega
  omega

lemma countIcc_split {X : Set ℤ} {a c b : ℤ} (hac : a ≤ c) (hcb : c ≤ b) :
    countIcc X a b = countIcc X a (c - 1) + countIcc X c b := by
  classical
  unfold countIcc
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hX⟩
      by_cases hzc : z < c
      · exact Or.inl ⟨⟨h1, by omega⟩, hX⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hX⟩
    · rintro (⟨⟨h1, h2⟩, hX⟩ | ⟨⟨h1, h2⟩, hX⟩)
      · exact ⟨⟨h1, by omega⟩, hX⟩
      · exact ⟨⟨by omega, h2⟩, hX⟩
  · rw [Finset.disjoint_left]
    intro z h1 h2
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h1).1).2
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1).1
    omega

lemma countIcc_shift (X : Set ℤ) (a b t : ℤ) :
    countIcc {z | z - t ∈ X} a b = countIcc X (a - t) (b - t) := by
  classical
  unfold countIcc
  refine Finset.card_bij (fun z _ ↦ z - t) ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hI, hX⟩
    rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hX⟩
  · intro z₁ _ z₂ _ hEq; omega
  · intro w hw
    rcases Finset.mem_filter.1 hw with ⟨hI, hX⟩
    rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩
    refine ⟨w + t, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simpa using hX⟩,
      by omega⟩

private lemma card_le_add_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card ≤ t.card + (s \ t).card := by
  have h : s ⊆ t ∪ (s \ t) := fun x hx ↦ by
    by_cases ht : x ∈ t
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, ht⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

private lemma abs_natCast_sub_eq_natAbs (a b : ℕ) :
    |(a : ℝ) - (b : ℝ)| = (((a : ℤ) - (b : ℤ)).natAbs : ℝ) := by
  rw [← Int.cast_natCast (R := ℝ) a, ← Int.cast_natCast (R := ℝ) b, ← Int.cast_sub,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

lemma countIcc_shift_diff_le (X : Set ℤ) (a b t : ℤ) :
    ((countIcc X (a - t) (b - t) : ℤ) - (countIcc X a b : ℤ)).natAbs ≤ 2 * t.natAbs := by
  classical
  -- Both intervals lie inside `[min a (a - t), max b (b - t)]` and differ by at most `2 * |t|` points.
  let S₁ := (Finset.Icc (a - t) (b - t)).filter (· ∈ X)
  let S₂ := (Finset.Icc a b).filter (· ∈ X)
  have h1 : S₁.card ≤ S₂.card + (S₁ \ S₂).card := card_le_add_sdiff S₁ S₂
  have h2 : S₂.card ≤ S₁.card + (S₂ \ S₁).card := card_le_add_sdiff S₂ S₁
  have hs1 : (S₁ \ S₂).card ≤ 2 * t.natAbs := by
    have hsub : S₁ \ S₂ ⊆ Finset.Icc (a - t) (a - 1) ∪ Finset.Icc (b + 1) (b - t) := by
      intro z hz
      rcases Finset.mem_sdiff.1 hz with ⟨hz1, hz2⟩
      rcases Finset.mem_filter.1 hz1 with ⟨hI1, hX⟩
      rcases Finset.mem_Icc.1 hI1 with ⟨hl, hr⟩
      have hnot : ¬ (a ≤ z ∧ z ≤ b) := fun h ↦ hz2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h, hX⟩)
      by_cases hza : z < a
      · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hl, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, hr⟩)
    calc (S₁ \ S₂).card ≤ (Finset.Icc (a - t) (a - 1) ∪ Finset.Icc (b + 1) (b - t)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc (a - t) (a - 1)).card + (Finset.Icc (b + 1) (b - t)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * t.natAbs := by simp [Int.card_Icc]; omega
  have hs2 : (S₂ \ S₁).card ≤ 2 * t.natAbs := by
    have hsub : S₂ \ S₁ ⊆ Finset.Icc a (a - t - 1) ∪ Finset.Icc (b - t + 1) b := by
      intro z hz
      rcases Finset.mem_sdiff.1 hz with ⟨hz2, hz1⟩
      rcases Finset.mem_filter.1 hz2 with ⟨hI2, hX⟩
      rcases Finset.mem_Icc.1 hI2 with ⟨hl, hr⟩
      have hnot : ¬ (a - t ≤ z ∧ z ≤ b - t) := fun h ↦
        hz1 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h, hX⟩)
      by_cases hza : z < a - t
      · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hl, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, hr⟩)
    calc (S₂ \ S₁).card ≤ (Finset.Icc a (a - t - 1) ∪ Finset.Icc (b - t + 1) b).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc a (a - t - 1)).card + (Finset.Icc (b - t + 1) b).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * t.natAbs := by simp [Int.card_Icc]; omega
  change ((S₁.card : ℤ) - (S₂.card : ℤ)).natAbs ≤ 2 * t.natAbs
  omega

lemma countIcc_eq_countPos_of_nonneg (X : Set ℕ) (N : ℕ) :
    countIcc ((fun n : ℕ ↦ (n : ℤ)) '' X) 1 (N : ℤ) = countPos X N := by
  classical
  unfold countIcc countPos
  refine Finset.card_bij (fun z _ ↦ z.toNat) ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hI, ⟨n, hnX, rfl⟩⟩
    rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simpa using hnX⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hz₁).1).1
    have h2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hz₂).1).1
    omega
  · intro n hn
    rcases Finset.mem_filter.1 hn with ⟨hI, hnX⟩
    rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩
    refine ⟨(n : ℤ), Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ⟨n, hnX, rfl⟩⟩,
      by simp⟩

lemma setDens_bddBelow (C : Set ℤ) :
    IsBoundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ (countIcc C 1 (x : ℤ) : ℝ) / (x : ℝ)) :=
  ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ by positivity)⟩

lemma setDens_bddAbove (C : Set ℤ) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℕ ↦ (countIcc C 1 (x : ℤ) : ℝ) / (x : ℝ)) := by
  refine ⟨1, eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
  change (countIcc C 1 (x : ℤ) : ℝ) / (x : ℝ) ≤ 1
  rw [div_le_one (Nat.cast_pos.2 hx)]
  exact_mod_cast countIcc_one_le C x

lemma setDens_cobddBelow (C : Set ℤ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ (countIcc C 1 (x : ℤ) : ℝ) / (x : ℝ)) :=
  (setDens_bddAbove C).isCoboundedUnder_ge

lemma setDens_le_one (C : Set ℤ) : setDens C ≤ 1 := by
  refine liminf_le_of_le (setDens_bddBelow C) fun b hb ↦ ?_
  obtain ⟨x, hx1, hx2⟩ := (hb.and (eventually_ge_atTop 1)).exists
  have hle : (countIcc C 1 (x : ℤ) : ℝ) / (x : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.2 hx2)]
    exact_mod_cast countIcc_one_le C x
  exact hx1.trans hle

lemma setDens_nonneg (C : Set ℤ) : 0 ≤ setDens C :=
  le_liminf_of_le (setDens_cobddBelow C) (Eventually.of_forall fun _ ↦ by positivity)

lemma setDens_mono {C D : Set ℤ} (hCD : C ⊆ D) : setDens C ≤ setDens D := by
  refine liminf_le_liminf (Eventually.of_forall fun x ↦ ?_) (setDens_bddBelow C) (setDens_cobddBelow D)
  exact div_le_div_of_nonneg_right (by exact_mod_cast countIcc_mono_set hCD 1 x) (Nat.cast_nonneg x)

lemma jointDens_bddBelow {n : ℕ} (A : Fin (n + 1) → Set ℤ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun x : ℕ ↦ (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ)) :=
  ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ by positivity)⟩

lemma jointDens_bddAbove {n : ℕ} (A : Fin (n + 1) → Set ℤ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℕ ↦ (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ)) := by
  refine ⟨(n + 1 : ℝ), eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
  change (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ) ≤ (n + 1 : ℝ)
  rw [div_le_iff₀ (Nat.cast_pos.2 hx)]
  calc ∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)
      ≤ ∑ _i : Fin (n + 1), (x : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast countIcc_one_le (A i) x
    _ = ((n + 1 : ℕ) : ℝ) * (x : ℝ) := by simp
    _ = (n + 1 : ℝ) * (x : ℝ) := by push_cast; ring

lemma jointDens_cobddBelow {n : ℕ} (A : Fin (n + 1) → Set ℤ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun x : ℕ ↦ (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ)) :=
  (jointDens_bddAbove A).isCoboundedUnder_ge

lemma jointDens_nonneg {n : ℕ} (A : Fin (n + 1) → Set ℤ) : 0 ≤ jointDens A :=
  le_liminf_of_le (jointDens_cobddBelow A) (Eventually.of_forall fun _ ↦ by positivity)

/-- Two sequences `u, v : ℕ → ℝ` whose difference tends to `0` have the same `liminf`. -/
lemma liminf_eq_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hu_b : IsBoundedUnder (· ≥ ·) atTop u) (hu_c : IsCoboundedUnder (· ≥ ·) atTop u)
    (hv_b : IsBoundedUnder (· ≥ ·) atTop v) (hv_c : IsCoboundedUnder (· ≥ ·) atTop v)
    (hdiff : Tendsto (fun x ↦ |u x - v x|) atTop (nhds 0)) :
    liminf u atTop = liminf v atTop := by
  have hle : ∀ {a b : ℕ → ℝ}, IsBoundedUnder (· ≥ ·) atTop a → IsCoboundedUnder (· ≥ ·) atTop b →
      Tendsto (fun x ↦ |a x - b x|) atTop (nhds 0) → liminf a atTop ≤ liminf b atTop := by
    intro a b ha_b hb_c hd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ x in atTop, a x - ε ≤ b x := by
      have h1 := (Metric.tendsto_atTop.1 hd) ε hε
      obtain ⟨N, hN⟩ := h1
      refine eventually_atTop.2 ⟨N, fun x hx ↦ ?_⟩
      have h2 := hN x hx
      rw [Real.dist_eq, sub_zero, abs_abs] at h2
      have := (abs_lt.1 h2).2
      linarith
    have hshift : liminf (fun x ↦ a x - ε) atTop = liminf a atTop - ε := by
      have hae_b : IsBoundedUnder (· ≥ ·) atTop (fun x ↦ a x - ε) := by
        rcases ha_b with ⟨M, hM⟩
        rw [eventually_map] at hM
        exact ⟨M - ε, eventually_map.2 (by filter_upwards [hM] with x hx; change M - ε ≤ a x - ε; linarith)⟩
      have hae_c : IsCoboundedUnder (· ≥ ·) atTop (fun x ↦ a x - ε) := by
        rcases hb_c with ⟨M, hM⟩
        refine ⟨M, fun b' hb' ↦ ?_⟩
        rw [eventually_map] at hb'
        exact hM b' (eventually_map.2 (by filter_upwards [hb', hev] with x hx1 hx2; change b' ≤ b x; linarith))
      have ha_c : IsCoboundedUnder (· ≥ ·) atTop a := by
        rcases hb_c with ⟨M, hM⟩
        refine ⟨M + ε, fun t ht ↦ ?_⟩
        rw [eventually_map] at ht
        have htm : t - ε ≤ M := hM (t - ε) (eventually_map.2 (by filter_upwards [ht, hev] with x hx1 hx2; change t - ε ≤ b x; linarith))
        linarith
      have h1 : ∀ c : ℝ, liminf (fun x ↦ a x - ε) atTop ≤ c ↔ liminf a atTop - ε ≤ c := by
        intro c; constructor
        · intro h
          by_contra hlt; push Not at hlt
          let d := (c + (liminf a atTop - ε)) / 2
          have hd_gt : c < d := by dsimp [d]; linarith
          have hd_lt : d + ε < liminf a atTop := by dsimp [d]; linarith
          have hev_a : ∀ᶠ x in atTop, d + ε < a x := eventually_lt_of_lt_liminf hd_lt ha_b
          have hev_ae : ∀ᶠ x in atTop, d ≤ a x - ε := by
            filter_upwards [hev_a] with x hx; linarith
          have hle_d : d ≤ liminf (fun x ↦ a x - ε) atTop := le_liminf_of_le hae_c hev_ae
          linarith
        · intro h
          refine liminf_le_of_le hae_b fun b' hb' ↦ ?_
          have h2 : b' + ε ≤ liminf a atTop :=
            le_liminf_of_le ha_c (by filter_upwards [hb'] with x hx; linarith)
          linarith
      exact le_antisymm ((h1 _).2 le_rfl) ((h1 _).1 le_rfl)
    have hae_b : IsBoundedUnder (· ≥ ·) atTop (fun x ↦ a x - ε) := by
      rcases ha_b with ⟨M, hM⟩
      rw [eventually_map] at hM
      exact ⟨M - ε, eventually_map.2 (by filter_upwards [hM] with x hx; change M - ε ≤ a x - ε; linarith)⟩
    have hle1 : liminf (fun x ↦ a x - ε) atTop ≤ liminf b atTop := liminf_le_liminf hev hae_b hb_c
    linarith
  exact le_antisymm (hle hu_b hv_c hdiff)
    (hle hv_b hu_c (by simpa [abs_sub_comm] using hdiff))

lemma tendsto_const_div_nat (C : ℝ) : Tendsto (fun x : ℕ ↦ C / (x : ℝ)) atTop (nhds 0) := by
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma liminf_eq_of_O1_diff {u v : ℕ → ℝ}
    (hu_b : IsBoundedUnder (· ≥ ·) atTop u) (hu_c : IsCoboundedUnder (· ≥ ·) atTop u)
    (hv_b : IsBoundedUnder (· ≥ ·) atTop v) (hv_c : IsCoboundedUnder (· ≥ ·) atTop v)
    (K : ℝ) (hK : ∀ᶠ x : ℕ in atTop, |u x - v x| ≤ K / (x : ℝ)) :
    liminf u atTop = liminf v atTop := by
  refine liminf_eq_of_sub_tendsto_zero hu_b hu_c hv_b hv_c ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hK (tendsto_const_div_nat K)

lemma setDens_shift (C : Set ℤ) (t : ℤ) : setDens {z | z - t ∈ C} = setDens C := by
  refine liminf_eq_of_O1_diff (setDens_bddBelow _) (setDens_cobddBelow _)
    (setDens_bddBelow _) (setDens_cobddBelow _) (2 * (t.natAbs : ℝ)) ?_
  refine eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx
  rw [countIcc_shift, ← sub_div, abs_div, abs_of_pos hxpos]
  refine div_le_div_of_nonneg_right ?_ hxpos.le
  rw [abs_natCast_sub_eq_natAbs]
  exact_mod_cast countIcc_shift_diff_le C 1 (x : ℤ) t

lemma setDens_of_evEq {C D : Set ℤ} (h : EvEq C D) : setDens C = setDens D := by
  rcases h with ⟨M, hM⟩
  let B : ℕ := M.natAbs + 1
  refine liminf_eq_of_O1_diff (setDens_bddBelow C) (setDens_cobddBelow C)
    (setDens_bddBelow D) (setDens_cobddBelow D) (B : ℝ) ?_
  refine eventually_atTop.2 ⟨B + 1, fun x hx ↦ ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 (by omega)
  rw [← sub_div, abs_div, abs_of_pos hxpos]
  refine div_le_div_of_nonneg_right ?_ hxpos.le
  have hB1 : (1 : ℤ) ≤ (B : ℤ) := by omega
  have hBx : (B : ℤ) ≤ (x : ℤ) := by omega
  rw [countIcc_split hB1 hBx, countIcc_split hB1 hBx]
  have htail : countIcc C (B : ℤ) (x : ℤ) = countIcc D (B : ℤ) (x : ℤ) := by
    classical
    unfold countIcc
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine and_congr_right fun hI ↦ hM z (by omega)
  rw [htail]
  have hc1 : countIcc C 1 ((B : ℤ) - 1) ≤ B := by
    have := countIcc_le_length C 1 ((B : ℤ) - 1); omega
  have hd1 : countIcc D 1 ((B : ℤ) - 1) ≤ B := by
    have := countIcc_le_length D 1 ((B : ℤ) - 1); omega
  push_cast
  rw [abs_le]
  have hc1R : (countIcc C 1 ((B : ℤ) - 1) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hc1
  have hd1R : (countIcc D 1 ((B : ℤ) - 1) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hd1
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (countIcc C 1 ((B : ℤ) - 1)),
    Nat.cast_nonneg (α := ℝ) (countIcc D 1 ((B : ℤ) - 1))]

/-- Clean subsequence `liminf` inequality: `liminf u ≤ liminf (u ∘ g)` when `g → ∞`. -/
lemma liminf_le_liminf_comp {u : ℕ → ℝ} {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop)
    (hu_b : IsBoundedUnder (· ≥ ·) atTop u)
    (hgc : IsCoboundedUnder (· ≥ ·) atTop (u ∘ g)) :
    liminf u atTop ≤ liminf (u ∘ g) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hev := eventually_lt_of_lt_liminf hc hu_b
  have hevg : ∀ᶠ x in atTop, c ≤ (u ∘ g) x := by
    filter_upwards [hg.eventually hev] with x hx
    exact hx.le
  exact le_liminf_of_le hgc hevg

/-- Subsampling a monotone counting function `f : ℕ → ℝ` (with `0 ≤ f x ≤ C * x`) along
multiples of `m ≥ 1` preserves `liminf (f x / x)`. -/
lemma liminf_div_mul_eq {f : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hmono : Monotone f) (hnn : ∀ x, 0 ≤ f x) (hC : ∃ C : ℝ, ∀ x, f x ≤ C * (x : ℝ)) :
    liminf (fun x : ℕ ↦ f (m * x) / ((m * x : ℕ) : ℝ)) atTop =
      liminf (fun x : ℕ ↦ f x / (x : ℝ)) atTop := by
  obtain ⟨C, hCf⟩ := hC
  have hb1 : IsBoundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ f x / (x : ℝ)) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun x ↦ div_nonneg (hnn x) (Nat.cast_nonneg x))⟩
  have hc1 : IsCoboundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ f x / (x : ℝ)) := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨max C 0, eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
    change f x / (x : ℝ) ≤ max C 0
    rw [div_le_iff₀ (Nat.cast_pos.2 hx)]
    exact (hCf x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg x))
  have hb2 : IsBoundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ f (m * x) / ((m * x : ℕ) : ℝ)) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun x ↦ div_nonneg (hnn _) (Nat.cast_nonneg _))⟩
  have hc2 : IsCoboundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ f (m * x) / ((m * x : ℕ) : ℝ)) := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨max C 0, eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
    change f (m * x) / ((m * x : ℕ) : ℝ) ≤ max C 0
    have hmx : 0 < m * x := Nat.mul_pos hm hx
    rw [div_le_iff₀ (Nat.cast_pos.2 hmx)]
    exact (hCf _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  apply le_antisymm
  · -- `liminf (f (m*x)/(m*x)) ≤ liminf (f x / x)`? Actually the reverse is trivial (`≥`),
    -- and this direction uses `m * q ≤ y < m * (q + 1)`.
    by_contra hgt; push Not at hgt
    let L := (liminf (fun x : ℕ ↦ f x / (x : ℝ)) atTop +
        liminf (fun x : ℕ ↦ f (m * x) / ((m * x : ℕ) : ℝ)) atTop) / 2
    have hL_lt : L < liminf (fun x : ℕ ↦ f (m * x) / ((m * x : ℕ) : ℝ)) atTop := by dsimp [L]; linarith
    have hL_gt : liminf (fun x : ℕ ↦ f x / (x : ℝ)) atTop < L := by dsimp [L]; linarith
    have hL_pos : 0 < L := by
      have h0 : 0 ≤ liminf (fun x : ℕ ↦ f x / (x : ℝ)) atTop :=
        le_liminf_of_le hc1 (Eventually.of_forall fun x ↦ div_nonneg (hnn x) (Nat.cast_nonneg x))
      dsimp [L]; linarith
    let L' := (liminf (fun x : ℕ ↦ f x / (x : ℝ)) atTop + L) / 2
    have hL'_lt : L' < L := by dsimp [L']; linarith
    have hL'_gt : liminf (fun x : ℕ ↦ f x / (x : ℝ)) atTop < L' := by dsimp [L']; linarith
    obtain ⟨Q, hQ⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hL_lt hb2)
    -- Pick `N` large enough so `L * (q / (q + 1)) > L'` for `q ≥ N`
    have hratio : Tendsto (fun q : ℕ ↦ L * ((q : ℝ) / ((q + 1 : ℕ) : ℝ))) atTop (nhds L) := by
      have h1 : Tendsto (fun q : ℕ ↦ (q : ℝ) / ((q + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        have h2 : Tendsto (fun q : ℕ ↦ 1 - 1 / ((q + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        rw [sub_zero] at h2
        refine h2.congr' (eventually_atTop.2 ⟨1, fun q _ ↦ ?_⟩)
        have hpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      simpa using h1.const_mul L
    obtain ⟨Q₂, hQ₂⟩ := eventually_atTop.1 (hratio.eventually (Ioi_mem_nhds hL'_lt))
    have hev_all : ∀ᶠ y : ℕ in atTop, L' ≤ f y / (y : ℝ) := by
      refine eventually_atTop.2 ⟨m * (max Q Q₂ + 1), fun y hy ↦ ?_⟩
      let q := y / m
      have hqQ : Q ≤ q := by
        have : m * Q ≤ y := (Nat.mul_le_mul_left m (le_trans (le_max_left Q Q₂) (by omega))).trans hy
        exact (Nat.le_div_iff_mul_le hm).2 (by simpa [mul_comm] using this)
      have hqQ2 : Q₂ ≤ q := by
        have : m * Q₂ ≤ y := (Nat.mul_le_mul_left m (le_trans (le_max_right Q Q₂) (by omega))).trans hy
        exact (Nat.le_div_iff_mul_le hm).2 (by simpa [mul_comm] using this)
      have hqpos : 1 ≤ q := by
        have : m * 1 ≤ y := (Nat.mul_le_mul_left m (by omega)).trans hy
        exact (Nat.le_div_iff_mul_le hm).2 (by simpa [mul_comm] using this)
      have hmq_le : m * q ≤ y := Nat.mul_div_le y m
      have hy_lt : y ≤ m * (q + 1) := by
        have h1 : y < q * m + m := Nat.lt_div_mul_add (a := y) hm
        have h2 : m * (q + 1) = q * m + m := by ring
        omega
      have hfq : L * ((m * q : ℕ) : ℝ) ≤ f (m * q) := by
        have := (hQ q hqQ).le
        have hpos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hm hqpos)
        exact (le_div_iff₀ hpos).1 this
      have hfy : L * ((m * q : ℕ) : ℝ) ≤ f y := hfq.trans (hmono hmq_le)
      have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (Nat.mul_pos hm hqpos) hmq_le)
      have hdiv : L * ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) ≤ f y / (y : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
        have hq1pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
        have hy_leR : (y : ℝ) ≤ (m : ℝ) * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hy_lt
        have hstep1 : L * ((m * q : ℕ) : ℝ) / (y : ℝ) ≤ f y / (y : ℝ) :=
          div_le_div_of_nonneg_right hfy hypos.le
        have hstep2 : L * ((q : ℝ) / ((q + 1 : ℕ) : ℝ)) ≤ L * ((m * q : ℕ) : ℝ) / (y : ℝ) := by
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
          rw [div_le_div_iff₀ hq1pos hypos]
          push_cast at hy_leR ⊢; nlinarith
        exact hstep2.trans hstep1
      exact (hQ₂ q hqQ2).le.trans hdiv
    have := le_liminf_of_le hc1 hev_all
    linarith
  · -- Trivial direction: subsequence has `liminf ≥` original `liminf`.
    have hcomp : Tendsto (fun x : ℕ ↦ m * x) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ le_trans ha (Nat.le_mul_of_pos_left a hm)⟩
    exact liminf_le_liminf_comp hcomp hb1 hc2

/-! ### Section 2: Elementary `e`-Transformations and Derivations -/

/-- Single-step `e`-transformation on index `k : Fin n` (i.e. `A (k.succ)`) with `e ∈ A 0`:
replaces `A 0` by `A 0 ∪ (A k.succ + e)` and `A k.succ` by `A k.succ ∩ (A 0 - e)`. -/
def eStep {n : ℕ} (A : Fin (n + 1) → Set ℤ) (k : Fin n) (e : ℤ) : Fin (n + 1) → Set ℤ :=
  fun i ↦
    if i = 0 then A 0 ∪ {z | z - e ∈ A k.succ}
    else if i = k.succ then A k.succ ∩ {z | z + e ∈ A 0}
    else A i

/-- Single-step valid `e`-transformation relation (requires `e ∈ A 0`). -/
def EStepRel {n : ℕ} (A A' : Fin (n + 1) → Set ℤ) : Prop :=
  ∃ (k : Fin n) (e : ℤ), e ∈ A 0 ∧ A' = eStep A k e

/-- Finite sequence of `e`-transformations (`Derived A A'`). -/
def Derived {n : ℕ} (A A' : Fin (n + 1) → Set ℤ) : Prop :=
  Relation.ReflTransGen EStepRel A A'

lemma derived_refl {n : ℕ} (A : Fin (n + 1) → Set ℤ) : Derived A A :=
  Relation.ReflTransGen.refl

lemma derived_trans {n : ℕ} {A B C : Fin (n + 1) → Set ℤ}
    (h1 : Derived A B) (h2 : Derived B C) : Derived A C :=
  Relation.ReflTransGen.trans h1 h2

lemma derived_single {n : ℕ} {A : Fin (n + 1) → Set ℤ} (k : Fin n) {e : ℤ} (he : e ∈ A 0) :
    Derived A (eStep A k e) :=
  Relation.ReflTransGen.single ⟨k, e, he, rfl⟩

lemma eStep_sysSum_subset {n : ℕ} (A : Fin (n + 1) → Set ℤ) (k : Fin n) (e : ℤ) :
    sysSum (eStep A k e) ⊆ sysSum A := by
  classical
  rintro z ⟨f, hf, rfl⟩
  have hf0 : f 0 ∈ A 0 ∨ f 0 - e ∈ A k.succ := by
    simpa [eStep] using hf 0
  have hfk : f k.succ ∈ A k.succ ∧ f k.succ + e ∈ A 0 := by
    simpa [eStep, Fin.succ_ne_zero] using hf k.succ
  rcases hf0 with h0 | h0
  · refine ⟨f, fun i ↦ ?_, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; exact h0
    · by_cases hik : i = k.succ
      · subst hik; exact hfk.1
      · simpa [eStep, hi0, hik] using hf i
  · -- Swap: `f 0 = b + e` (`b = f 0 - e ∈ A k.succ`) and `f k.succ + e ∈ A 0`!
    let f' : Fin (n + 1) → ℤ := Function.update (Function.update f 0 (f k.succ + e)) k.succ (f 0 - e)
    refine ⟨f', fun i ↦ ?_, ?_⟩
    · by_cases hik : i = k.succ
      · subst hik; simpa [f'] using h0
      · by_cases hi0 : i = 0
        · subst hi0; simp [f', hik, hfk.2]
        · have hfi := hf i
          simp only [eStep, hi0, hik, ↓reduceIte] at hfi
          simpa [f', hik, hi0] using hfi
    · -- Sum of `f'` equals sum of `f`: only indices `0` and `k.succ` changed, and their sum is unchanged!
      have h0ne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      have hsum : ∑ i : Fin (n + 1), f' i =
          f' 0 + f' k.succ + ∑ i ∈ (Finset.univ.erase 0).erase k.succ, f' i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        have hkmem : k.succ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.2 ⟨h0ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hkmem, add_assoc]
      have hsumf : ∑ i : Fin (n + 1), f i =
          f 0 + f k.succ + ∑ i ∈ (Finset.univ.erase 0).erase k.succ, f i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        have hkmem : k.succ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
          Finset.mem_erase.2 ⟨h0ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hkmem, add_assoc]
      have hrest : ∑ i ∈ (Finset.univ.erase 0).erase k.succ, f' i =
          ∑ i ∈ (Finset.univ.erase 0).erase k.succ, f i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k.succ := (Finset.mem_erase.1 hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        simp [f', hik, hi0]
      rw [hsum, hsumf, hrest]
      simp [f', h0ne]
      ring

lemma derived_sysSum_subset {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A') :
    sysSum A' ⊆ sysSum A := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨k, e, _, rfl⟩
    exact (eStep_sysSum_subset _ k e).trans ih

lemma derived_zero_subset {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A') :
    A 0 ⊆ A' 0 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨k, e, _, rfl⟩
    exact ih.trans (by intro z hz; simp [eStep, hz])

lemma derived_succ_subset {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A') (k : Fin n) :
    A' k.succ ⊆ A k.succ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨j, e, _, rfl⟩
    refine Set.Subset.trans (fun z hz ↦ ?_) ih
    by_cases hkj : k = j
    · subst hkj
      simp only [eStep, Fin.succ_ne_zero, ↓reduceIte, Set.mem_inter_iff] at hz
      exact hz.1
    · have hne : k.succ ≠ j.succ := fun hEq ↦ hkj (Fin.succ_inj.1 hEq)
      simpa [eStep, Fin.succ_ne_zero, hne] using hz

lemma derived_succ_zero_mem {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A')
    (h0 : ∀ k : Fin n, (0 : ℤ) ∈ A k.succ) (k : Fin n) : (0 : ℤ) ∈ A' k.succ := by
  induction h with
  | refl => exact h0 k
  | tail _ hstep ih =>
    rcases hstep with ⟨j, e, he, rfl⟩
    by_cases hkj : k = j
    · subst hkj
      simp only [eStep, Fin.succ_ne_zero, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, zero_add]
      exact ⟨ih, he⟩
    · have hne : k.succ ≠ j.succ := fun hEq ↦ hkj (Fin.succ_inj.1 hEq)
      simpa [eStep, Fin.succ_ne_zero, hne] using ih

lemma derived_zero_mem {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A')
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i) (i : Fin (n + 1)) : (0 : ℤ) ∈ A' i := by
  refine Fin.cases ?_ ?_ i
  · exact derived_zero_subset h (h0 0)
  · exact derived_succ_zero_mem h (fun k ↦ h0 k.succ)

lemma derived_nonneg {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A')
    (hnn : ∀ i, ∀ z ∈ A i, (0 : ℤ) ≤ z) (i : Fin (n + 1)) : ∀ z ∈ A' i, (0 : ℤ) ≤ z := by
  induction h generalizing i with
  | refl => exact hnn i
  | tail _ hstep ih =>
    rcases hstep with ⟨k, e, he, rfl⟩
    intro z hz
    have henn : 0 ≤ e := ih 0 e he
    by_cases hi0 : i = 0
    · subst hi0
      simp only [eStep, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq] at hz
      rcases hz with h1 | h2
      · exact ih 0 z h1
      · have := ih k.succ (z - e) h2; omega
    · by_cases hik : i = k.succ
      · subst hik
        simp only [eStep, hi0, ↓reduceIte, Set.mem_inter_iff] at hz
        exact ih k.succ z hz.1
      · simp only [eStep, hi0, hik, ↓reduceIte] at hz
        exact ih i z hz

/-- Equation (12) of Kneser (1953): exact pointwise counting conservation for `eStep`. -/
lemma eStep_countIcc_eq {n : ℕ} (A : Fin (n + 1) → Set ℤ) (k : Fin n) (e x y : ℤ) :
    countIcc (eStep A k e 0) x y + countIcc (eStep A k e k.succ) (x - e) (y - e) =
      countIcc (A 0) x y + countIcc (A k.succ) (x - e) (y - e) := by
  classical
  have h1 : countIcc (eStep A k e k.succ) (x - e) (y - e) =
      countIcc {z | z - e ∈ eStep A k e k.succ} x y := (countIcc_shift _ x y e).symm
  have h2 : countIcc (A k.succ) (x - e) (y - e) =
      countIcc {z | z - e ∈ A k.succ} x y := (countIcc_shift _ x y e).symm
  rw [h1, h2]
  unfold countIcc
  have hleft : (Finset.Icc x y).filter (· ∈ eStep A k e 0) =
      (Finset.Icc x y).filter (· ∈ A 0) ∪ (Finset.Icc x y).filter (· ∈ {z | z - e ∈ A k.succ}) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, eStep, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hright : (Finset.Icc x y).filter (· ∈ {z | z - e ∈ eStep A k e k.succ}) =
      (Finset.Icc x y).filter (· ∈ A 0) ∩ (Finset.Icc x y).filter (· ∈ {z | z - e ∈ A k.succ}) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_inter, Set.mem_ofPred_eq, eStep, Fin.succ_ne_zero,
      ↓reduceIte, Set.mem_inter_iff, sub_add_cancel]
    tauto
  rw [hleft, hright, Finset.card_union_add_card_inter]

lemma eStep_jointDens_eq {n : ℕ} (A : Fin (n + 1) → Set ℤ) (k : Fin n) (e : ℤ) :
    jointDens (eStep A k e) = jointDens A := by
  refine liminf_eq_of_O1_diff (jointDens_bddBelow _) (jointDens_cobddBelow _)
    (jointDens_bddBelow _) (jointDens_cobddBelow _) (4 * (e.natAbs : ℝ)) ?_
  refine eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx
  rw [← sub_div, abs_div, abs_of_pos hxpos]
  refine div_le_div_of_nonneg_right ?_ hxpos.le
  -- Cancel all indices other than `0` and `k.succ`.
  have hdiff_sum :
      (∑ i : Fin (n + 1), (countIcc (eStep A k e i) 1 (x : ℤ) : ℝ)) -
      (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) =
      ((countIcc (eStep A k e 0) 1 (x : ℤ) : ℝ) + (countIcc (eStep A k e k.succ) 1 (x : ℤ) : ℝ)) -
      ((countIcc (A 0) 1 (x : ℤ) : ℝ) + (countIcc (A k.succ) 1 (x : ℤ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have h0ne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have hkmem : k.succ ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
      Finset.mem_erase.2 ⟨h0ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hkmem]
    have hrest : ∑ i ∈ (Finset.univ.erase 0).erase k.succ,
        ((countIcc (eStep A k e i) 1 (x : ℤ) : ℝ) - (countIcc (A i) 1 (x : ℤ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k.succ := (Finset.mem_erase.1 hi).1
      have hi0 : i ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      simp [eStep, hi0, hik]
    rw [hrest, add_zero]; ring
  rw [hdiff_sum]
  have h12 := eStep_countIcc_eq A k e 1 (x : ℤ)
  have h12R : (countIcc (eStep A k e 0) 1 (x : ℤ) : ℝ) +
      (countIcc (eStep A k e k.succ) (1 - e) ((x : ℤ) - e) : ℝ) =
      (countIcc (A 0) 1 (x : ℤ) : ℝ) + (countIcc (A k.succ) (1 - e) ((x : ℤ) - e) : ℝ) := by
    exact_mod_cast h12
  have hrewrite :
      ((countIcc (eStep A k e 0) 1 (x : ℤ) : ℝ) + (countIcc (eStep A k e k.succ) 1 (x : ℤ) : ℝ)) -
      ((countIcc (A 0) 1 (x : ℤ) : ℝ) + (countIcc (A k.succ) 1 (x : ℤ) : ℝ)) =
      ((countIcc (A k.succ) (1 - e) ((x : ℤ) - e) : ℝ) - (countIcc (A k.succ) 1 (x : ℤ) : ℝ)) -
      ((countIcc (eStep A k e k.succ) (1 - e) ((x : ℤ) - e) : ℝ) -
        (countIcc (eStep A k e k.succ) 1 (x : ℤ) : ℝ)) := by linarith
  rw [hrewrite]
  have ha := countIcc_shift_diff_le (A k.succ) 1 (x : ℤ) e
  have hb := countIcc_shift_diff_le (eStep A k e k.succ) 1 (x : ℤ) e
  have haR : |(countIcc (A k.succ) (1 - e) ((x : ℤ) - e) : ℝ) - (countIcc (A k.succ) 1 (x : ℤ) : ℝ)| ≤
      2 * (e.natAbs : ℝ) := by
    rw [abs_natCast_sub_eq_natAbs]; exact_mod_cast ha
  have hbR : |(countIcc (eStep A k e k.succ) (1 - e) ((x : ℤ) - e) : ℝ) -
      (countIcc (eStep A k e k.succ) 1 (x : ℤ) : ℝ)| ≤ 2 * (e.natAbs : ℝ) := by
    rw [abs_natCast_sub_eq_natAbs]; exact_mod_cast hb
  calc |((countIcc (A k.succ) (1 - e) ((x : ℤ) - e) : ℝ) - (countIcc (A k.succ) 1 (x : ℤ) : ℝ)) -
          ((countIcc (eStep A k e k.succ) (1 - e) ((x : ℤ) - e) : ℝ) -
            (countIcc (eStep A k e k.succ) 1 (x : ℤ) : ℝ))|
      ≤ |(countIcc (A k.succ) (1 - e) ((x : ℤ) - e) : ℝ) - (countIcc (A k.succ) 1 (x : ℤ) : ℝ)| +
        |(countIcc (eStep A k e k.succ) (1 - e) ((x : ℤ) - e) : ℝ) -
          (countIcc (eStep A k e k.succ) 1 (x : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ 2 * (e.natAbs : ℝ) + 2 * (e.natAbs : ℝ) := add_le_add haR hbR
    _ = 4 * (e.natAbs : ℝ) := by ring

lemma derived_jointDens_eq {n : ℕ} {A A' : Fin (n + 1) → Set ℤ} (h : Derived A A') :
    jointDens A' = jointDens A := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨k, e, _, rfl⟩
    rw [eStep_jointDens_eq, ih]

/-- Equation (17) of Kneser (1953): for any finite `E ⊆ A 0`, there is a derived system `A'`
such that `(⋃ k, A' k.succ) + E ⊆ A' 0`. -/
lemma derived_absorb_finset {n : ℕ} (A : Fin (n + 1) → Set ℤ) (E : Finset ℤ)
    (hE : ∀ e ∈ E, e ∈ A 0) :
    ∃ A', Derived A A' ∧ ∀ (k : Fin n), ∀ a ∈ A' k.succ, ∀ e ∈ E, a + e ∈ A' 0 := by
  classical
  -- First prove for a single index `k` by induction on `E`.
  have hsingle : ∀ (B : Fin (n + 1) → Set ℤ) (k : Fin n) (F : Finset ℤ),
      (∀ e ∈ F, e ∈ B 0) →
      ∃ B', Derived B B' ∧ ∀ a ∈ B' k.succ, ∀ e ∈ F, a + e ∈ B' 0 := by
    intro B k F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨B, derived_refl B, by simp⟩
    | @insert e₀ F' he₀ ih =>
      intro hF
      obtain ⟨B₁, hB₁, hB₁abs⟩ := ih fun e he ↦ hF e (Finset.mem_insert_of_mem he)
      have he₀_mem : e₀ ∈ B₁ 0 := derived_zero_subset hB₁ (hF e₀ (Finset.mem_insert_self _ _))
      let B₂ := eStep B₁ k e₀
      refine ⟨B₂, derived_trans hB₁ (derived_single k he₀_mem), fun a ha e he ↦ ?_⟩
      have ha₁ : a ∈ B₁ k.succ := derived_succ_subset (derived_single k he₀_mem) k ha
      rcases Finset.mem_insert.1 he with rfl | he'
      · simp only [B₂, eStep, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq, add_sub_cancel_right]
        exact Or.inr ha₁
      · exact derived_zero_subset (derived_single k he₀_mem) (hB₁abs a ha₁ e he')
  -- Now iterate over `t = 0, 1, ..., n` covering `k.1 < t`.
  suffices hpref : ∀ t ≤ n, ∃ A', Derived A A' ∧
      ∀ (k : Fin n), k.1 < t → ∀ a ∈ A' k.succ, ∀ e ∈ E, a + e ∈ A' 0 by
    obtain ⟨A', hD, hAbs⟩ := hpref n le_rfl
    exact ⟨A', hD, fun k ↦ hAbs k k.2⟩
  intro t ht
  induction t with
  | zero => exact ⟨A, derived_refl A, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨A₁, hD₁, hAbs₁⟩ := ih (Nat.le_of_succ_le ht)
    let k0 : Fin n := ⟨t, ht⟩
    obtain ⟨A₂, hD₂, hAbs₂⟩ := hsingle A₁ k0 E fun e he ↦ derived_zero_subset hD₁ (hE e he)
    refine ⟨A₂, derived_trans hD₁ hD₂, fun k hk a ha e he ↦ ?_⟩
    by_cases hkk : k = k0
    · subst hkk; exact hAbs₂ a ha e he
    · have hkt : k.1 < t := by
        have : k.1 ≠ t := fun h ↦ hkk (Fin.ext h)
        omega
      exact derived_zero_subset hD₂ (hAbs₁ k hkt a (derived_succ_subset hD₂ k ha) e he)

/-! ### Section 3: Statement VII / Hilfssatz 3 (Kneser 1953 §2, pp. 474–476) -/

/-- **Hilfssatz 3 of Kneser (1953)**: inductive invariant yielding Van der Corput–Dyson (VII). -/
lemma kneser_hilfssatz3 {n : ℕ} (A : Fin (n + 1) → Set ℤ)
    (hnn : ∀ i, ∀ z ∈ A i, (0 : ℤ) ≤ z)
    (h0s : ∀ k : Fin n, (0 : ℤ) ∈ A k.succ)
    (α : ℝ)
    (hsum : ∀ x : ℕ, (countIcc (A 0) 0 (x : ℤ) : ℝ) +
        ∑ j : Fin n, (countIcc (A j.succ) 1 (x : ℤ) : ℝ) ≥ α * ((x : ℝ) + 1)) :
    ∀ (k l : ℕ), l ≤ n →
      ∃ A', Derived A A' ∧
        (∀ x : ℕ, (countIcc (A' 0) 0 (x : ℤ) : ℝ) +
          ∑ j : Fin n,
            (if j.1 < l then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
             else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) ≥ α * ((x : ℝ) + 1)) ∧
        (∀ j : Fin n, ∀ a ∈ A' j.succ, ∀ b ∈ A' 0,
          0 ≤ b → (if j.1 < l then b ≤ (k : ℤ) else b ≤ (k : ℤ) - 1) → a + b ∈ A' 0) := by
  -- Induct on `m = k * (n + 1) + l`!
  suffices hmain : ∀ m : ℕ,
      let k := m / (n + 1)
      let l := m % (n + 1)
      ∃ A', Derived A A' ∧
        (∀ x : ℕ, (countIcc (A' 0) 0 (x : ℤ) : ℝ) +
          ∑ j : Fin n,
            (if j.1 < l then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
             else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) ≥ α * ((x : ℝ) + 1)) ∧
        (∀ j : Fin n, ∀ a ∈ A' j.succ, ∀ b ∈ A' 0,
          0 ≤ b → (if j.1 < l then b ≤ (k : ℤ) else b ≤ (k : ℤ) - 1) → a + b ∈ A' 0) by
    intro k l hl
    have hlt : l < n + 1 := Nat.lt_succ_of_le hl
    have hdiv : (k * (n + 1) + l) / (n + 1) = k := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (k * (n + 1) + l) % (n + 1) = l := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simpa [hdiv, hmod] using hmain (k * (n + 1) + l)
  intro m
  induction m with
  | zero =>
    refine ⟨A, derived_refl A, ?_, ?_⟩
    · intro x
      simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.cast_zero, sub_zero]
      exact hsum x
    · intro j a _ b _ hb0 hble
      simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte] at hble
      omega
  | succ m ih =>
    -- Split whether `l_new = (m + 1) % (n + 1)` is `0` or `l' + 1`.
    set k := (m + 1) / (n + 1)
    set l := (m + 1) % (n + 1)
    have hdivmod : k * (n + 1) + l = m + 1 := by
      dsimp [k, l]; rw [mul_comm]; exact Nat.div_add_mod (m + 1) (n + 1)
    have hl_lt : l < n + 1 := Nat.mod_lt (m + 1) (Nat.succ_pos n)
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    by_cases hl0 : l = 0
    · -- Transition `(k - 1, n) → (k, 0)`: literally the same assertions!
      have hkpos : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0' : k = 0 := by omega
        rw [hk0', hl0] at hdivmod; omega
      have hkm : m = (k - 1) * (n + 1) + n := by
        have h1 : k * (n + 1) = (k - 1) * (n + 1) + (n + 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1]
          rw [add_mul, one_mul]
        rw [hl0, add_zero] at hdivmod
        linarith
      have hm_div : m / (n + 1) = k - 1 := by
        rw [hkm, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n),
          Nat.div_eq_of_lt (Nat.lt_succ_self n), add_zero]
      have hm_mod : m % (n + 1) = n := by
        rw [hkm, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      obtain ⟨A', hD', h24', h25'⟩ := ih
      rw [hm_div, hm_mod] at h24' h25'
      refine ⟨A', hD', ?_, ?_⟩
      · intro x
        have h := h24' x
        have hsub : ((x : ℤ) - ((k - 1 : ℕ) : ℤ) - 1) = (x : ℤ) - (k : ℤ) := by omega
        have hsum_eq : ∑ j : Fin n,
            (if j.1 < l then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
             else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) =
            ∑ j : Fin n,
            (if j.1 < n then (countIcc (A' j.succ) 1 ((x : ℤ) - ((k - 1 : ℕ) : ℤ) - 1) : ℝ)
             else (countIcc (A' j.succ) 1 ((x : ℤ) - ((k - 1 : ℕ) : ℤ)) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hl0, Nat.not_lt_zero, ↓reduceIte, j.2, hsub]
        linarith
      · intro j a ha b hb hb0 hble
        simp only [hl0, Nat.not_lt_zero, ↓reduceIte] at hble
        exact h25' j a ha b hb hb0 (by simp only [j.2, ↓reduceIte]; omega)
    · -- Transition `(k, l - 1) → (k, l)` with `1 ≤ l ≤ n`.
      have hl1 : 1 ≤ l := by omega
      have hln : l ≤ n := by omega
      have hkm : m = k * (n + 1) + (l - 1) := by omega
      have hm_div : m / (n + 1) = k := by
        rw [hkm, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n),
          Nat.div_eq_of_lt (by omega : l - 1 < n + 1), add_zero]
      have hm_mod : m % (n + 1) = l - 1 := by
        rw [hkm, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : l - 1 < n + 1)]
      obtain ⟨A'', hD'', h24'', h25''⟩ := ih
      rw [hm_div, hm_mod] at h24'' h25''
      let jl : Fin n := ⟨l - 1, by omega⟩
      -- Construct `A'` with (25) and (26) by splitting on `(k : ℤ) ∈ A'' 0`.
      have hex_A' : ∃ A', Derived A A' ∧
          (∀ x : ℕ, (countIcc (A' 0) 0 (x : ℤ) : ℝ) +
            ∑ j : Fin n,
              (if j.1 < l - 1 then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
               else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) ≥ α * ((x : ℝ) + 1)) ∧
          (∀ j : Fin n, ∀ a ∈ A' j.succ, ∀ b ∈ A' 0,
            0 ≤ b → (if j.1 < l then b ≤ (k : ℤ) else b ≤ (k : ℤ) - 1) → a + b ∈ A' 0) := by
        by_cases hkmem : (k : ℤ) ∈ A'' 0
        · -- Case (b): apply `eStep` with `e = k` to `(A'' 0, A'' jl.succ)`!
          let A' := eStep A'' jl (k : ℤ)
          have hD' : Derived A A' := derived_trans hD'' (derived_single jl hkmem)
          have hA''_nn : ∀ i, ∀ z ∈ A'' i, (0 : ℤ) ≤ z := derived_nonneg hD'' hnn
          have hA'_nn : ∀ i, ∀ z ∈ A' i, (0 : ℤ) ≤ z := derived_nonneg hD' hnn
          have hA'_0_eq : ∀ b : ℤ, b ≤ (k : ℤ) → (b ∈ A' 0 ↔ b ∈ A'' 0) := by
            intro b hbk
            simp only [A', eStep, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (h1 | h2)
              · exact h1
              · have := hA''_nn jl.succ (b - k) h2
                have hbEq : b = (k : ℤ) := by omega
                rwa [hbEq]
            · exact Or.inl
          refine ⟨A', hD', ?_, ?_⟩
          · -- Verify (26) via equation (12)!
            intro x
            have h24x := h24'' x
            -- Compare the sums at `j = jl` and `0` using `eStep_countIcc_eq`!
            have hpair : (countIcc (A' 0) 0 (x : ℤ) : ℝ) +
                (countIcc (A' jl.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ) =
                (countIcc (A'' 0) 0 (x : ℤ) : ℝ) +
                (countIcc (A'' jl.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ) := by
              have hnat : countIcc (A' 0) 0 (x : ℤ) + countIcc (A' jl.succ) 1 ((x : ℤ) - (k : ℤ)) =
                  countIcc (A'' 0) 0 (x : ℤ) + countIcc (A'' jl.succ) 1 ((x : ℤ) - (k : ℤ)) := by
                by_cases hxk : (x : ℤ) < (k : ℤ)
                · rw [countIcc_eq_zero_of_gt (a := 1) (b := (x : ℤ) - (k : ℤ)) (by omega),
                    countIcc_eq_zero_of_gt (a := 1) (b := (x : ℤ) - (k : ℤ)) (by omega),
                    add_zero, add_zero]
                  classical
                  unfold countIcc; congr 1; ext z
                  simp only [Finset.mem_filter, Finset.mem_Icc]
                  exact and_congr_right fun hI ↦ hA'_0_eq z (by omega)
                · have h12 := eStep_countIcc_eq A'' jl (k : ℤ) 0 (x : ℤ)
                  have hsplit' : countIcc (A' jl.succ) (0 - (k : ℤ)) ((x : ℤ) - (k : ℤ)) =
                      1 + countIcc (A' jl.succ) 1 ((x : ℤ) - (k : ℤ)) := by
                    have h0in : (0 : ℤ) ∈ A' jl.succ := derived_succ_zero_mem hD' h0s jl
                    have hneg : countIcc (A' jl.succ) (-(k : ℤ)) 0 = 1 := by
                      classical
                      unfold countIcc
                      have hEq : (Finset.Icc (-(k : ℤ)) 0).filter (· ∈ A' jl.succ) = {0} := by
                        ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
                        constructor
                        · rintro ⟨⟨_, h2⟩, hz⟩; have := hA'_nn jl.succ z hz; omega
                        · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, h0in⟩
                      rw [hEq, Finset.card_singleton]
                    by_cases hxkeq : (x : ℤ) = (k : ℤ)
                    · rw [hxkeq, sub_self, zero_sub, hneg,
                        countIcc_eq_zero_of_gt (a := 1) (b := 0) (by omega), add_zero]
                    · have hsp2 := countIcc_split (X := A' jl.succ) (a := -(k : ℤ)) (c := 1)
                        (b := (x : ℤ) - (k : ℤ)) (by omega) (by omega)
                      simpa [hneg] using hsp2
                  have hsplit'' : countIcc (A'' jl.succ) (0 - (k : ℤ)) ((x : ℤ) - (k : ℤ)) =
                      1 + countIcc (A'' jl.succ) 1 ((x : ℤ) - (k : ℤ)) := by
                    have h0in : (0 : ℤ) ∈ A'' jl.succ := derived_succ_zero_mem hD'' h0s jl
                    have hneg : countIcc (A'' jl.succ) (-(k : ℤ)) 0 = 1 := by
                      classical
                      unfold countIcc
                      have hEq : (Finset.Icc (-(k : ℤ)) 0).filter (· ∈ A'' jl.succ) = {0} := by
                        ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
                        constructor
                        · rintro ⟨⟨_, h2⟩, hz⟩; have := hA''_nn jl.succ z hz; omega
                        · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, h0in⟩
                      rw [hEq, Finset.card_singleton]
                    by_cases hxkeq : (x : ℤ) = (k : ℤ)
                    · rw [hxkeq, sub_self, zero_sub, hneg,
                        countIcc_eq_zero_of_gt (a := 1) (b := 0) (by omega), add_zero]
                    · have hsp2 := countIcc_split (X := A'' jl.succ) (a := -(k : ℤ)) (c := 1)
                        (b := (x : ℤ) - (k : ℤ)) (by omega) (by omega)
                      simpa [hneg] using hsp2
                  dsimp [A'] at hsplit' ⊢
                  omega
              exact_mod_cast hnat
            -- All `j ≠ jl` are identical in `A'` and `A''`.
            have hsum_eq :
                (countIcc (A' 0) 0 (x : ℤ) : ℝ) +
                ∑ j : Fin n,
                  (if j.1 < l - 1 then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
                   else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) =
                (countIcc (A'' 0) 0 (x : ℤ) : ℝ) +
                ∑ j : Fin n,
                  (if j.1 < l - 1 then (countIcc (A'' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
                   else (countIcc (A'' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jl),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ jl)]
              have hjl_notlt : ¬ jl.1 < l - 1 := by simp [jl]
              simp only [hjl_notlt, ↓reduceIte]
              have hrest : ∑ j ∈ Finset.univ.erase jl,
                  (if j.1 < l - 1 then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
                   else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) =
                  ∑ j ∈ Finset.univ.erase jl,
                  (if j.1 < l - 1 then (countIcc (A'' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
                   else (countIcc (A'' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j.succ ≠ jl.succ := fun hEq ↦ (Finset.mem_erase.1 hj).1 (Fin.succ_inj.1 hEq)
                simp [A', eStep, Fin.succ_ne_zero, hne]
              linarith
            linarith
          · -- Verify (25) for `A'`.
            intro j a ha b hb hb0 hble
            have hble_k : b ≤ (k : ℤ) := by split_ifs at hble <;> omega
            have hb'' : b ∈ A'' 0 := (hA'_0_eq b hble_k).1 hb
            have ha'' : a ∈ A'' j.succ := derived_succ_subset (derived_single jl hkmem) j ha
            by_cases hlt : j.1 < l - 1
            · have : a + b ∈ A'' 0 := h25'' j a ha'' b hb'' hb0 (by simp [hlt, hble_k])
              exact derived_zero_subset (derived_single jl hkmem) this
            · by_cases heq : j = jl
              · subst heq
                by_cases hbk : b = (k : ℤ)
                · subst hbk
                  simp only [A', eStep, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq,
                    add_sub_cancel_right]
                  exact Or.inr ha''
                · have hble1 : b ≤ (k : ℤ) - 1 := by omega
                  have : a + b ∈ A'' 0 := h25'' jl a ha'' b hb'' hb0 (by simp [jl, hble1])
                  exact derived_zero_subset (derived_single jl hkmem) this
              · have hnotlt : ¬ j.1 < l := by
                  intro h; apply heq; apply Fin.ext; dsimp [jl]; omega
                simp only [hnotlt, ↓reduceIte] at hble
                have : a + b ∈ A'' 0 := h25'' j a ha'' b hb'' hb0 (by simp [hlt, hble])
                exact derived_zero_subset (derived_single jl hkmem) this
        · -- Case (a): `(k : ℤ) ∉ A'' 0`. Take `A' = A''`!
          refine ⟨A'', hD'', h24'', fun j a ha b hb hb0 hble ↦ ?_⟩
          by_cases hlt : j.1 < l - 1
          · exact h25'' j a ha b hb hb0 (by simp only [hlt, ↓reduceIte]; split_ifs at hble <;> omega)
          · have hble1 : b ≤ (k : ℤ) - 1 := by
              have hbk : b ≤ (k : ℤ) := by split_ifs at hble <;> omega
              have hne : b ≠ (k : ℤ) := fun h ↦ hkmem (h ▸ hb)
              omega
            exact h25'' j a ha b hb hb0 (by simp [hlt, hble1])
      -- Now deduce (24) from (25) and (26) (Kneser p. 475)!
      obtain ⟨A', hD', h26, h25⟩ := hex_A'
      refine ⟨A', hD', fun x ↦ ?_, h25⟩
      -- Compare `countIcc (A' jl.succ) 1 (x - k - 1)` with `countIcc (A' jl.succ) 1 (x - k)`.
      by_cases hmem : (x : ℤ) - (k : ℤ) ∈ A' jl.succ ∧ 1 ≤ (x : ℤ) - (k : ℤ)
      · rcases hmem with ⟨hxk_mem, hxk_pos⟩
        -- By (25) for `jl` (`jl.1 = l - 1 < l`): `(x - k) + A' 0 ∩ [0, k] ⊆ A' 0 ∩ [x - k, x]`.
        have hshift_card : countIcc (A' 0) 0 (k : ℤ) ≤ countIcc (A' 0) ((x : ℤ) - (k : ℤ)) (x : ℤ) := by
          classical
          unfold countIcc
          have hjl_lt : jl.1 < l := by dsimp [jl]; omega
          refine Finset.card_le_card_of_injOn (fun b ↦ ((x : ℤ) - (k : ℤ)) + b) ?_ ?_
          · intro b hb
            rcases Finset.mem_filter.1 hb with ⟨hI, hb0⟩
            rcases Finset.mem_Icc.1 hI with ⟨hb_lo, hb_hi⟩
            dsimp only
            refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
            exact h25 jl ((x : ℤ) - (k : ℤ)) hxk_mem b hb0 hb_lo (by simp only [hjl_lt, ↓reduceIte]; exact hb_hi)
          · intro b₁ _ b₂ _ hEq; dsimp only at hEq; omega
        -- By (26) at `x = k`: `countIcc (A' 0) 0 k ≥ α * (k + 1)`.
        have h26k : (countIcc (A' 0) 0 (k : ℤ) : ℝ) ≥ α * ((k : ℝ) + 1) := by
          have h := h26 k
          have hzero : ∑ j : Fin n,
              (if j.1 < l - 1 then (countIcc (A' j.succ) 1 ((k : ℤ) - (k : ℤ) - 1) : ℝ)
               else (countIcc (A' j.succ) 1 ((k : ℤ) - (k : ℤ)) : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs
            · rw [countIcc_eq_zero_of_gt (a := 1) (b := (k : ℤ) - (k : ℤ) - 1) (by omega)]; simp
            · rw [countIcc_eq_zero_of_gt (a := 1) (b := (k : ℤ) - (k : ℤ)) (by omega)]; simp
          linarith
        -- Split `countIcc (A' 0) 0 x = countIcc (A' 0) 0 (x - k - 1) + countIcc (A' 0) (x - k) x`.
        have hsp := countIcc_split (X := A' 0) (a := 0) (c := (x : ℤ) - (k : ℤ)) (b := (x : ℤ))
          (by omega) (by omega)
        -- Apply (26) at `x' = x - k - 1 : ℕ`!
        let x' : ℕ := x - k - 1
        have hx'_cast : (x' : ℤ) = (x : ℤ) - (k : ℤ) - 1 := by dsimp [x']; omega
        have h26x' := h26 x'
        rw [hx'_cast] at h26x'
        have hsum_mono :
            ∑ j : Fin n,
              (if j.1 < l - 1 then (countIcc (A' j.succ) 1 (((x : ℤ) - (k : ℤ) - 1) - (k : ℤ) - 1) : ℝ)
               else (countIcc (A' j.succ) 1 (((x : ℤ) - (k : ℤ) - 1) - (k : ℤ)) : ℝ)) ≤
            ∑ j : Fin n,
              (if j.1 < l then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
               else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs <;> exact_mod_cast countIcc_mono_right (by omega)
        have hspR : (countIcc (A' 0) 0 (x : ℤ) : ℝ) =
            (countIcc (A' 0) 0 ((x : ℤ) - (k : ℤ) - 1) : ℝ) +
            (countIcc (A' 0) ((x : ℤ) - (k : ℤ)) (x : ℤ) : ℝ) := by exact_mod_cast hsp
        have hshR : (countIcc (A' 0) 0 (k : ℤ) : ℝ) ≤
            (countIcc (A' 0) ((x : ℤ) - (k : ℤ)) (x : ℤ) : ℝ) := by exact_mod_cast hshift_card
        have hx'R : ((x' : ℝ) + 1) + ((k : ℝ) + 1) = (x : ℝ) + 1 := by
          have : x' + k + 1 = x := by dsimp [x']; omega
          have hcast : ((x' + k + 1 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have hα_add : α * ((x' : ℝ) + 1) + α * ((k : ℝ) + 1) = α * ((x : ℝ) + 1) := by
          rw [← mul_add, hx'R]
        linarith
      · -- `(x - k) ∉ A' jl.succ ∩ [1, ∞)`: LHS(24) = LHS(26)!
        have heq_jl : countIcc (A' jl.succ) 1 ((x : ℤ) - (k : ℤ) - 1) =
            countIcc (A' jl.succ) 1 ((x : ℤ) - (k : ℤ)) := by
          by_cases hpos : 1 ≤ (x : ℤ) - (k : ℤ)
          · have hnot : (x : ℤ) - (k : ℤ) ∉ A' jl.succ := fun h ↦ hmem ⟨h, hpos⟩
            classical
            unfold countIcc
            congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hz⟩; exact ⟨⟨h1, by omega⟩, hz⟩
            · rintro ⟨⟨h1, h2⟩, hz⟩
              have hne : z ≠ (x : ℤ) - (k : ℤ) := fun h ↦ hnot (h ▸ hz)
              exact ⟨⟨h1, by omega⟩, hz⟩
          · rw [countIcc_eq_zero_of_gt (a := 1) (b := (x : ℤ) - (k : ℤ) - 1) (by omega),
              countIcc_eq_zero_of_gt (a := 1) (b := (x : ℤ) - (k : ℤ)) (by omega)]
        have hsum_eq :
            ∑ j : Fin n,
              (if j.1 < l then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
               else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) =
            ∑ j : Fin n,
              (if j.1 < l - 1 then (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ) - 1) : ℝ)
               else (countIcc (A' j.succ) 1 ((x : ℤ) - (k : ℤ)) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hlt : j.1 < l - 1
          · have hlt2 : j.1 < l := by omega
            simp [hlt, hlt2]
          · by_cases heq : j = jl
            · subst heq
              have hjl_lt : jl.1 < l := by dsimp [jl]; omega
              simp only [hlt, hjl_lt, ↓reduceIte]
              exact_mod_cast heq_jl
            · have hnotlt : ¬ j.1 < l := by
                intro h; apply heq; apply Fin.ext; dsimp [jl]; omega
              simp [hlt, hnotlt]
        have h26x := h26 x
        linarith

/-- **Statement VII of Kneser (1953)** (Van der Corput–Dyson Theorem). -/
theorem kneser_VII {n : ℕ} (A : Fin (n + 1) → Set ℤ)
    (hnn : ∀ i, ∀ z ∈ A i, (0 : ℤ) ≤ z)
    (h0s : ∀ k : Fin n, (0 : ℤ) ∈ A k.succ)
    (α : ℝ)
    (hsum : ∀ x : ℕ, (countIcc (A 0) 0 (x : ℤ) : ℝ) +
        ∑ j : Fin n, (countIcc (A j.succ) 1 (x : ℤ) : ℝ) ≥ α * ((x : ℝ) + 1)) :
    ∀ x : ℕ, (countIcc (sysSum A) 0 (x : ℤ) : ℝ) ≥ α * ((x : ℝ) + 1) := by
  intro x
  obtain ⟨A', hD', h24, _⟩ := kneser_hilfssatz3 A hnn h0s α hsum x n le_rfl
  have hx := h24 x
  have hzero : ∑ j : Fin n,
      (if j.1 < n then (countIcc (A' j.succ) 1 ((x : ℤ) - (x : ℤ) - 1) : ℝ)
       else (countIcc (A' j.succ) 1 ((x : ℤ) - (x : ℤ)) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [j.2, ↓reduceIte]
    rw [countIcc_eq_zero_of_gt (a := 1) (b := (x : ℤ) - (x : ℤ) - 1) (by omega)]; simp
  have hsub : A' 0 ⊆ sysSum A := by
    intro z hz
    apply derived_sysSum_subset hD'
    refine ⟨fun i ↦ Fin.cases z (fun _ ↦ 0) i, ?_, by simp [Fin.sum_univ_succ]⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · exact hz
    · exact fun j ↦ derived_succ_zero_mem hD' h0s j
  have hle : (countIcc (A' 0) 0 (x : ℤ) : ℝ) ≤ (countIcc (sysSum A) 0 (x : ℤ) : ℝ) := by
    exact_mod_cast countIcc_mono_set hsub 0 (x : ℤ)
  linarith

/-! ### Section 4: Statement VIII (Kneser 1953 §2, pp. 476–478) -/

set_option maxHeartbeats 600000 in
/-- **Statement VIII of Kneser (1953)**: if `0 ∈ A i` for all `i` and `A 0` contains `k ≥ 1`
consecutive integers, then either `setDens (sysSum A) ≥ (k / (k + n)) * jointDens A`
or `EvAll (sysSum A)`. -/
theorem kneser_VIII {n k : ℕ} (hk : 1 ≤ k) (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i)
    (hconsec : ∃ a₀ : ℤ, ∀ j : ℕ, j < k → a₀ + (j : ℤ) ∈ A 0) :
    setDens (sysSum A) ≥ ((k : ℝ) / ((k + n : ℕ) : ℝ)) * jointDens A ∨ EvAll (sysSum A) := by
  classical
  -- Step 1: Shift `A 0` by `-a₀` so `{0, 1, ..., k-1} ⊆ A 0`.
  obtain ⟨a₀, ha₀⟩ := hconsec
  let B : Fin (n + 1) → Set ℤ := fun i ↦ if i = 0 then {z | z + a₀ ∈ A 0} else A i
  have hBsum : sysSum B = {z | z + a₀ ∈ sysSum A} := by
    ext z; simp only [sysSum, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨Function.update f 0 (f 0 + a₀), fun i ↦ ?_, ?_⟩
      · by_cases hi0 : i = 0
        · subst hi0; simpa [B] using hf 0
        · simpa [B, hi0] using hf i
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp [Fin.succ_ne_zero]; ring
    · rintro ⟨f, hf, hEq⟩
      refine ⟨Function.update f 0 (f 0 - a₀), fun i ↦ ?_, ?_⟩
      · by_cases hi0 : i = 0
        · subst hi0; simpa [B] using hf 0
        · simpa [B, hi0] using hf i
      · rw [Fin.sum_univ_succ]
        have h2 : ∑ i : Fin (n + 1), f i = f 0 + ∑ j : Fin n, f j.succ := Fin.sum_univ_succ f
        simp [Fin.succ_ne_zero]; linarith
  have hBdens : setDens (sysSum B) = setDens (sysSum A) := by
    rw [hBsum]
    simpa [sub_neg_eq_add] using setDens_shift (sysSum A) (-a₀)
  have hBjdens : jointDens B = jointDens A := by
    refine liminf_eq_of_O1_diff (jointDens_bddBelow B) (jointDens_cobddBelow B)
      (jointDens_bddBelow A) (jointDens_cobddBelow A) (2 * (a₀.natAbs : ℝ)) ?_
    refine eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx
    rw [← sub_div, abs_div, abs_of_pos hxpos]
    refine div_le_div_of_nonneg_right ?_ hxpos.le
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin n, (countIcc (B j.succ) 1 (x : ℤ) : ℝ) =
        ∑ j : Fin n, (countIcc (A j.succ) 1 (x : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ by simp [B, Fin.succ_ne_zero]
    rw [hrest, add_sub_add_right_eq_sub]
    have hB0 : countIcc (B 0) 1 (x : ℤ) = countIcc (A 0) (1 - (-a₀)) ((x : ℤ) - (-a₀)) := by
      simpa [B, sub_neg_eq_add] using countIcc_shift (A 0) 1 (x : ℤ) (-a₀)
    rw [hB0]
    have hsh := countIcc_shift_diff_le (A 0) 1 (x : ℤ) (-a₀)
    rw [abs_natCast_sub_eq_natAbs]
    simpa using (show (((countIcc (A 0) (1 - (-a₀)) ((x : ℤ) - (-a₀)) : ℤ) -
      (countIcc (A 0) 1 (x : ℤ) : ℤ)).natAbs : ℝ) ≤ 2 * ((-a₀).natAbs : ℝ) by exact_mod_cast hsh)
  have hBevAll : EvAll (sysSum B) → EvAll (sysSum A) := by
    rintro ⟨M, hM⟩
    refine ⟨M + a₀, fun z hz ↦ ?_⟩
    have := hM (z - a₀) (by omega)
    rw [hBsum] at this
    simpa using this
  -- Work on `B`: `{0, ..., k - 1} ⊆ B 0` and `0 ∈ B i` for all `i`.
  have hB0_consec : ∀ j : ℕ, j < k → (j : ℤ) ∈ B 0 := fun j hj ↦ by
    simpa [B, add_comm] using ha₀ j hj
  have hB0_all : ∀ i : Fin (n + 1), (0 : ℤ) ∈ B i := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; simpa using hB0_consec 0 hk
    · simpa [B, hi0] using h0 i
  -- Step 2: Apply equation (17) to `E = {0, ..., k - 1} ⊆ B 0`.
  let E : Finset ℤ := (Finset.range k).image (fun j : ℕ ↦ (j : ℤ))
  have hE : ∀ e ∈ E, e ∈ B 0 := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨j, hj, rfl⟩
    exact hB0_consec j (Finset.mem_range.1 hj)
  obtain ⟨A', hD', hAbs⟩ := derived_absorb_finset B E hE
  -- It suffices to prove the conclusion for `A'`!
  suffices hA' : setDens (sysSum A') ≥ ((k : ℝ) / ((k + n : ℕ) : ℝ)) * jointDens A' ∨
      EvAll (sysSum A') by
    rcases hA' with h1 | h2
    · left
      rw [← hBdens, ← hBjdens, ← derived_jointDens_eq hD']
      exact h1.trans (setDens_mono (derived_sysSum_subset hD'))
    · right
      apply hBevAll
      rcases h2 with ⟨M, hM⟩
      exact ⟨M, fun z hz ↦ derived_sysSum_subset hD' (hM z hz)⟩
  -- Step 3: Core proof for `A'` (with `(⋃ j, A' j.succ) + {0, ..., k-1} ⊆ A' 0`).
  have hA'0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A' i := derived_zero_mem hD' hB0_all
  have hA'abs : ∀ (j : Fin n), ∀ a ∈ A' j.succ, ∀ r : ℕ, r < k → a + (r : ℤ) ∈ A' 0 := by
    intro j a ha r hr
    exact hAbs j a ha (r : ℤ) (Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩)
  -- Prove: for every `γ` with `0 < γ < jointDens A'` and `(k / (k + n)) * γ ≤ 1`,
  -- either `EvAll (sysSum A')` or `setDens (sysSum A') ≥ (k / (k + n)) * γ`!
  have hgamma_step : ∀ γ : ℝ, 0 < γ → γ < jointDens A' →
      ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ ≤ 1 →
      (((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ = 1 → EvAll (sysSum A')) ∧
      (setDens (sysSum A') ≥ ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ ∨ EvAll (sysSum A')) := by
    intro γ hγpos hγlt hγcap
    -- Choose smallest `x₀ ≥ 1` such that `∀ x ≥ x₀, ∑ i, countIcc (A' i) 1 x ≥ γ * x`.
    have hev : ∀ᶠ x : ℕ in atTop, γ < (∑ i : Fin (n + 1), (countIcc (A' i) 1 (x : ℤ) : ℝ)) / (x : ℝ) :=
      eventually_lt_of_lt_liminf hγlt (jointDens_bddBelow A')
    have hex_x0 : ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ x ≥ x₀,
        γ * (x : ℝ) ≤ ∑ i : Fin (n + 1), (countIcc (A' i) 1 (x : ℤ) : ℝ) := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      refine ⟨max N 1, le_max_right _ _, fun x hx ↦ ?_⟩
      have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 (le_trans (le_max_right _ _) hx)
      exact ((lt_div_iff₀ hxpos).1 (hN x (le_trans (le_max_left _ _) hx))).le
    let x₀ : ℕ := Nat.find hex_x0
    obtain ⟨hx₀1, hx₀_ge⟩ := Nat.find_spec hex_x0
    -- By minimality of `x₀`, `∑ i, countIcc (A' i) 1 (x₀ - 1) ≤ γ * (x₀ - 1)`.
    have hx₀_prev : ∑ i : Fin (n + 1), (countIcc (A' i) 1 ((x₀ : ℤ) - 1) : ℝ) ≤
        γ * ((x₀ : ℝ) - 1) := by
      by_cases h1 : x₀ = 1
      · have h0c : ∀ i : Fin (n + 1), countIcc (A' i) 1 0 = 0 := fun i ↦
          countIcc_eq_zero_of_gt (a := 1) (b := 0) (by omega)
        simp [h1, h0c]
      · have hlt := Nat.find_min hex_x0 (by omega : x₀ - 1 < x₀)
        push Not at hlt
        obtain ⟨y, hyge, hylt⟩ := hlt (by omega)
        have hyeq : y = x₀ - 1 := by
          by_contra hne
          have hyx0 : x₀ ≤ y := by omega
          exact not_lt_of_ge (hx₀_ge y hyx0) hylt
        subst hyeq
        have hcast1 : ((x₀ - 1 : ℕ) : ℤ) = (x₀ : ℤ) - 1 := by omega
        have hcast2 : ((x₀ - 1 : ℕ) : ℝ) = (x₀ : ℝ) - 1 := by
          rw [Nat.cast_sub hx₀1, Nat.cast_one]
        rw [hcast1, hcast2] at hylt
        exact hylt.le
    -- Equation (27): for all `x ≥ x₀`, `∑ i, countIcc (A' i) x₀ x ≥ γ * (x - x₀ + 1)`.
    have h27 : ∀ x : ℕ, x₀ ≤ x →
        γ * ((x : ℝ) - (x₀ : ℝ) + 1) ≤ ∑ i : Fin (n + 1), (countIcc (A' i) (x₀ : ℤ) (x : ℤ) : ℝ) := by
      intro x hx
      have hsp : ∀ i : Fin (n + 1),
          (countIcc (A' i) 1 (x : ℤ) : ℝ) =
            (countIcc (A' i) 1 ((x₀ : ℤ) - 1) : ℝ) + (countIcc (A' i) (x₀ : ℤ) (x : ℤ) : ℝ) := by
        intro i
        exact_mod_cast countIcc_split (X := A' i) (a := 1) (c := (x₀ : ℤ)) (b := (x : ℤ))
          (by omega) (by omega)
      have htot := hx₀_ge x hx
      simp_rw [hsp, Finset.sum_add_distrib] at htot
      linarith
    -- Restrict to indices `j ∈ I` whose `A' j.succ ∩ [x₀, ∞)` is nonempty!
    let I : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ∃ z ∈ A' j.succ, (x₀ : ℤ) ≤ z)
    have h27_I : ∀ x : ℕ, x₀ ≤ x →
        γ * ((x : ℝ) - (x₀ : ℝ) + 1) ≤
          (countIcc (A' 0) (x₀ : ℤ) (x : ℤ) : ℝ) +
          ∑ j ∈ I, (countIcc (A' j.succ) (x₀ : ℤ) (x : ℤ) : ℝ) := by
      intro x hx
      have h := h27 x hx
      rw [Fin.sum_univ_succ] at h
      have hzero_out : ∑ j ∈ Finset.univ \ I, (countIcc (A' j.succ) (x₀ : ℤ) (x : ℤ) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ ∃ z ∈ A' j.succ, (x₀ : ℤ) ≤ z := fun hex ↦
          (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, hex⟩)
        have h0c : countIcc (A' j.succ) (x₀ : ℤ) (x : ℤ) = 0 := by
          unfold countIcc
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz hmem
          exact hnot ⟨z, hmem, (Finset.mem_Icc.1 hz).1⟩
        simp [h0c]
      have hsplit := Finset.sum_sdiff (s₁ := I) (s₂ := Finset.univ)
        (f := fun j : Fin n ↦ (countIcc (A' j.succ) (x₀ : ℤ) (x : ℤ) : ℝ)) (Finset.subset_univ I)
      linarith
    -- Case `I = ∅`: `A' 0` alone has density ≥ `γ`!
    by_cases hIemp : I = ∅
    · have hA0_lb : ∀ x : ℕ, x₀ ≤ x →
          γ * ((x : ℝ) - (x₀ : ℝ) + 1) ≤ (countIcc (A' 0) (x₀ : ℤ) (x : ℤ) : ℝ) := by
        intro x hx; simpa [hIemp] using h27_I x hx
      have hA0_sub : A' 0 ⊆ sysSum A' := fun z hz ↦
        ⟨fun i ↦ Fin.cases z (fun _ ↦ 0) i, fun i ↦ Fin.cases hz (fun j ↦ hA'0 j.succ) i,
          by simp [Fin.sum_univ_succ]⟩
      by_cases hγ1 : 1 ≤ γ
      · have hev : EvAll (sysSum A') := by
          refine ⟨(x₀ : ℤ), fun z hz ↦ hA0_sub ?_⟩
          let x : ℕ := z.toNat
          have hxz : (x : ℤ) = z := Int.toNat_of_nonneg (by omega)
          have hxge : x₀ ≤ x := by omega
          have hcard := hA0_lb x hxge
          have hlen := countIcc_le_length (A' 0) (x₀ : ℤ) (x : ℤ)
          have hlenR : ((x : ℤ) + 1 - (x₀ : ℤ)).toNat = x + 1 - x₀ := by omega
          have hfull : countIcc (A' 0) (x₀ : ℤ) (x : ℤ) = (Finset.Icc (x₀ : ℤ) (x : ℤ)).card := by
            have h1 : (x : ℝ) - (x₀ : ℝ) + 1 ≤ (countIcc (A' 0) (x₀ : ℤ) (x : ℤ) : ℝ) := by
              have hnn : 0 ≤ (x : ℝ) - (x₀ : ℝ) + 1 := by
                have : (x₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxge
                linarith
              nlinarith
            have h2 : x + 1 - x₀ ≤ countIcc (A' 0) (x₀ : ℤ) (x : ℤ) := by
              have : ((x + 1 - x₀ : ℕ) : ℝ) = (x : ℝ) - (x₀ : ℝ) + 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
              exact_mod_cast (this.symm ▸ h1)
            have h3 : (Finset.Icc (x₀ : ℤ) (x : ℤ)).card = x + 1 - x₀ := by
              rw [Int.card_Icc]; omega
            have h4 := Finset.card_filter_le (Finset.Icc (x₀ : ℤ) (x : ℤ)) (· ∈ A' 0)
            change countIcc (A' 0) (x₀ : ℤ) (x : ℤ) ≤ _ at h4
            omega
          have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ∈ A' 0) _) hfull.ge
          have hzmem : z ∈ (Finset.Icc (x₀ : ℤ) (x : ℤ)).filter (· ∈ A' 0) := by
            rw [hEq]; exact Finset.mem_Icc.2 ⟨hz, by omega⟩
          exact (Finset.mem_filter.1 hzmem).2
        exact ⟨fun _ ↦ hev, Or.inr hev⟩
      · have hle_kn : ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ ≤ γ := by
          have hdiv : (k : ℝ) / ((k + n : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_right k n
          nlinarith
        refine ⟨fun hEq ↦ False.elim (hγ1 (by linarith)), Or.inl ?_⟩
        refine hle_kn.trans (le_trans ?_ (setDens_mono hA0_sub))
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        have hev_c : ∀ᶠ x : ℕ in atTop, c ≤ (countIcc (A' 0) 1 (x : ℤ) : ℝ) / (x : ℝ) := by
          have hlim : Tendsto (fun x : ℕ ↦ γ * (((x : ℝ) - (x₀ : ℝ) + 1) / (x : ℝ))) atTop (nhds γ) := by
            have h1 : Tendsto (fun x : ℕ ↦ 1 - ((x₀ : ℝ) - 1) / (x : ℝ)) atTop (nhds (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_div_nat ((x₀ : ℝ) - 1))
            rw [sub_zero] at h1
            have h2 : Tendsto (fun x : ℕ ↦ ((x : ℝ) - (x₀ : ℝ) + 1) / (x : ℝ)) atTop (nhds 1) := by
              refine h1.congr' (eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩)
              have hxne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              field_simp; ring
            simpa using h2.const_mul γ
          filter_upwards [hlim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop x₀] with x hx1 hx2
          have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 (by omega)
          have hmono : (countIcc (A' 0) (x₀ : ℤ) (x : ℤ) : ℝ) ≤ (countIcc (A' 0) 1 (x : ℤ) : ℝ) := by
            have := countIcc_split (X := A' 0) (a := 1) (c := (x₀ : ℤ)) (b := (x : ℤ))
              (by omega) (by omega)
            have : countIcc (A' 0) (x₀ : ℤ) (x : ℤ) ≤ countIcc (A' 0) 1 (x : ℤ) := by omega
            exact_mod_cast this
          have hlb := hA0_lb x hx2
          have hdiv : γ * (((x : ℝ) - (x₀ : ℝ) + 1) / (x : ℝ)) ≤ (countIcc (A' 0) 1 (x : ℤ) : ℝ) / (x : ℝ) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (hlb.trans hmono) hxpos.le
          exact hx1.le.trans hdiv
        exact le_liminf_of_le (setDens_cobddBelow (A' 0)) hev_c
    · -- Case `I.Nonempty` (`n' = I.card`, `1 ≤ n' ≤ n`)!
      have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.2 hIemp
      let n' : ℕ := I.card
      have hn'1 : 1 ≤ n' := Finset.card_pos.2 hIne
      have hn'le : n' ≤ n := by
        calc n' = I.card := rfl
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ I)
          _ = n := by simp
      -- For each `j ∈ I`, let `x_j = min (A' j.succ ∩ [x₀, ∞))`.
      have hmin_ex : ∀ j ∈ I, ∃ d : ℕ, (x₀ : ℤ) + (d : ℤ) ∈ A' j.succ := by
        intro j hj
        obtain ⟨z, hzA, hzx0⟩ := (Finset.mem_filter.1 hj).2
        refine ⟨(z - (x₀ : ℤ)).toNat, ?_⟩
        have : (x₀ : ℤ) + ((z - (x₀ : ℤ)).toNat : ℤ) = z := by omega
        rwa [this]
      let xMin (j : Fin n) : ℤ :=
        if hj : j ∈ I then (x₀ : ℤ) + (Nat.find (hmin_ex j hj) : ℤ) else (x₀ : ℤ)
      have hxMin_mem : ∀ j ∈ I, xMin j ∈ A' j.succ := fun j hj ↦ by
        simp only [xMin, dif_pos hj]; exact Nat.find_spec (hmin_ex j hj)
      have hxMin_ge : ∀ j ∈ I, (x₀ : ℤ) ≤ xMin j := fun j hj ↦ by
        simp only [xMin, dif_pos hj]; omega
      have hxMin_least : ∀ j ∈ I, ∀ z ∈ A' j.succ, (x₀ : ℤ) ≤ z → xMin j ≤ z := by
        intro j hj z hz hzx0
        simp only [xMin, dif_pos hj]
        by_contra hlt; push Not at hlt
        let d : ℕ := (z - (x₀ : ℤ)).toNat
        have hd_lt : d < Nat.find (hmin_ex j hj) := by dsimp [d]; omega
        have hd_mem : (x₀ : ℤ) + (d : ℤ) ∈ A' j.succ := by
          have : (x₀ : ℤ) + (d : ℤ) = z := by dsimp [d]; omega
          rwa [this]
        exact Nat.find_min (hmin_ex j hj) hd_lt hd_mem
      -- Let `j₁ ∈ I` minimize `xMin j` over `j ∈ I`, and `x₁ := xMin j₁`.
      obtain ⟨j₁, hj₁I, hj₁min⟩ := Finset.exists_min_image I xMin hIne
      let x₁ : ℤ := xMin j₁
      have hx₁_ge : (x₀ : ℤ) ≤ x₁ := hxMin_ge j₁ hj₁I
      have hx₁_mem : x₁ ∈ A' j₁.succ := hxMin_mem j₁ hj₁I
      -- Build the `(n' + 1)`-tuple `Bbar` of nonnegative sets!
      let eqv : Fin n' ≃ I := (Fintype.equivFinOfCardEq (by simp [n'])).symm
      let Bbar : Fin (n' + 1) → Set ℤ := fun i ↦
        Fin.cases {z | 0 ≤ z ∧ z + (x₀ : ℤ) ∈ A' 0}
          (fun p ↦ {z | 0 ≤ z ∧ z + xMin (eqv p).1 ∈ A' (eqv p).1.succ}) i
      have hBbar_nn : ∀ i, ∀ z ∈ Bbar i, (0 : ℤ) ≤ z := fun i z hz ↦ by
        refine Fin.cases ?_ ?_ i hz
        · exact fun h ↦ h.1
        · exact fun _ h ↦ h.1
      have hBbar_0s : ∀ p : Fin n', (0 : ℤ) ∈ Bbar p.succ := fun p ↦ by
        simp only [Bbar, Fin.cases_succ, Set.mem_ofPred_eq, le_refl, zero_add, true_and]
        exact hxMin_mem (eqv p).1 (eqv p).2
      -- Compare `countIcc (Bbar 0) 0 x` and `countIcc (Bbar p.succ) 1 x`.
      have hBbar0_cnt : ∀ x : ℕ, countIcc (Bbar 0) 0 (x : ℤ) =
          countIcc (A' 0) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) := by
        intro x
        have hEq : countIcc (Bbar 0) 0 (x : ℤ) = countIcc {z | z - (-(x₀ : ℤ)) ∈ A' 0} 0 (x : ℤ) := by
          unfold countIcc; congr 1; ext z
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Bbar, Fin.cases_zero, Finset.mem_Icc, Set.mem_ofPred_eq, sub_neg_eq_add]
          tauto
        rw [hEq, countIcc_shift, sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm (x : ℤ)]
      have hBbarp_cnt : ∀ (p : Fin n') (x : ℕ),
          countIcc (Bbar p.succ) 1 (x : ℤ) =
            countIcc (A' (eqv p).1.succ) (xMin (eqv p).1 + 1) (xMin (eqv p).1 + (x : ℤ)) := by
        intro p x
        have hEq : countIcc (Bbar p.succ) 1 (x : ℤ) =
            countIcc {z | z - (-xMin (eqv p).1) ∈ A' (eqv p).1.succ} 1 (x : ℤ) := by
          unfold countIcc; congr 1; ext z
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Bbar, Fin.cases_succ, Finset.mem_Icc, Set.mem_ofPred_eq, sub_neg_eq_add]
          constructor
          · rintro ⟨⟨h1, h2⟩, _, hA⟩; exact ⟨⟨h1, h2⟩, hA⟩
          · rintro ⟨⟨h1, h2⟩, hA⟩; exact ⟨⟨h1, h2⟩, by omega, hA⟩
        rw [hEq, countIcc_shift, sub_neg_eq_add, sub_neg_eq_add, add_comm (1 : ℤ), add_comm (x : ℤ)]
      have hBbarp_ge : ∀ (p : Fin n') (x : ℕ),
          (countIcc (A' (eqv p).1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ) - 1 ≤
            (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) := by
        intro p x
        rw [hBbarp_cnt p x]
        have hle1 : countIcc (A' (eqv p).1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) ≤
            countIcc (A' (eqv p).1.succ) (x₀ : ℤ) (xMin (eqv p).1 + (x : ℤ)) :=
          countIcc_mono_right (by have := hxMin_ge (eqv p).1 (eqv p).2; omega)
        have hsp := countIcc_split (X := A' (eqv p).1.succ) (a := (x₀ : ℤ))
          (c := xMin (eqv p).1 + 1) (b := xMin (eqv p).1 + (x : ℤ))
        by_cases hx0 : x = 0
        · subst hx0
          simp only [Nat.cast_zero, add_zero]
          have h1 : countIcc (A' (eqv p).1.succ) (x₀ : ℤ) (x₀ : ℤ) ≤ 1 := by
            have := countIcc_le_length (A' (eqv p).1.succ) (x₀ : ℤ) (x₀ : ℤ); omega
          have h1R : (countIcc (A' (eqv p).1.succ) (x₀ : ℤ) (x₀ : ℤ) : ℝ) ≤ 1 := by
            exact_mod_cast h1
          linarith [Nat.cast_nonneg (α := ℝ) (countIcc (A' (eqv p).1.succ) (xMin (eqv p).1 + 1) (xMin (eqv p).1))]
        · have hsp' := hsp (by have := hxMin_ge (eqv p).1 (eqv p).2; omega) (by omega)
          have hfirst : countIcc (A' (eqv p).1.succ) (x₀ : ℤ) (xMin (eqv p).1) = 1 := by
            unfold countIcc
            have hEq : (Finset.Icc (x₀ : ℤ) (xMin (eqv p).1)).filter (· ∈ A' (eqv p).1.succ) =
                {xMin (eqv p).1} := by
              ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hl, hr⟩, hz⟩
                have := hxMin_least (eqv p).1 (eqv p).2 z hz hl; omega
              · rintro rfl; exact ⟨⟨hxMin_ge (eqv p).1 (eqv p).2, le_rfl⟩, hxMin_mem (eqv p).1 (eqv p).2⟩
            rw [hEq, Finset.card_singleton]
          rw [add_sub_cancel_right, hfirst] at hsp'
          have hnat : countIcc (A' (eqv p).1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) ≤
              1 + countIcc (A' (eqv p).1.succ) (xMin (eqv p).1 + 1) (xMin (eqv p).1 + (x : ℤ)) := by omega
          have hR : (countIcc (A' (eqv p).1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ) ≤
              1 + (countIcc (A' (eqv p).1.succ) (xMin (eqv p).1 + 1) (xMin (eqv p).1 + (x : ℤ)) : ℝ) := by
            exact_mod_cast hnat
          linarith
      -- Let `α := min 1 (((k : ℝ) / ((k + n' : ℕ) : ℝ)) * γ)`.
      -- Notice: since `n' ≤ n`, `((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ ≤ α ≤ 1` and `α ≤ (k / (k + n')) * γ`!
      let α : ℝ := min 1 (((k : ℝ) / ((k + n' : ℕ) : ℝ)) * γ)
      have hα_le1 : α ≤ 1 := min_le_left _ _
      have hα_le_kn' : α ≤ ((k : ℝ) / ((k + n' : ℕ) : ℝ)) * γ := min_le_right _ _
      have hα_ge_kn : ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ ≤ α := by
        refine le_min hγcap ?_
        refine mul_le_mul_of_nonneg_right ?_ hγpos.le
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity) (by exact_mod_cast Nat.add_le_add_left hn'le k)
      have hα_le_γ : α ≤ γ := by
        refine hα_le_kn'.trans ?_
        have hdiv : (k : ℝ) / ((k + n' : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_add_right k n'
        nlinarith
      -- Verify the hypothesis of Statement VII for `Bbar` with `α` (Cases a, b, c of Kneser p. 477)!
      have hS_lb : ∀ x : ℕ, (countIcc (Bbar 0) 0 (x : ℤ) : ℝ) +
          ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) ≥ α * ((x : ℝ) + 1) := by
        intro x
        -- Helper: for `y : ℕ` with `(x₀ : ℤ) + (y : ℤ) < x₁`, `A' 0` alone has count ≥ `γ * (y + 1)`.
        have hcase_a_raw : ∀ y : ℕ, (x₀ : ℤ) + (y : ℤ) < x₁ →
            γ * ((y : ℝ) + 1) ≤ (countIcc (A' 0) (x₀ : ℤ) ((x₀ : ℤ) + (y : ℤ)) : ℝ) := by
          intro y hy
          have h := h27_I (x₀ + y) (Nat.le_add_right x₀ y)
          have hzeroI : ∑ j ∈ I, (countIcc (A' j.succ) (x₀ : ℤ) ((x₀ + y : ℕ) : ℤ) : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have h0c : countIcc (A' j.succ) (x₀ : ℤ) ((x₀ + y : ℕ) : ℤ) = 0 := by
              unfold countIcc
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro z hz hmem
              rcases Finset.mem_Icc.1 hz with ⟨hl, hr⟩
              have h1 := hxMin_least j hj z hmem hl
              have h2 := hj₁min j hj
              omega
            rw [h0c, Nat.cast_zero]
          rw [hzeroI, add_zero, Nat.cast_add, Nat.cast_add] at h
          linarith
        -- Helper for Case (b): for `x₁ - x₀ ≤ y < x₁ - x₀ + k`:
        have hcase_b_raw : ∀ y : ℕ, x₁ ≤ (x₀ : ℤ) + (y : ℤ) → (x₀ : ℤ) + (y : ℤ) < x₁ + (k : ℤ) →
            γ * ((x₁ : ℝ) - (x₀ : ℝ)) + (((x₀ : ℝ) + (y : ℝ)) - (x₁ : ℝ) + 1) ≤
              (countIcc (A' 0) (x₀ : ℤ) ((x₀ : ℤ) + (y : ℤ)) : ℝ) := by
          intro y hy1 hy2
          have hsp := countIcc_split (X := A' 0) (a := (x₀ : ℤ)) (c := x₁) (b := (x₀ : ℤ) + (y : ℤ))
            hx₁_ge hy1
          have hsecond : countIcc (A' 0) x₁ ((x₀ : ℤ) + (y : ℤ)) =
              ((x₀ : ℤ) + (y : ℤ) + 1 - x₁).toNat := by
            unfold countIcc
            have hEq : (Finset.Icc x₁ ((x₀ : ℤ) + (y : ℤ))).filter (· ∈ A' 0) =
                Finset.Icc x₁ ((x₀ : ℤ) + (y : ℤ)) := by
              rw [Finset.filter_eq_self]
              intro z hz
              rcases Finset.mem_Icc.1 hz with ⟨hl, hr⟩
              let r : ℕ := (z - x₁).toNat
              have hr_lt : r < k := by dsimp [r]; omega
              have hzEq : x₁ + (r : ℤ) = z := by dsimp [r]; omega
              rw [← hzEq]
              exact hA'abs j₁ x₁ hx₁_mem r hr_lt
            rw [hEq, Int.card_Icc]
          have hfirst : γ * ((x₁ : ℝ) - (x₀ : ℝ)) ≤ (countIcc (A' 0) (x₀ : ℤ) (x₁ - 1) : ℝ) := by
            by_cases heq : x₁ = (x₀ : ℤ)
            · simp [heq]
            · let y0 : ℕ := (x₁ - 1 - (x₀ : ℤ)).toNat
              have hy0_eq : (x₀ : ℤ) + (y0 : ℤ) = x₁ - 1 := by dsimp [y0]; omega
              have h := hcase_a_raw y0 (by omega)
              rw [hy0_eq] at h
              have hy0R : (y0 : ℝ) + 1 = (x₁ : ℝ) - (x₀ : ℝ) := by
                have hZ : ((y0 : ℤ) + 1 : ℤ) = x₁ - (x₀ : ℤ) := by omega
                have hR : (((y0 : ℤ) + 1 : ℤ) : ℝ) = ((x₁ - (x₀ : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
                push_cast at hR; exact hR
              rwa [hy0R] at h
          have hsecR : (countIcc (A' 0) x₁ ((x₀ : ℤ) + (y : ℤ)) : ℝ) =
              ((x₀ : ℝ) + (y : ℝ)) - (x₁ : ℝ) + 1 := by
            rw [hsecond]
            have hZ : (((x₀ : ℤ) + (y : ℤ) + 1 - x₁).toNat : ℤ) = (x₀ : ℤ) + (y : ℤ) + 1 - x₁ := by omega
            have hR : ((((x₀ : ℤ) + (y : ℤ) + 1 - x₁).toNat : ℤ) : ℝ) =
                (((x₀ : ℤ) + (y : ℤ) + 1 - x₁ : ℤ) : ℝ) := by exact_mod_cast hZ
            push_cast at hR; linarith
          have hspR : (countIcc (A' 0) (x₀ : ℤ) ((x₀ : ℤ) + (y : ℤ)) : ℝ) =
              (countIcc (A' 0) (x₀ : ℤ) (x₁ - 1) : ℝ) +
              (countIcc (A' 0) x₁ ((x₀ : ℤ) + (y : ℤ)) : ℝ) := by exact_mod_cast hsp
          linarith
        -- Now split `x` into Cases (a), (b), (c)!
        by_cases hxa : (x₀ : ℤ) + (x : ℤ) < x₁
        · -- Case (a)
          have h1 := hcase_a_raw x hxa
          rw [hBbar0_cnt x]
          have hsum_nn : 0 ≤ ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          have hmul : α * ((x : ℝ) + 1) ≤ γ * ((x : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hα_le_γ (by positivity)
          linarith
        · by_cases hxb : (x₀ : ℤ) + (x : ℤ) < x₁ + (k : ℤ)
          · -- Case (b)
            have h1 := hcase_b_raw x (by omega) hxb
            rw [hBbar0_cnt x]
            have hsum_nn : 0 ≤ ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
            have hd1_nn : 0 ≤ (x₁ : ℝ) - (x₀ : ℝ) := by
              have : (x₀ : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁_ge
              linarith
            have hd2_nn : 0 ≤ ((x₀ : ℝ) + (x : ℝ)) - (x₁ : ℝ) + 1 := by
              have : (x₁ : ℝ) ≤ (x₀ : ℝ) + (x : ℝ) := by exact_mod_cast (show x₁ ≤ (x₀ : ℤ) + (x : ℤ) by omega)
              linarith
            have hcomb : α * ((x : ℝ) + 1) ≤
                γ * ((x₁ : ℝ) - (x₀ : ℝ)) + (((x₀ : ℝ) + (x : ℝ)) - (x₁ : ℝ) + 1) := by
              have hsplit_x : (x : ℝ) + 1 = ((x₁ : ℝ) - (x₀ : ℝ)) + (((x₀ : ℝ) + (x : ℝ)) - (x₁ : ℝ) + 1) := by ring
              rw [hsplit_x, mul_add]
              exact add_le_add (mul_le_mul_of_nonneg_right hα_le_γ hd1_nn)
                (by nlinarith)
            linarith
          · -- Case (c): `x₀ + x ≥ x₁ + k`. Combine `S(x) ≥ k` and `S(x) ≥ γ(x + 1) - n'`.
            let y1 : ℕ := (x₁ - (x₀ : ℤ) + (k : ℤ) - 1).toNat
            have hy1_eq : (x₀ : ℤ) + (y1 : ℤ) = x₁ + (k : ℤ) - 1 := by dsimp [y1]; omega
            have hy1_le_x : y1 ≤ x := by dsimp [y1]; omega
            have hb_y1 := hcase_b_raw y1 (by omega) (by omega)
            have hSk : (k : ℝ) ≤ (countIcc (Bbar 0) 0 (x : ℤ) : ℝ) +
                ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) := by
              rw [hBbar0_cnt x]
              have hmono : (countIcc (A' 0) (x₀ : ℤ) ((x₀ : ℤ) + (y1 : ℤ)) : ℝ) ≤
                  (countIcc (A' 0) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ) := by
                exact_mod_cast countIcc_mono_right (by omega)
              have hsum_nn : 0 ≤ ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) :=
                Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
              have h1_nn : 0 ≤ γ * ((x₁ : ℝ) - (x₀ : ℝ)) := by
                have : (x₀ : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁_ge
                nlinarith
              have hy1R : ((x₀ : ℝ) + (y1 : ℝ)) - (x₁ : ℝ) + 1 = (k : ℝ) := by
                have hR : (((x₀ : ℤ) + (y1 : ℤ) : ℤ) : ℝ) = ((x₁ + (k : ℤ) - 1 : ℤ) : ℝ) :=
                  congrArg Int.cast hy1_eq
                simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hR
                linarith
              linarith
            have hSγ : γ * ((x : ℝ) + 1) - (n' : ℝ) ≤
                (countIcc (Bbar 0) 0 (x : ℤ) : ℝ) +
                ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) := by
              rw [hBbar0_cnt x]
              have h27x := h27_I (x₀ + x) (Nat.le_add_right x₀ x)
              have hsum_eqv : ∑ j ∈ I, (countIcc (A' j.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ) =
                  ∑ p : Fin n', (countIcc (A' (eqv p).1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ) := by
                rw [← Finset.sum_attach I]
                exact (Equiv.sum_comp eqv (fun u : I ↦
                  (countIcc (A' u.1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ))).symm
              have hsum_ge : (∑ p : Fin n', (countIcc (A' (eqv p).1.succ) (x₀ : ℤ) ((x₀ : ℤ) + (x : ℤ)) : ℝ)) -
                  (n' : ℝ) ≤ ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) := by
                have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hBbarp_ge p x
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one] at h1
                exact h1
              push_cast at h27x
              linarith
            -- Linear combination: `k * (γ(x+1) - n') + n' * k = k * γ * (x + 1)`!
            have hkn'_pos : (0 : ℝ) < ((k + n' : ℕ) : ℝ) := by positivity
            have hcomb : ((k : ℝ) / ((k + n' : ℕ) : ℝ)) * γ * ((x : ℝ) + 1) ≤
                (countIcc (Bbar 0) 0 (x : ℤ) : ℝ) +
                ∑ p : Fin n', (countIcc (Bbar p.succ) 1 (x : ℤ) : ℝ) := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hkn'_pos]
              push_cast
              have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg n'
              nlinarith
            have hαmul : α * ((x : ℝ) + 1) ≤ ((k : ℝ) / ((k + n' : ℕ) : ℝ)) * γ * ((x : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hα_le_kn' (by positivity)
            exact hαmul.trans hcomb
      -- Apply Statement VII to `Bbar`!
      have hVII := kneser_VII Bbar hBbar_nn hBbar_0s α hS_lb
      -- Shift `sysSum Bbar` back into `sysSum A'`!
      let shift : ℤ := (x₀ : ℤ) + ∑ p : Fin n', xMin (eqv p).1
      have hBbar_sub : ∀ z ∈ sysSum Bbar, z + shift ∈ sysSum A' := by
        rintro z ⟨f, hf, rfl⟩
        -- Build `g : Fin (n + 1) → ℤ` matching `f 0 + x₀` at `0`, `f p.succ + xMin (eqv p)` on `I`, `0` outside `I`.
        let g : Fin (n + 1) → ℤ := fun i ↦
          Fin.cases (f 0 + (x₀ : ℤ))
            (fun j ↦ if hj : j ∈ I then f (eqv.symm ⟨j, hj⟩).succ + xMin j else 0) i
        refine ⟨g, fun i ↦ ?_, ?_⟩
        · refine Fin.cases ?_ ?_ i
          · exact (hf 0).2
          · intro j
            dsimp [g]
            split_ifs with hj
            · have hfp := (hf (eqv.symm ⟨j, hj⟩).succ).2
              simpa using hfp
            · exact hA'0 j.succ
        · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          dsimp [g, shift]
          have hsum_I : ∑ j : Fin n, (if hj : j ∈ I then f (eqv.symm ⟨j, hj⟩).succ + xMin j else 0) =
              ∑ p : Fin n', (f p.succ + xMin (eqv p).1) := by
            rw [← Finset.sum_subset (Finset.subset_univ I) (fun j _ hj ↦ by simp [hj])]
            rw [← Finset.sum_attach I]
            exact (Equiv.sum_comp eqv (fun u : I ↦
              if hj : u.1 ∈ I then f (eqv.symm ⟨u.1, hj⟩).succ + xMin u.1 else 0)).symm.trans
              (Finset.sum_congr rfl fun p _ ↦ by simp [(eqv p).2])
          rw [hsum_I, Finset.sum_add_distrib]
          ring
      -- Now split on `α = 1` vs `α < 1`!
      by_cases hα1 : α = 1
      · have hev : EvAll (sysSum A') := by
          refine ⟨shift, fun z hz ↦ ?_⟩
          let x : ℕ := (z - shift).toNat
          have hxEq : (x : ℤ) + shift = z := by dsimp [x]; omega
          rw [← hxEq]
          apply hBbar_sub
          have hcnt := hVII x
          rw [hα1, one_mul] at hcnt
          have hfull : countIcc (sysSum Bbar) 0 (x : ℤ) = (Finset.Icc 0 (x : ℤ)).card := by
            have h1 : x + 1 ≤ countIcc (sysSum Bbar) 0 (x : ℤ) := by
              have : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
              exact_mod_cast (this.symm ▸ hcnt)
            have h2 : (Finset.Icc (0 : ℤ) (x : ℤ)).card = x + 1 := by simp [Int.card_Icc]
            have h3 := Finset.card_filter_le (Finset.Icc (0 : ℤ) (x : ℤ)) (· ∈ sysSum Bbar)
            change countIcc (sysSum Bbar) 0 (x : ℤ) ≤ _ at h3
            omega
          have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ∈ sysSum Bbar) _) hfull.ge
          have hxmem : (x : ℤ) ∈ (Finset.Icc 0 (x : ℤ)).filter (· ∈ sysSum Bbar) := by
            rw [hEq]; exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
          exact (Finset.mem_filter.1 hxmem).2
        exact ⟨fun _ ↦ hev, Or.inr hev⟩
      · refine ⟨fun hEq ↦ False.elim (hα1 (le_antisymm hα_le1 (hEq ▸ hα_ge_kn))), Or.inl ?_⟩
        have hdens_Bbar : α ≤ setDens (sysSum Bbar) := by
          refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
          have hlim : Tendsto (fun x : ℕ ↦ α - (1 : ℝ) / (x : ℝ)) atTop (nhds (α - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_div_nat 1)
          rw [sub_zero] at hlim
          refine le_liminf_of_le (setDens_cobddBelow _) ?_
          filter_upwards [hlim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with x hx1 hx2
          have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx2
          have hcnt := hVII x
          have hsp := countIcc_split (X := sysSum Bbar) (a := 0) (c := 1) (b := (x : ℤ))
            (by omega) (by omega)
          have h0le1 : countIcc (sysSum Bbar) 0 0 ≤ 1 := by
            have := countIcc_le_length (sysSum Bbar) 0 0; omega
          have h1 : α * (x : ℝ) - 1 ≤ (countIcc (sysSum Bbar) 1 (x : ℤ) : ℝ) := by
            have hspR : (countIcc (sysSum Bbar) 0 (x : ℤ) : ℝ) =
                (countIcc (sysSum Bbar) 0 0 : ℝ) + (countIcc (sysSum Bbar) 1 (x : ℤ) : ℝ) := by
              exact_mod_cast hsp
            have h0R : (countIcc (sysSum Bbar) 0 0 : ℝ) ≤ 1 := by exact_mod_cast h0le1
            have hαnn : 0 ≤ α := (by positivity : (0 : ℝ) ≤ ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ).trans hα_ge_kn
            nlinarith
          have h2 : α - 1 / (x : ℝ) ≤ (countIcc (sysSum Bbar) 1 (x : ℤ) : ℝ) / (x : ℝ) := by
            rw [le_div_iff₀ hxpos, sub_mul, one_div_mul_cancel hxpos.ne']
            exact h1
          exact hx1.le.trans h2
        have hdens_le : setDens (sysSum Bbar) ≤ setDens (sysSum A') := by
          have hsub' : sysSum Bbar ⊆ {z | z - (-shift) ∈ sysSum A'} := fun z hz ↦ by
            simpa [sub_neg_eq_add] using hBbar_sub z hz
          calc setDens (sysSum Bbar) ≤ setDens {z | z - (-shift) ∈ sysSum A'} := setDens_mono hsub'
            _ = setDens (sysSum A') := setDens_shift (sysSum A') (-shift)
        exact hα_ge_kn.trans (hdens_Bbar.trans hdens_le)
  -- Step 4: Conclude by considering whether `(k / (k + n)) * jointDens A' > 1` or `≤ 1`!
  by_cases hbig : 1 < ((k : ℝ) / ((k + n : ℕ) : ℝ)) * jointDens A'
  · -- Take `γ = (k + n) / k < jointDens A'` so `(k / (k + n)) * γ = 1`!
    let γ : ℝ := ((k + n : ℕ) : ℝ) / (k : ℝ)
    have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
    have hknposR : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by positivity
    have hγpos : 0 < γ := div_pos hknposR hkposR
    have hγprod : ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ = 1 := by dsimp [γ]; field_simp
    have hγlt : γ < jointDens A' := by
      have : ((k : ℝ) / ((k + n : ℕ) : ℝ)) * γ < ((k : ℝ) / ((k + n : ℕ) : ℝ)) * jointDens A' := by
        rw [hγprod]; exact hbig
      exact lt_of_mul_lt_mul_left this (by positivity)
    exact Or.inr ((hgamma_step γ hγpos hγlt hγprod.le).1 hγprod)
  · -- `((k : ℝ) / ((k + n : ℕ) : ℝ)) * jointDens A' ≤ 1`.
    push Not at hbig
    by_cases hev : EvAll (sysSum A')
    · exact Or.inr hev
    · left
      by_cases hjd0 : jointDens A' ≤ 0
      · have h0 := jointDens_nonneg A'
        have hEq : jointDens A' = 0 := le_antisymm hjd0 h0
        rw [hEq, mul_zero]; exact setDens_nonneg _
      · push Not at hjd0
        refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
        -- Pick `γ < jointDens A'` close enough to `jointDens A'` so `c ≤ (k / (k + n)) * γ`!
        let r : ℝ := (k : ℝ) / ((k + n : ℕ) : ℝ)
        have hrpos : 0 < r := by dsimp [r]; positivity
        let γ : ℝ := max (jointDens A' / 2) ((c / r + jointDens A') / 2)
        have hγpos : 0 < γ := lt_of_lt_of_le (half_pos hjd0) (le_max_left _ _)
        have hγlt : γ < jointDens A' := by
          refine max_lt (half_lt_self hjd0) ?_
          have : c / r < jointDens A' := (div_lt_iff₀ hrpos).2 (by dsimp [r]; linarith)
          linarith
        have hγcap : r * γ ≤ 1 := (mul_le_mul_of_nonneg_left hγlt.le hrpos.le).trans hbig
        rcases (hgamma_step γ hγpos hγlt hγcap).2 with hge | hev'
        · have hc_le : c ≤ r * γ := by
            have h1 : (c / r + jointDens A') / 2 ≤ γ := le_max_right _ _
            have h2 : c / r < jointDens A' := (div_lt_iff₀ hrpos).2 (by dsimp [r]; linarith)
            have h3 : c / r ≤ γ := by linarith
            exact ((div_le_iff₀ hrpos).1 h3).trans_eq (mul_comm _ _)
          exact hc_le.trans hge
        · exact absurd hev' hev

/-! ### Section 5: `setGcd`, `minDiff`, Hilfssatz 5, Hilfssatz 4, and Statement VI -/

/-- Union of the trailing sets `A 1 ∪ ⋯ ∪ A n`. -/
def unionSucc {n : ℕ} (A : Fin (n + 1) → Set ℤ) : Set ℤ :=
  ⋃ j : Fin n, A j.succ

/-- `HasNonzero S` means `S` contains some nonzero integer. -/
def HasNonzero (S : Set ℤ) : Prop :=
  ∃ z ∈ S, z ≠ 0

private lemma setGcd_ex {S : Set ℤ} (h : HasNonzero S) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ F : Finset ℤ, (∀ z ∈ F, z ∈ S) ∧ F.gcd Int.natAbs = d := by
  rcases h with ⟨z, hzS, hz0⟩
  exact ⟨z.natAbs, Int.natAbs_pos.2 hz0, {z}, by simp [hzS], by simp⟩

/-- Positive gcd of all elements of `S ⊆ ℤ` (when `HasNonzero S`, else `0`).
Defined as the smallest positive integer of the form `F.gcd Int.natAbs` over finite `F ⊆ S`
containing a nonzero element. -/
noncomputable def setGcd (S : Set ℤ) : ℕ :=
  open Classical in
  if h : HasNonzero S then Nat.find (setGcd_ex h) else 0

lemma setGcd_pos {S : Set ℤ} (h : HasNonzero S) : 1 ≤ setGcd S := by
  classical
  simp only [setGcd, dif_pos h]
  exact (Nat.find_spec (setGcd_ex h)).1

lemma setGcd_exists_finset {S : Set ℤ} (h : HasNonzero S) :
    ∃ F : Finset ℤ, (∀ z ∈ F, z ∈ S) ∧ F.gcd Int.natAbs = setGcd S := by
  classical
  simp only [setGcd, dif_pos h]
  exact (Nat.find_spec (setGcd_ex h)).2

lemma setGcd_dvd {S : Set ℤ} (h : HasNonzero S) {z : ℤ} (hz : z ∈ S) :
    (setGcd S : ℤ) ∣ z := by
  classical
  obtain ⟨F, hFS, hFgcd⟩ := setGcd_exists_finset h
  have hpos := setGcd_pos h
  let d := Nat.gcd z.natAbs (setGcd S)
  have hd_pos : 1 ≤ d := by
    have : 0 < d := Nat.gcd_pos_of_pos_right _ hpos
    omega
  have hd_le : d ≤ setGcd S := Nat.gcd_le_right _ hpos
  have hd_eq : d = setGcd S := by
    by_contra hne
    have hlt : d < setGcd S := by omega
    have hspec : 1 ≤ d ∧ ∃ F' : Finset ℤ, (∀ w ∈ F', w ∈ S) ∧ F'.gcd Int.natAbs = d := by
      refine ⟨hd_pos, insert z F, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw'
        · exact hz
        · exact hFS w hw'
      · rw [Finset.gcd_insert, hFgcd]; rfl
    simp only [setGcd, dif_pos h] at hlt
    exact Nat.find_min (setGcd_ex h) hlt hspec
  have hnat : setGcd S ∣ z.natAbs := by
    rw [← hd_eq]; exact Nat.gcd_dvd_left _ _
  exact Int.natCast_dvd.2 hnat

lemma setGcd_dvd_of_subset {S T : Set ℤ} (hS : HasNonzero S) (hST : S ⊆ T) :
    setGcd T ∣ setGcd S := by
  have hT : HasNonzero T := by rcases hS with ⟨z, hz, h0⟩; exact ⟨z, hST hz, h0⟩
  obtain ⟨F, hFS, hFgcd⟩ := setGcd_exists_finset hS
  rw [← hFgcd]
  refine Finset.dvd_gcd fun z hz ↦ ?_
  exact Int.natCast_dvd.1 (setGcd_dvd hT (hST (hFS z hz)))

lemma setGcd_le_of_subset {S T : Set ℤ} (hS : HasNonzero S) (hST : S ⊆ T) :
    setGcd T ≤ setGcd S :=
  Nat.le_of_dvd (setGcd_pos hS) (setGcd_dvd_of_subset hS hST)

/-- Bézout representation for `setGcd S`: `setGcd S = ∑ z ∈ F, c z * z` for a finite `F ⊆ S`. -/
lemma setGcd_bezout {S : Set ℤ} (h : HasNonzero S) :
    ∃ (F : Finset ℤ) (c : ℤ → ℤ), (∀ z ∈ F, z ∈ S) ∧ (setGcd S : ℤ) = ∑ z ∈ F, c z * z := by
  classical
  obtain ⟨F, hFS, hFgcd⟩ := setGcd_exists_finset h
  suffices ∀ G : Finset ℤ, ∃ c : ℤ → ℤ, ((G.gcd Int.natAbs : ℕ) : ℤ) = ∑ z ∈ G, c z * z by
    obtain ⟨c, hc⟩ := this F
    rw [hFgcd] at hc
    exact ⟨F, c, hFS, hc⟩
  intro G
  induction G using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_insert]
    let g := s.gcd Int.natAbs
    let u := Nat.gcdA a.natAbs g
    let v := Nat.gcdB a.natAbs g
    have hbez : (Nat.gcd a.natAbs g : ℤ) = (a.natAbs : ℤ) * u + (g : ℤ) * v := by
      simpa [mul_comm] using Nat.gcd_eq_gcd_ab a.natAbs g
    let sgn : ℤ := if 0 ≤ a then 1 else -1
    have hsgn : sgn * a = (a.natAbs : ℤ) := by
      dsimp [sgn]; split_ifs with ha
      · rw [one_mul, Int.natAbs_of_nonneg ha]
      · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega)]
    refine ⟨fun z ↦ if z = a then u * sgn else v * c z, ?_⟩
    rw [Finset.sum_insert has]
    dsimp only
    rw [if_pos rfl]
    have hrest : ∑ z ∈ s, (if z = a then u * sgn else v * c z) * z = v * ∑ z ∈ s, c z * z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hne : z ≠ a := fun hEq ↦ has (hEq ▸ hz)
      rw [if_neg hne]; ring
    rw [hrest, ← hc]
    change (Nat.gcd a.natAbs g : ℤ) = u * sgn * a + v * (g : ℤ)
    rw [hbez, ← hsgn]; ring

/-- Minimum positive difference `f(S) = min {c' - c | c, c' ∈ S, c < c'}` (when `0 ∈ S` and
`HasNonzero S`, else `0`). -/
noncomputable def minDiff (S : Set ℤ) : ℕ :=
  open Classical in
  if h : ∃ d : ℕ, 1 ≤ d ∧ ∃ c ∈ S, c + (d : ℤ) ∈ S then Nat.find h else 0

lemma hasPosDiff_of_zero_hasNonzero {S : Set ℤ} (h0 : (0 : ℤ) ∈ S) (h : HasNonzero S) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ c ∈ S, c + (d : ℤ) ∈ S := by
  rcases h with ⟨z, hzS, hz0⟩
  by_cases hpos : 0 < z
  · exact ⟨z.toNat, by omega, 0, h0, by simpa [Int.toNat_of_nonneg hpos.le] using hzS⟩
  · refine ⟨(-z).toNat, by omega, z, hzS, ?_⟩
    have : z + ((-z).toNat : ℤ) = 0 := by omega
    rwa [this]

lemma minDiff_spec {S : Set ℤ} (h0 : (0 : ℤ) ∈ S) (h : HasNonzero S) :
    1 ≤ minDiff S ∧ ∃ c ∈ S, c + (minDiff S : ℤ) ∈ S := by
  classical
  have hex := hasPosDiff_of_zero_hasNonzero h0 h
  simp only [minDiff, dif_pos hex]
  exact Nat.find_spec hex

lemma minDiff_le_diff {S : Set ℤ} (h0 : (0 : ℤ) ∈ S) (h : HasNonzero S)
    {c₁ c₂ : ℤ} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) (hlt : c₁ < c₂) :
    (minDiff S : ℤ) ≤ c₂ - c₁ := by
  classical
  have hex := hasPosDiff_of_zero_hasNonzero h0 h
  simp only [minDiff, dif_pos hex]
  have hd : 1 ≤ (c₂ - c₁).toNat ∧ ∃ c ∈ S, c + ((c₂ - c₁).toNat : ℤ) ∈ S := by
    refine ⟨by omega, c₁, hc₁, ?_⟩
    have : c₁ + ((c₂ - c₁).toNat : ℤ) = c₂ := by omega
    rwa [this]
  have hle := Nat.find_min' hex hd
  omega

lemma setGcd_le_minDiff {S : Set ℤ} (h0 : (0 : ℤ) ∈ S) (h : HasNonzero S) :
    setGcd S ≤ minDiff S := by
  obtain ⟨hf1, c, hc, hcf⟩ := minDiff_spec h0 h
  have hd1 := setGcd_dvd h hc
  have hd2 := setGcd_dvd h hcf
  have hd3 : (setGcd S : ℤ) ∣ (minDiff S : ℤ) := by
    simpa using dvd_sub hd2 hd1
  exact Nat.le_of_dvd hf1 (Int.ofNat_dvd.1 hd3)

lemma minDiff_mono_of_subset {S T : Set ℤ} (h0S : (0 : ℤ) ∈ S) (hS : HasNonzero S)
    (hST : S ⊆ T) : minDiff T ≤ minDiff S := by
  have h0T : (0 : ℤ) ∈ T := hST h0S
  have hT : HasNonzero T := by rcases hS with ⟨z, hz, h0⟩; exact ⟨z, hST hz, h0⟩
  obtain ⟨hf1, c, hc, hcf⟩ := minDiff_spec h0S hS
  have := minDiff_le_diff h0T hT (hST hc) (hST hcf) (by omega)
  omega

/-- Equation (18) of Kneser (1953): `countIcc (A' j.succ) 1 x ≤ x / f`, hence
`setDens (sysSum A') ≥ jointDens A' - n / f`. -/
lemma countIcc_le_div_minDiff {S : Set ℤ} (h0 : (0 : ℤ) ∈ S) (h : HasNonzero S) (x : ℕ) :
    countIcc S 1 (x : ℤ) * minDiff S ≤ x := by
  classical
  let f := minDiff S
  have hf1 : 1 ≤ f := (minDiff_spec h0 h).1
  let T := (Finset.Icc (1 : ℤ) (x : ℤ)).filter (· ∈ S)
  -- Each element `a ∈ T` maps into a disjoint block `(a - f, a] ⊆ [1, x]` of size `f`?
  -- Even simpler: map `(a, r) ∈ T × Fin f` to `a - r ∈ [1, x]` (since `a ≥ f` because `0 ∈ S` and `a > 0`)!
  have hge_f : ∀ a ∈ T, (f : ℤ) ≤ a := by
    intro a ha
    rcases Finset.mem_filter.1 ha with ⟨hI, haS⟩
    have := minDiff_le_diff h0 h h0 haS (by have := (Finset.mem_Icc.1 hI).1; omega)
    omega
  let φ : ℤ × Fin f → ℤ := fun p ↦ p.1 - (p.2.1 : ℤ)
  have hmap : (T ×ˢ (Finset.univ : Finset (Fin f))).image φ ⊆ Finset.Icc 1 (x : ℤ) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨⟨a, r⟩, hmem, rfl⟩
    rcases Finset.mem_product.1 hmem with ⟨haT, _⟩
    have haf := hge_f a haT
    have haI := Finset.mem_Icc.1 (Finset.mem_filter.1 haT).1
    exact Finset.mem_Icc.2 ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩
  have hinj : Set.InjOn φ ((T ×ˢ (Finset.univ : Finset (Fin f)) : Finset (ℤ × Fin f)) : Set (ℤ × Fin f)) := by
    rintro ⟨a₁, r₁⟩ h₁ ⟨a₂, r₂⟩ h₂ hEq
    have ha₁ := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 h₁)).1).2
    have ha₂ := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 h₂)).1).2
    change a₁ - (r₁.1 : ℤ) = a₂ - (r₂.1 : ℤ) at hEq
    have haEq : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := minDiff_le_diff h0 h ha₁ ha₂ hlt; omega
      · have := minDiff_le_diff h0 h ha₂ ha₁ hgt; omega
    subst haEq
    have hrZ : (r₁.1 : ℤ) = (r₂.1 : ℤ) := by linarith
    exact Prod.ext rfl (Fin.ext (Int.ofNat.inj hrZ))
  calc countIcc S 1 (x : ℤ) * f
      = (T ×ˢ (Finset.univ : Finset (Fin f))).card := by simp [countIcc, T]
    _ = ((T ×ˢ (Finset.univ : Finset (Fin f))).image φ).card :=
        (Finset.card_image_iff.2 hinj).symm
    _ ≤ (Finset.Icc (1 : ℤ) (x : ℤ)).card := Finset.card_le_card hmap
    _ = x := by simp [Int.card_Icc]

lemma dens_ge_jointDens_sub_div_minDiff {n : ℕ} (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i)
    (hU : HasNonzero (unionSucc A)) :
    setDens (sysSum A) ≥ jointDens A - (n : ℝ) / (minDiff (unionSucc A) : ℝ) := by
  have h0U : (0 : ℤ) ∈ unionSucc A := by
    by_cases hn0 : n = 0
    · exfalso; subst hn0
      rcases hU with ⟨z, hz, _⟩
      simp [unionSucc] at hz
    · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, h0 _⟩
  let f := minDiff (unionSucc A)
  have hf1 : 1 ≤ f := (minDiff_spec h0U hU).1
  have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.2 hf1
  have hA0_sub : A 0 ⊆ sysSum A := fun z hz ↦
    ⟨fun i ↦ Fin.cases z (fun _ ↦ 0) i, fun i ↦ Fin.cases hz (fun j ↦ h0 j.succ) i,
      by simp [Fin.sum_univ_succ]⟩
  refine le_trans ?_ (setDens_mono hA0_sub)
  -- For every `x ≥ 1`: `countIcc (A 0) 1 x / x ≥ (∑ i, countIcc (A i) 1 x) / x - n / f`.
  have hpt : ∀ x : ℕ, 1 ≤ x →
      (∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ) - (n : ℝ) / (f : ℝ) ≤
        (countIcc (A 0) 1 (x : ℤ) : ℝ) / (x : ℝ) := by
    intro x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx
    rw [Fin.sum_univ_succ, add_div]
    have htail : (∑ j : Fin n, (countIcc (A j.succ) 1 (x : ℤ) : ℝ)) / (x : ℝ) ≤ (n : ℝ) / (f : ℝ) := by
      have h1 : ∀ j : Fin n, (countIcc (A j.succ) 1 (x : ℤ) : ℝ) ≤ (x : ℝ) / (f : ℝ) := by
        intro j
        rw [le_div_iff₀ hfpos]
        have hsub : A j.succ ⊆ unionSucc A := fun z hz ↦ Set.mem_iUnion.2 ⟨j, hz⟩
        have hle := (Nat.mul_le_mul_right f (countIcc_mono_set hsub 1 x)).trans
          (countIcc_le_div_minDiff h0U hU x)
        exact_mod_cast hle
      calc (∑ j : Fin n, (countIcc (A j.succ) 1 (x : ℤ) : ℝ)) / (x : ℝ)
          ≤ (∑ _j : Fin n, (x : ℝ) / (f : ℝ)) / (x : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ h1 j) hxpos.le
        _ = ((n : ℝ) * ((x : ℝ) / (f : ℝ))) / (x : ℝ) := by simp
        _ = (n : ℝ) / (f : ℝ) := by field_simp
    linarith
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hev := eventually_lt_of_lt_liminf (by linarith : c + (n : ℝ) / (f : ℝ) < jointDens A)
    (jointDens_bddBelow A)
  refine le_liminf_of_le (setDens_cobddBelow (A 0)) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with x hx1 hx2
  have := hpt x hx2
  linarith

/-- **Hilfssatz 5 of Kneser (1953)** (pp. 479–480): under the hypotheses of VI and IX,
for any finite `E ⊆ A 0`, there exist a derived system `A'` and `z : ℤ` such that
`(E + z) ∪ (E + z + g) ⊆ A' 0`. -/
lemma kneser_hilfssatz5 {n g : ℕ} (_hg : 1 ≤ g) (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i)
    (hU_all : ∀ A', Derived A A' → HasNonzero (unionSucc A'))
    (hg_all : ∀ A', Derived A A' → setGcd (unionSucc A') = g)
    (hIX : ∃ Fmax : ℕ, ∀ A', Derived A A' → minDiff (unionSucc A') ≤ Fmax)
    (E : Finset ℤ) (hE : ∀ e ∈ E, e ∈ A 0) :
    ∃ (A' : Fin (n + 1) → Set ℤ) (z : ℤ), Derived A A' ∧
      (∀ e ∈ E, e + z ∈ A' 0) ∧ (∀ e ∈ E, e + z + (g : ℤ) ∈ A' 0) := by
  classical
  -- Step 1: Choose `A₁` derived from `A` maximizing `f = minDiff (unionSucc A₁)`.
  obtain ⟨Fmax, hFmax⟩ := hIX
  have hS_ne : ((Finset.range (Fmax + 1)).filter
      (fun d ↦ ∃ B, Derived A B ∧ minDiff (unionSucc B) = d)).Nonempty := by
    refine ⟨minDiff (unionSucc A), Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, A, derived_refl A, rfl⟩⟩
    exact Nat.lt_succ_of_le (hFmax A (derived_refl A))
  obtain ⟨f, hfmem, hfmax⟩ := Finset.exists_max_image _ id hS_ne
  obtain ⟨A₁, hDA₁, hfA₁⟩ := (Finset.mem_filter.1 hfmem).2
  have h0U₁ : (0 : ℤ) ∈ unionSucc A₁ := by
    by_cases hn0 : n = 0
    · exfalso; subst hn0; rcases hU_all A₁ hDA₁ with ⟨z, hz, _⟩; simp [unionSucc] at hz
    · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, derived_zero_mem hDA₁ h0 _⟩
  have hf1 : 1 ≤ f := by rw [← hfA₁]; exact (minDiff_spec h0U₁ (hU_all A₁ hDA₁)).1
  have hf_const : ∀ B, Derived A₁ B → minDiff (unionSucc B) = f := by
    intro B hDB
    have hAB := derived_trans hDA₁ hDB
    have hle : minDiff (unionSucc B) ≤ f := by
      have hmemB : minDiff (unionSucc B) ∈ (Finset.range (Fmax + 1)).filter
          (fun d ↦ ∃ B', Derived A B' ∧ minDiff (unionSucc B') = d) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hFmax B hAB)), B, hAB, rfl⟩
      exact hfmax _ hmemB
    have hge : f ≤ minDiff (unionSucc B) := by
      rw [← hfA₁]
      have h0UB : (0 : ℤ) ∈ unionSucc B := by
        by_cases hn0 : n = 0
        · exfalso; subst hn0; rcases hU_all B hAB with ⟨z, hz, _⟩; simp [unionSucc] at hz
        · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, derived_zero_mem hAB h0 _⟩
      have hsub : unionSucc B ⊆ unionSucc A₁ := fun z hz ↦ by
        rcases Set.mem_iUnion.1 hz with ⟨j, hj⟩
        exact Set.mem_iUnion.2 ⟨j, derived_succ_subset hDB j hj⟩
      exact minDiff_mono_of_subset h0UB (hU_all B hAB) hsub
    omega
  -- Step 2: Among derivations of `A₁`, choose `A₂` minimizing the number of residue classes mod `f`
  -- occupied by `unionSucc A₂`.
  let resSet (B : Fin (n + 1) → Set ℤ) : Finset ℕ :=
    (Finset.range f).filter (fun r ↦ ∃ x ∈ unionSucc B, x % (f : ℤ) = (r : ℤ))
  have hR_ne : ((Finset.range (f + 1)).filter
      (fun c ↦ ∃ B, Derived A₁ B ∧ (resSet B).card = c)).Nonempty := by
    refine ⟨(resSet A₁).card, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, A₁, derived_refl A₁, rfl⟩⟩
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  obtain ⟨rcard, hrmem, hrmin⟩ := Finset.exists_min_image _ id hR_ne
  obtain ⟨A₂, hDA₂, hrA₂⟩ := (Finset.mem_filter.1 hrmem).2
  have hres_const : ∀ B, Derived A₂ B → resSet B = resSet A₂ := by
    intro B hDB
    have hsub : resSet B ⊆ resSet A₂ := by
      intro r hr
      rcases Finset.mem_filter.1 hr with ⟨hrf, x, hxB, hmod⟩
      refine Finset.mem_filter.2 ⟨hrf, x, ?_, hmod⟩
      rcases Set.mem_iUnion.1 hxB with ⟨j, hj⟩
      exact Set.mem_iUnion.2 ⟨j, derived_succ_subset hDB j hj⟩
    have hge : rcard ≤ (resSet B).card := by
      have hAB := derived_trans hDA₂ hDB
      have hmemB : (resSet B).card ∈ (Finset.range (f + 1)).filter
          (fun c ↦ ∃ B', Derived A₁ B' ∧ (resSet B').card = c) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
          ((Finset.card_filter_le _ _).trans (by simp))), B, hAB, rfl⟩
      exact hrmin _ hmemB
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  -- Step 3: Express `g ≡ ∑_{i < s} c_i (mod f)` with each `c_i ∈ resSet A₂`!
  have hAA₂ : Derived A A₂ := derived_trans hDA₁ hDA₂
  have hU₂ : HasNonzero (unionSucc A₂) := hU_all A₂ hAA₂
  have hg₂ : setGcd (unionSucc A₂) = g := hg_all A₂ hAA₂
  obtain ⟨Fbez, cbez, hFbezU, hbezEq⟩ := setGcd_bezout hU₂
  rw [hg₂] at hbezEq
  -- For each `z ∈ Fbez`, replace `cbez z` by `(cbez z % f).toNat` and `z` by `(z % f).toNat ∈ resSet A₂`!
  have hclist_ex : ∀ G : Finset ℤ, (∀ z ∈ G, z ∈ unionSucc A₂) →
      ∃ L : List ℕ, (∀ r ∈ L, r ∈ resSet A₂) ∧
        ((L.sum : ℕ) : ℤ) ≡ ∑ z ∈ G, cbez z * z [ZMOD (f : ℤ)] := by
    intro G hG
    induction G using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert z s hzs ih =>
      obtain ⟨L, hLmem, hLsum⟩ := ih fun w hw ↦ hG w (Finset.mem_insert_of_mem hw)
      let m : ℕ := (cbez z % (f : ℤ)).toNat
      let r : ℕ := (z % (f : ℤ)).toNat
      have hzU : z ∈ unionSucc A₂ := hG z (Finset.mem_insert_self _ _)
      have hr_mem : r ∈ resSet A₂ := by
        have hnn : 0 ≤ z % (f : ℤ) := Int.emod_nonneg z (by omega)
        have hlt : z % (f : ℤ) < (f : ℤ) := Int.emod_lt_of_pos z (by omega)
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by dsimp [r]; omega), z, hzU, ?_⟩
        exact (Int.toNat_of_nonneg hnn).symm
      refine ⟨List.replicate m r ++ L, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with h1 | h2
        · rwa [List.eq_of_mem_replicate h1]
        · exact hLmem w h2
      · rw [List.sum_append, List.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
          Finset.sum_insert hzs]
        have hm_mod : (m : ℤ) ≡ cbez z [ZMOD (f : ℤ)] := by
          dsimp [m]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]; exact Int.mod_modEq _ _
        have hr_mod : (r : ℤ) ≡ z [ZMOD (f : ℤ)] := by
          dsimp [r]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]; exact Int.mod_modEq _ _
        exact (hm_mod.mul hr_mod).add hLsum
  obtain ⟨clist, hclist_mem, hclist_sum⟩ := hclist_ex Fbez hFbezU
  rw [← hbezEq] at hclist_sum
  -- Step 4: Iteratively apply equation (17) along `clist` to get `A*` derived from `A₂` and `S = g + k * f`
  -- with `E ⊆ A* 0` and `E + S ⊆ A* 0`!
  have hiter : ∀ (L : List ℕ), (∀ r ∈ L, r ∈ resSet A₂) →
      ∃ (Astar : Fin (n + 1) → Set ℤ) (S : ℤ),
        Derived A₂ Astar ∧ S ≡ (L.sum : ℤ) [ZMOD (f : ℤ)] ∧
        (∀ e ∈ E, e + S ∈ Astar 0) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨A₂, 0, derived_refl A₂, by simp, fun e he ↦ by simpa using derived_zero_subset hAA₂ (hE e he)⟩
    | cons r L' ih =>
      intro hL
      obtain ⟨B₁, S₁, hDB₁, hS₁mod, hB₁E⟩ := ih fun r' hr' ↦ hL r' (List.mem_cons_of_mem r hr')
      let Eshift : Finset ℤ := E.image (fun e ↦ e + S₁)
      have hEshift : ∀ u ∈ Eshift, u ∈ B₁ 0 := by
        intro u hu; rcases Finset.mem_image.1 hu with ⟨e, he, rfl⟩; exact hB₁E e he
      obtain ⟨B₂, hDB₂, hAbs₂⟩ := derived_absorb_finset B₁ Eshift hEshift
      have hA₂B₂ : Derived A₂ B₂ := derived_trans hDB₁ hDB₂
      have hr_in : r ∈ resSet B₂ := by
        rw [hres_const B₂ hA₂B₂]; exact hL r (List.mem_cons_self ..)
      obtain ⟨x, hxU, hxmod⟩ := (Finset.mem_filter.1 hr_in).2
      rcases Set.mem_iUnion.1 hxU with ⟨j, hj⟩
      refine ⟨B₂, S₁ + x, hA₂B₂, ?_, fun e he ↦ ?_⟩
      · have hx_eq : x ≡ (r : ℤ) [ZMOD (f : ℤ)] := by
          rw [Int.ModEq, hxmod, Int.emod_eq_of_lt (by omega) (by have := Finset.mem_range.1 (Finset.mem_filter.1 hr_in).1; omega)]
        rw [List.sum_cons, Nat.cast_add, add_comm (r : ℤ)]
        exact hS₁mod.add hx_eq
      · have := hAbs₂ j x hj (e + S₁) (Finset.mem_image.2 ⟨e, he, rfl⟩)
        have hEq : x + (e + S₁) = e + (S₁ + x) := by ring
        rwa [hEq] at this
  obtain ⟨Astar, S, hDAstar, hSmod, hAstar_shift⟩ := hiter clist hclist_mem
  have hSmod_g : S ≡ (g : ℤ) [ZMOD (f : ℤ)] := hSmod.trans hclist_sum
  have hdvd : (f : ℤ) ∣ S - (g : ℤ) := Int.modEq_iff_dvd.1 hSmod_g.symm
  obtain ⟨k0, hk0⟩ := hdvd
  have hS_eq : S = (g : ℤ) + (f : ℤ) * k0 := by omega
  -- Step 5: Eliminate `|k0|` by induction on `k0.natAbs`!
  suffices helim : ∀ (m : ℕ) (k : ℤ) (B : Fin (n + 1) → Set ℤ) (z₀ : ℤ),
      k.natAbs = m → Derived A₂ B →
      (∀ e ∈ E, e + z₀ ∈ B 0) → (∀ e ∈ E, e + z₀ + (g : ℤ) + k * (f : ℤ) ∈ B 0) →
      ∃ (B' : Fin (n + 1) → Set ℤ) (z : ℤ), Derived A₂ B' ∧
        (∀ e ∈ E, e + z ∈ B' 0) ∧ (∀ e ∈ E, e + z + (g : ℤ) ∈ B' 0) by
    obtain ⟨B', z, hDB', hz1, hz2⟩ := helim k0.natAbs k0 Astar 0 rfl hDAstar
      (fun e he ↦ by simpa using derived_zero_subset (derived_trans hAA₂ hDAstar) (hE e he))
      (fun e he ↦ by
        have := hAstar_shift e he
        have hEq : e + 0 + (g : ℤ) + k0 * (f : ℤ) = e + S := by rw [hS_eq]; ring
        rwa [hEq])
    exact ⟨B', z, derived_trans hAA₂ hDB', hz1, hz2⟩
  intro m
  induction m with
  | zero =>
    intro k B z₀ hk0' hDB h1 h2
    have hkeq : k = 0 := Int.natAbs_eq_zero.1 hk0'
    subst hkeq
    exact ⟨B, z₀, hDB, h1, by simpa using h2⟩
  | succ m ih =>
    intro k B z₀ hkm hDB h1 h2
    let Eall : Finset ℤ := E.image (fun e ↦ e + z₀) ∪ E.image (fun e ↦ e + z₀ + (g : ℤ) + k * (f : ℤ))
    have hEall : ∀ u ∈ Eall, u ∈ B 0 := by
      intro u hu
      rcases Finset.mem_union.1 hu with hL | hR
      · rcases Finset.mem_image.1 hL with ⟨e, he, rfl⟩; exact h1 e he
      · rcases Finset.mem_image.1 hR with ⟨e, he, rfl⟩; exact h2 e he
    obtain ⟨B', hDB', hAbsB'⟩ := derived_absorb_finset B Eall hEall
    have hA₂B' : Derived A₂ B' := derived_trans hDB hDB'
    have hA₁B' : Derived A₁ B' := derived_trans hDA₂ hA₂B'
    have hAB' : Derived A B' := derived_trans hDA₁ hA₁B'
    have h0UB' : (0 : ℤ) ∈ unionSucc B' := by
      by_cases hn0 : n = 0
      · exfalso; subst hn0; rcases hU_all B' hAB' with ⟨z, hz, _⟩; simp [unionSucc] at hz
      · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, derived_zero_mem hAB' h0 _⟩
    have hfB' : minDiff (unionSucc B') = f := hf_const B' hA₁B'
    obtain ⟨_, y, hyU, hyfU⟩ := minDiff_spec h0UB' (hU_all B' hAB')
    rw [hfB'] at hyfU
    rcases Set.mem_iUnion.1 hyU with ⟨jy, hjy⟩
    rcases Set.mem_iUnion.1 hyfU with ⟨jyf, hjyf⟩
    by_cases hkpos : 0 < k
    · -- Reduce `k → k - 1`, `z₀ → z₀ + y + f`!
      refine ih (k - 1) B' (z₀ + y + (f : ℤ)) (by omega) hA₂B' ?_ ?_
      · intro e he
        have := hAbsB' jyf (y + (f : ℤ)) hjyf (e + z₀)
          (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
        have hEq : y + (f : ℤ) + (e + z₀) = e + (z₀ + y + (f : ℤ)) := by ring
        rwa [hEq] at this
      · intro e he
        have := hAbsB' jy y hjy (e + z₀ + (g : ℤ) + k * (f : ℤ))
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
        have hEq : y + (e + z₀ + (g : ℤ) + k * (f : ℤ)) =
            e + (z₀ + y + (f : ℤ)) + (g : ℤ) + (k - 1) * (f : ℤ) := by ring
        rwa [hEq] at this
    · -- `k < 0`: reduce `k → k + 1`, `z₀ → z₀ + y`!
      have hkneg : k < 0 := by omega
      refine ih (k + 1) B' (z₀ + y) (by omega) hA₂B' ?_ ?_
      · intro e he
        have := hAbsB' jy y hjy (e + z₀)
          (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
        have hEq : y + (e + z₀) = e + (z₀ + y) := by ring
        rwa [hEq] at this
      · intro e he
        have := hAbsB' jyf (y + (f : ℤ)) hjyf (e + z₀ + (g : ℤ) + k * (f : ℤ))
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, rfl⟩))
        have hEq : y + (f : ℤ) + (e + z₀ + (g : ℤ) + k * (f : ℤ)) =
            e + (z₀ + y) + (g : ℤ) + (k + 1) * (f : ℤ) := by ring
        rwa [hEq] at this

/-- **Hilfssatz 4 of Kneser (1953)** (pp. 478–479): for every `l ≥ 1`, there is a derived
system `A'` whose `A' 0` contains `l * g` consecutive integers. -/
lemma kneser_hilfssatz4 {n g : ℕ} (hg : 1 ≤ g) (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i)
    (hconsec : ∃ a₀ : ℤ, ∀ j : ℕ, j < g → a₀ + (j : ℤ) ∈ A 0)
    (hU_all : ∀ A', Derived A A' → HasNonzero (unionSucc A'))
    (hg_all : ∀ A', Derived A A' → setGcd (unionSucc A') = g)
    (hIX : ∃ Fmax : ℕ, ∀ A', Derived A A' → minDiff (unionSucc A') ≤ Fmax) :
    ∀ l : ℕ, 1 ≤ l → ∃ A', Derived A A' ∧ ∃ a : ℤ, ∀ j : ℕ, j < l * g → a + (j : ℤ) ∈ A' 0 := by
  classical
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases hl0 : l = 0
    · subst hl0
      simpa using ⟨A, derived_refl A, hconsec⟩
    · obtain ⟨A₁, hDA₁, a₁, ha₁⟩ := ih (by omega)
      let E : Finset ℤ := (Finset.range (l * g)).image (fun j : ℕ ↦ a₁ + (j : ℤ))
      have hE : ∀ e ∈ E, e ∈ A₁ 0 := by
        intro e he; rcases Finset.mem_image.1 he with ⟨j, hj, rfl⟩; exact ha₁ j (Finset.mem_range.1 hj)
      obtain ⟨A₂, z, hDA₂, hz1, hz2⟩ := kneser_hilfssatz5 hg A₁
        (derived_zero_mem hDA₁ h0)
        (fun B hDB ↦ hU_all B (derived_trans hDA₁ hDB))
        (fun B hDB ↦ hg_all B (derived_trans hDA₁ hDB))
        (by rcases hIX with ⟨F, hF⟩; exact ⟨F, fun B hDB ↦ hF B (derived_trans hDA₁ hDB)⟩)
        E hE
      refine ⟨A₂, derived_trans hDA₁ hDA₂, a₁ + z, fun j hj ↦ ?_⟩
      by_cases hjlt : j < l * g
      · have := hz1 (a₁ + (j : ℤ)) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjlt, rfl⟩)
        have hEq : a₁ + (j : ℤ) + z = a₁ + z + (j : ℤ) := by ring
        rwa [hEq] at this
      · have hjge : g ≤ j := by
          have : 1 ≤ l := by omega
          have : g ≤ l * g := Nat.le_mul_of_pos_left g this
          omega
        have hj'lt : j - g < l * g := by
          have : (l + 1) * g = l * g + g := by ring
          omega
        have := hz2 (a₁ + ((j - g : ℕ) : ℤ))
          (Finset.mem_image.2 ⟨j - g, Finset.mem_range.2 hj'lt, rfl⟩)
        have hEq : a₁ + ((j - g : ℕ) : ℤ) + z + (g : ℤ) = a₁ + z + (j : ℤ) := by
          have : ((j - g : ℕ) : ℤ) + (g : ℤ) = (j : ℤ) := by omega
          linarith
        rwa [hEq] at this

/-- **Statement VI of Kneser (1953)** (pp. 474, 478–479). -/
theorem kneser_VI {n g : ℕ} (hg : 1 ≤ g) (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i)
    (hconsec : ∃ a₀ : ℤ, ∀ j : ℕ, j < g → a₀ + (j : ℤ) ∈ A 0)
    (hU_all : ∀ A', Derived A A' → HasNonzero (unionSucc A'))
    (hg_all : ∀ A', Derived A A' → setGcd (unionSucc A') = g)
    (hIX : ∃ Fmax : ℕ, ∀ A', Derived A A' → minDiff (unionSucc A') ≤ Fmax) :
    setDens (sysSum A) ≥ jointDens A ∨ EvAll (sysSum A) := by
  by_cases hev : EvAll (sysSum A)
  · exact Or.inr hev
  · left
    -- For every `l ≥ 1`, Hilfssatz 4 + Statement VIII give `setDens (sysSum A) ≥ (l*g / (l*g + n)) * jointDens A`.
    have hfor_l : ∀ l : ℕ, 1 ≤ l →
        ((l * g : ℕ) : ℝ) / (((l * g + n : ℕ) : ℝ)) * jointDens A ≤ setDens (sysSum A) := by
      intro l hl
      obtain ⟨A', hDA', hconsec'⟩ := kneser_hilfssatz4 hg A h0 hconsec hU_all hg_all hIX l hl
      have hlg1 : 1 ≤ l * g := Nat.mul_pos hl hg
      rcases kneser_VIII hlg1 A' (derived_zero_mem hDA' h0) hconsec' with hdens' | hev'
      · rw [derived_jointDens_eq hDA'] at hdens'
        exact hdens'.trans (setDens_mono (derived_sysSum_subset hDA'))
      · exfalso
        apply hev
        rcases hev' with ⟨M, hM⟩
        exact ⟨M, fun z hz ↦ derived_sysSum_subset hDA' (hM z hz)⟩
    -- Let `l → ∞`!
    have hlim : Tendsto (fun l : ℕ ↦ ((l * g : ℕ) : ℝ) / ((l * g + n : ℕ) : ℝ) * jointDens A)
        atTop (nhds (1 * jointDens A)) := by
      refine Tendsto.mul_const (jointDens A) ?_
      have h1 : Tendsto (fun l : ℕ ↦ 1 - (n : ℝ) / ((l * g + n : ℕ) : ℝ)) atTop (nhds (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        refine tendsto_natCast_atTop_atTop.comp ?_
        refine tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun l hl ↦ ?_⟩
        have : l ≤ l * g := Nat.le_mul_of_pos_right l hg
        omega
      rw [sub_zero] at h1
      refine h1.congr' (eventually_atTop.2 ⟨1, fun l hl ↦ ?_⟩)
      have hpos : ((l * g + n : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ l * g := Nat.mul_pos hl hg
        positivity
      push_cast; field_simp; ring
    rw [one_mul] at hlim
    exact le_of_tendsto hlim (eventually_atTop.2 ⟨1, hfor_l⟩)

/-! ### Section 6: Reduction V → VI, Statement IV, and `kneser_supercritical_ap` -/

/-- Helper: counting a scaled & shifted set `{g * c + r | c ∈ C}` in `[1, g * x]` equals
`countIcc C 1 x` up to `O(1)`. -/
lemma countIcc_scale_shift_diff_le (C : Set ℤ) (g : ℕ) (hg : 1 ≤ g) (r : ℤ) (x : ℕ) :
    ((countIcc {z | ∃ c ∈ C, (g : ℤ) * c + r = z} 1 ((g * x : ℕ) : ℤ) : ℤ) -
      (countIcc C 1 (x : ℤ) : ℤ)).natAbs ≤ 2 * (r.natAbs + g + 1) := by
  classical
  let Y : Set ℤ := {z | ∃ c ∈ C, (g : ℤ) * c + r = z}
  -- Biject `Y ∩ [1, g * x]` with `C ∩ [lo, hi]` where `lo = ⌈(1 - r) / g⌉`, `hi = ⌊(g * x - r) / g⌋`!
  -- Specifically, `c ∈ C` satisfies `1 ≤ g * c + r ≤ g * x` iff `1 - r ≤ g * c ≤ g * x - r`.
  -- Compare `S₁ = {c ∈ C | 1 ≤ g * c + r ≤ g * x}` with `S₂ = {c ∈ C | 1 ≤ c ≤ x}`!
  let lo : ℤ := 1 - (r.natAbs : ℤ) - (g : ℤ)
  let hi : ℤ := (x : ℤ) + (r.natAbs : ℤ) + (g : ℤ)
  let S₁ : Finset ℤ := (Finset.Icc lo hi).filter (fun c ↦ c ∈ C ∧ 1 ≤ (g : ℤ) * c + r ∧ (g : ℤ) * c + r ≤ (g * x : ℕ))
  let S₂ : Finset ℤ := (Finset.Icc 1 (x : ℤ)).filter (· ∈ C)
  have hcardY : countIcc Y 1 ((g * x : ℕ) : ℤ) = S₁.card := by
    unfold countIcc
    refine Finset.card_bij (fun z hz ↦ (z - r) / (g : ℤ)) ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.1 hz with ⟨hI, c, hcC, rfl⟩
      rcases Finset.mem_Icc.1 hI with ⟨h1, h2⟩
      have hdiv : ((g : ℤ) * c + r - r) / (g : ℤ) = c := by
        rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel_left c (by omega)
      rw [hdiv]
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hcC, h1, h2⟩
      · -- `lo ≤ c`: since `1 - r ≤ g * c` and `g ≥ 1`
        have hgc : (g : ℤ) * lo ≤ (g : ℤ) * c := by
          dsimp [lo]; nlinarith [Int.le_natAbs (a := r), neg_le_abs r, Int.abs_eq_natAbs r]
        nlinarith
      · -- `c ≤ hi`: since `g * c ≤ g * x - r` and `g ≥ 1`
        have hgc : (g : ℤ) * c ≤ (g : ℤ) * hi := by
          dsimp [hi]; push_cast at h2; nlinarith [Int.le_natAbs (a := r), neg_le_abs r, Int.abs_eq_natAbs r]
        nlinarith
    · intro z₁ hz₁ z₂ hz₂ hEq
      rcases (Finset.mem_filter.1 hz₁).2 with ⟨c₁, _, rfl⟩
      rcases (Finset.mem_filter.1 hz₂).2 with ⟨c₂, _, rfl⟩
      have h1 : ((g : ℤ) * c₁ + r - r) / (g : ℤ) = c₁ := by
        rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel_left c₁ (by omega)
      have h2 : ((g : ℤ) * c₂ + r - r) / (g : ℤ) = c₂ := by
        rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel_left c₂ (by omega)
      rw [h1, h2] at hEq; subst hEq; rfl
    · intro c hc
      rcases Finset.mem_filter.1 hc with ⟨_, hcC, h1, h2⟩
      refine ⟨(g : ℤ) * c + r, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, c, hcC, rfl⟩, ?_⟩
      rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel_left c (by omega)
  have h1 : S₁.card ≤ S₂.card + (S₁ \ S₂).card := card_le_add_sdiff S₁ S₂
  have h2 : S₂.card ≤ S₁.card + (S₂ \ S₁).card := card_le_add_sdiff S₂ S₁
  have hs1 : (S₁ \ S₂).card ≤ 2 * (r.natAbs + g + 1) := by
    have hsub : S₁ \ S₂ ⊆ Finset.Icc lo 0 ∪ Finset.Icc ((x : ℤ) + 1) hi := by
      intro c hc
      rcases Finset.mem_sdiff.1 hc with ⟨hc1, hc2⟩
      rcases Finset.mem_filter.1 hc1 with ⟨hI1, hcC, _, _⟩
      rcases Finset.mem_Icc.1 hI1 with ⟨hl, hr⟩
      have hnot : ¬ (1 ≤ c ∧ c ≤ (x : ℤ)) := fun h ↦ hc2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h, hcC⟩)
      by_cases hc0 : c ≤ 0
      · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hl, hc0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, hr⟩)
    calc (S₁ \ S₂).card ≤ (Finset.Icc lo 0 ∪ Finset.Icc ((x : ℤ) + 1) hi).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc lo 0).card + (Finset.Icc ((x : ℤ) + 1) hi).card := Finset.card_union_le _ _
      _ ≤ 2 * (r.natAbs + g + 1) := by dsimp [lo, hi]; rw [Int.card_Icc, Int.card_Icc]; omega
  have hs2 : (S₂ \ S₁).card ≤ 2 * (r.natAbs + g + 1) := by
    have hsub : S₂ \ S₁ ⊆ Finset.Icc 1 (r.natAbs + 1 : ℤ) ∪
        Finset.Icc ((x : ℤ) - (r.natAbs : ℤ) - 1) (x : ℤ) := by
      intro c hc
      rcases Finset.mem_sdiff.1 hc with ⟨hc2, hc1⟩
      rcases Finset.mem_filter.1 hc2 with ⟨hI2, hcC⟩
      rcases Finset.mem_Icc.1 hI2 with ⟨h1c, hcx⟩
      have hnot : ¬ (1 ≤ (g : ℤ) * c + r ∧ (g : ℤ) * c + r ≤ (g * x : ℕ)) := by
        intro hbad
        apply hc1
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by dsimp [lo]; omega, by dsimp [hi]; omega⟩,
          hcC, hbad.1, hbad.2⟩
      by_cases hlt : (g : ℤ) * c + r < 1
      · refine Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨h1c, ?_⟩)
        have hle : (g : ℤ) * c ≤ (r.natAbs : ℤ) := by
          have : -r ≤ (r.natAbs : ℤ) := by omega
          omega
        nlinarith
      · refine Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨?_, hcx⟩)
        push Not at hlt
        have hgt : ((g * x : ℕ) : ℤ) < (g : ℤ) * c + r := by omega
        push_cast at hgt
        have hle : (g : ℤ) * ((x : ℤ) - c) < (r.natAbs : ℤ) := by
          have : r ≤ (r.natAbs : ℤ) := by omega
          nlinarith
        nlinarith
    calc (S₂ \ S₁).card ≤ (Finset.Icc 1 (r.natAbs + 1 : ℤ) ∪
          Finset.Icc ((x : ℤ) - (r.natAbs : ℤ) - 1) (x : ℤ)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (r.natAbs + 1 : ℤ)).card +
          (Finset.Icc ((x : ℤ) - (r.natAbs : ℤ) - 1) (x : ℤ)).card := Finset.card_union_le _ _
      _ ≤ 2 * (r.natAbs + g + 1) := by rw [Int.card_Icc, Int.card_Icc]; omega
  rw [hcardY]
  change ((S₁.card : ℤ) - (S₂.card : ℤ)).natAbs ≤ 2 * (r.natAbs + g + 1)
  omega

/-- **Statement V of Kneser (1953)** (pp. 471–474): reduction to Statement VI by compressing
the `h` nonempty residue classes of `A 0` modulo `g`. -/
theorem kneser_V {n g : ℕ} (hg : 1 ≤ g) (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i)
    (hU_all : ∀ A', Derived A A' → HasNonzero (unionSucc A'))
    (hg_all : ∀ A', Derived A A' → setGcd (unionSucc A') = g)
    (hIX : ∃ Fmax : ℕ, ∀ A', Derived A A' → minDiff (unionSucc A') ≤ Fmax) :
    setDens (sysSum A) ≥ jointDens A ∨ EvEq (periodicHull (sysSum A) g) (sysSum A) := by
  classical
  -- Step 1: Decompose `A j.succ = g * D j` and `A 0 = ⋃_{μ : Fin h} (g * C μ + r μ)`.
  have hAg_dvd : ∀ (j : Fin n), ∀ z ∈ A j.succ, (g : ℤ) ∣ z := by
    intro j z hz
    have hU := hU_all A (derived_refl A)
    have hEq := hg_all A (derived_refl A)
    rw [← hEq]
    exact setGcd_dvd hU (Set.mem_iUnion.2 ⟨j, hz⟩)
  let Rset : Finset ℕ := (Finset.range g).filter (fun u ↦ ∃ a ∈ A 0, a % (g : ℤ) = (u : ℤ))
  have hRne : Rset.Nonempty := by
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hg, 0, h0 0, by simp⟩⟩
  let h : ℕ := Rset.card
  have hh1 : 1 ≤ h := Finset.card_pos.2 hRne
  have hhg : h ≤ g := (Finset.card_filter_le _ _).trans (by simp)
  let eqv : Fin h ≃ Rset := (Fintype.equivFinOfCardEq (by simp [h])).symm
  -- Pick a representative `r μ ∈ A 0` for each occupied residue class `eqv μ`!
  have hr_ex : ∀ μ : Fin h, ∃ a ∈ A 0, a % (g : ℤ) = ((eqv μ).1 : ℤ) := fun μ ↦
    (Finset.mem_filter.1 (eqv μ).2).2
  let r : Fin h → ℤ := fun μ ↦ Classical.choose (hr_ex μ)
  have hr_mem : ∀ μ : Fin h, r μ ∈ A 0 := fun μ ↦ (Classical.choose_spec (hr_ex μ)).1
  have hr_mod : ∀ μ : Fin h, r μ % (g : ℤ) = ((eqv μ).1 : ℤ) := fun μ ↦
    (Classical.choose_spec (hr_ex μ)).2
  have hr_mod_lt : ∀ μ : Fin h, (eqv μ).1 < g := fun μ ↦
    Finset.mem_range.1 (Finset.mem_filter.1 (eqv μ).2).1
  have hr_ne_mod : ∀ μ₁ μ₂ : Fin h, μ₁ ≠ μ₂ → ¬ ((g : ℤ) ∣ r μ₁ - r μ₂) := by
    intro μ₁ μ₂ hne hdvd
    have hmodEq : r μ₁ % (g : ℤ) = r μ₂ % (g : ℤ) := Int.modEq_iff_dvd.2 (dvd_sub_comm.1 hdvd)
    rw [hr_mod μ₁, hr_mod μ₂] at hmodEq
    have hval : (eqv μ₁).1 = (eqv μ₂).1 := by omega
    exact hne (eqv.injective (Subtype.ext hval))
  -- Define `C μ = {c | g * c + r μ ∈ A 0}` and `D j = {d | g * d ∈ A j.succ}`!
  let C : Fin h → Set ℤ := fun μ ↦ {c | (g : ℤ) * c + r μ ∈ A 0}
  let D : Fin n → Set ℤ := fun j ↦ {d | (g : ℤ) * d ∈ A j.succ}
  have hC0 : ∀ μ, (0 : ℤ) ∈ C μ := fun μ ↦ by simp [C, hr_mem μ]
  have hD0 : ∀ j, (0 : ℤ) ∈ D j := fun j ↦ by simp [D, h0 j.succ]
  -- Define the compressed system `B` with modulus `h` (eq. (21) shifted by `-1`):
  -- `B 0 = ⋃_{μ : Fin h} {h * c + μ | c ∈ C μ}`, `B j.succ = {h * d | d ∈ D j}`.
  let mkA (C' : Fin h → Set ℤ) (D' : Fin n → Set ℤ) : Fin (n + 1) → Set ℤ := fun i ↦
    Fin.cases (⋃ μ : Fin h, {z | ∃ c ∈ C' μ, (g : ℤ) * c + r μ = z})
      (fun j ↦ {z | ∃ d ∈ D' j, (g : ℤ) * d = z}) i
  let mkB (C' : Fin h → Set ℤ) (D' : Fin n → Set ℤ) : Fin (n + 1) → Set ℤ := fun i ↦
    Fin.cases (⋃ μ : Fin h, {z | ∃ c ∈ C' μ, (h : ℤ) * c + (μ.1 : ℤ) = z})
      (fun j ↦ {z | ∃ d ∈ D' j, (h : ℤ) * d = z}) i
  have hA_eq : A = mkA C D := by
    funext i
    refine Fin.cases ?_ ?_ i
    · ext z; simp only [mkA, Fin.cases_zero, Set.mem_iUnion, Set.mem_ofPred_eq, C]
      constructor
      · intro hzA
        let u : ℕ := (z % (g : ℤ)).toNat
        have hu_nn : 0 ≤ z % (g : ℤ) := Int.emod_nonneg z (by omega)
        have hu_lt : z % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos z (by omega)
        have hu_mem : u ∈ Rset := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), z, hzA,
          (Int.toNat_of_nonneg hu_nn).symm⟩
        let μ : Fin h := eqv.symm ⟨u, hu_mem⟩
        have hmod : z % (g : ℤ) = r μ % (g : ℤ) := by
          rw [hr_mod μ]; simp [μ, u, Int.toNat_of_nonneg hu_nn]
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hmod.symm
        refine ⟨μ, c, ?_, by omega⟩
        have : (g : ℤ) * c + r μ = z := by omega
        rwa [this]
      · rintro ⟨μ, c, hc, rfl⟩; exact hc
    · intro j; ext z; simp only [mkA, Fin.cases_succ, Set.mem_ofPred_eq, D]
      constructor
      · intro hzA
        obtain ⟨d, hd⟩ := hAg_dvd j z hzA
        exact ⟨d, by rwa [← hd], hd.symm⟩
      · rintro ⟨d, hd, rfl⟩; exact hd
  let B : Fin (n + 1) → Set ℤ := mkB C D
  have hB0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ B i := fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · exact Set.mem_iUnion.2 ⟨⟨0, hh1⟩, 0, hC0 _, by simp⟩
    · intro j; exact ⟨0, hD0 j, by simp⟩
  have hBconsec : ∃ a₀ : ℤ, ∀ j : ℕ, j < h → a₀ + (j : ℤ) ∈ B 0 := by
    refine ⟨0, fun j hj ↦ ?_⟩
    exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, 0, hC0 _, by simp⟩
  -- Step 2: Bijection of derivations between `mkB C D` and `mkA C D` (Kneser p. 473)!
  have hB_to_A : ∀ B', Derived B B' →
      ∃ (C' : Fin h → Set ℤ) (D' : Fin n → Set ℤ),
        B' = mkB C' D' ∧ Derived A (mkA C' D') := by
    intro B' hDB'
    induction hDB' with
    | refl => exact ⟨C, D, rfl, by rw [hA_eq]; exact derived_refl _⟩
    | tail _ hstep ih =>
      rcases ih with ⟨C', D', rfl, hDA'⟩
      rcases hstep with ⟨k, e, he, rfl⟩
      -- `e ∈ mkB C' D' 0`, so `e = h * c₀ + μ₀` for unique `μ₀ : Fin h`, `c₀ ∈ C' μ₀`.
      rcases Set.mem_iUnion.1 he with ⟨μ₀, c₀, hc₀, rfl⟩
      let C'' : Fin h → Set ℤ := Function.update C' μ₀ (C' μ₀ ∪ {c | c - c₀ ∈ D' k})
      let D'' : Fin n → Set ℤ := Function.update D' k (D' k ∩ {d | d + c₀ ∈ C' μ₀})
      have hBstep : eStep (mkB C' D') k ((h : ℤ) * c₀ + (μ₀.1 : ℤ)) = mkB C'' D'' := by
        funext i
        refine Fin.cases ?_ ?_ i
        · ext z
          simp only [eStep, ↓reduceIte, mkB, Fin.cases_zero, Fin.cases_succ, Set.mem_union,
            Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨μ, c, hc, rfl⟩ | ⟨d, hd, hEq⟩)
            · by_cases hμμ : μ = μ₀
              · subst hμμ; exact ⟨μ, c, by simp [C'', hc], rfl⟩
              · exact ⟨μ, c, by simp [C'', hμμ, hc], rfl⟩
            · refine ⟨μ₀, d + c₀, ?_, by linarith⟩
              simp [C'', hd]
          · rintro ⟨μ, c, hc, rfl⟩
            by_cases hμμ : μ = μ₀
            · subst hμμ
              simp only [C'', Function.update_self, Set.mem_union, Set.mem_ofPred_eq] at hc
              rcases hc with h1 | h2
              · exact Or.inl ⟨μ, c, h1, rfl⟩
              · exact Or.inr ⟨c - c₀, h2, by ring⟩
            · simp only [C'', Function.update_of_ne hμμ] at hc
              exact Or.inl ⟨μ, c, hc, rfl⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk
            ext z
            simp only [eStep, Fin.succ_ne_zero, ↓reduceIte, mkB, Fin.cases_zero, Fin.cases_succ,
              Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · rintro ⟨⟨d, hd, rfl⟩, ⟨μ, c, hc, hEq⟩⟩
              -- `(h : ℤ) * c + μ = h * d + h * c₀ + μ₀`, so `μ = μ₀` and `c = d + c₀`!
              have hmod : ((μ.1 : ℤ)) % (h : ℤ) = ((μ₀.1 : ℤ)) % (h : ℤ) := by
                have h1 : (h : ℤ) ∣ ((μ.1 : ℤ) - (μ₀.1 : ℤ)) :=
                  ⟨d + c₀ - c, by linarith⟩
                exact Int.modEq_iff_dvd.2 (dvd_sub_comm.1 h1)
              have hμeq : μ = μ₀ := by
                have h1 : (μ.1 : ℤ) % (h : ℤ) = (μ.1 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                have h2 : (μ₀.1 : ℤ) % (h : ℤ) = (μ₀.1 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                rw [h1, h2] at hmod; exact Fin.ext (by omega)
              subst hμeq
              have hceq : c = d + c₀ := by nlinarith
              refine ⟨d, ?_, rfl⟩
              simp [D'', hd, ← hceq, hc]
            · rintro ⟨d, hd, rfl⟩
              simp only [D'', Function.update_self, Set.mem_inter_iff, Set.mem_ofPred_eq] at hd
              exact ⟨⟨d, hd.1, rfl⟩, ⟨μ₀, d + c₀, hd.2, by ring⟩⟩
          · have hne : j.succ ≠ k.succ := fun hEq ↦ hjk (Fin.succ_inj.1 hEq)
            ext z
            simp [eStep, Fin.succ_ne_zero, hne, mkB, D'', hjk]
      have hAstep : eStep (mkA C' D') k ((g : ℤ) * c₀ + r μ₀) = mkA C'' D'' := by
        funext i
        refine Fin.cases ?_ ?_ i
        · ext z
          simp only [eStep, ↓reduceIte, mkA, Fin.cases_zero, Fin.cases_succ, Set.mem_union,
            Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨μ, c, hc, rfl⟩ | ⟨d, hd, hEq⟩)
            · by_cases hμμ : μ = μ₀
              · subst hμμ; exact ⟨μ, c, by simp [C'', hc], rfl⟩
              · exact ⟨μ, c, by simp [C'', hμμ, hc], rfl⟩
            · refine ⟨μ₀, d + c₀, ?_, by linarith⟩
              simp [C'', hd]
          · rintro ⟨μ, c, hc, rfl⟩
            by_cases hμμ : μ = μ₀
            · subst hμμ
              simp only [C'', Function.update_self, Set.mem_union, Set.mem_ofPred_eq] at hc
              rcases hc with h1 | h2
              · exact Or.inl ⟨μ, c, h1, rfl⟩
              · exact Or.inr ⟨c - c₀, h2, by ring⟩
            · simp only [C'', Function.update_of_ne hμμ] at hc
              exact Or.inl ⟨μ, c, hc, rfl⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk
            ext z
            simp only [eStep, Fin.succ_ne_zero, ↓reduceIte, mkA, Fin.cases_zero, Fin.cases_succ,
              Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · rintro ⟨⟨d, hd, rfl⟩, ⟨μ, c, hc, hEq⟩⟩
              have hdvd : (g : ℤ) ∣ r μ - r μ₀ := ⟨d + c₀ - c, by linarith⟩
              have hμeq : μ = μ₀ := by
                by_contra hne; exact hr_ne_mod μ μ₀ hne hdvd
              subst hμeq
              have hceq : c = d + c₀ := by nlinarith
              refine ⟨d, ?_, rfl⟩
              simp [D'', hd, ← hceq, hc]
            · rintro ⟨d, hd, rfl⟩
              simp only [D'', Function.update_self, Set.mem_inter_iff, Set.mem_ofPred_eq] at hd
              exact ⟨⟨d, hd.1, rfl⟩, ⟨μ₀, d + c₀, hd.2, by ring⟩⟩
          · have hne : j.succ ≠ k.succ := fun hEq ↦ hjk (Fin.succ_inj.1 hEq)
            ext z
            simp [eStep, Fin.succ_ne_zero, hne, mkA, D'', hjk]
      have heA : (g : ℤ) * c₀ + r μ₀ ∈ mkA C' D' 0 :=
        Set.mem_iUnion.2 ⟨μ₀, c₀, hc₀, rfl⟩
      refine ⟨C'', D'', hBstep, ?_⟩
      rw [← hAstep]
      exact derived_trans hDA' (derived_single k heA)
  -- Step 3: Transfer `HasNonzero`, `setGcd = h`, and Condition IX to `B`!
  have hB_U_all : ∀ B', Derived B B' → HasNonzero (unionSucc B') := by
    intro B' hDB'
    obtain ⟨C', D', rfl, hDA'⟩ := hB_to_A B' hDB'
    obtain ⟨z, hz, hz0⟩ := hU_all (mkA C' D') hDA'
    rcases Set.mem_iUnion.1 hz with ⟨j, d, hd, rfl⟩
    have hd0 : d ≠ 0 := by intro h0'; subst h0'; simp at hz0
    exact ⟨(h : ℤ) * d, Set.mem_iUnion.2 ⟨j, d, hd, rfl⟩, mul_ne_zero (by omega) hd0⟩
  -- Helper: `setGcd {m * d | d ∈ S} = m * setGcd S` for `m ≥ 1` and `HasNonzero S`.
  have hgcd_scale : ∀ (m : ℕ) (S : Set ℤ), 1 ≤ m → HasNonzero S →
      setGcd {z | ∃ d ∈ S, (m : ℤ) * d = z} = m * setGcd S := by
    intro m S hm hS
    let T := {z | ∃ d ∈ S, (m : ℤ) * d = z}
    have hT : HasNonzero T := by
      rcases hS with ⟨d, hd, hd0⟩; exact ⟨(m : ℤ) * d, ⟨d, hd, rfl⟩, mul_ne_zero (by omega) hd0⟩
    apply Nat.dvd_antisymm
    · -- `setGcd T ∣ m * setGcd S`
      obtain ⟨F, hFS, hFgcd⟩ := setGcd_exists_finset hS
      have hmS : (m : ℤ) * (setGcd S : ℤ) = ((m * setGcd S : ℕ) : ℤ) := by push_cast; ring
      obtain ⟨F2, c, hF2S, hbez⟩ := setGcd_bezout hS
      have hdvdZ : (setGcd T : ℤ) ∣ (m : ℤ) * (setGcd S : ℤ) := by
        rw [hbez, Finset.mul_sum]
        refine Finset.dvd_sum fun d hd ↦ ?_
        have h1 : (setGcd T : ℤ) ∣ (m : ℤ) * d := setGcd_dvd hT ⟨d, hF2S d hd, rfl⟩
        have h2 : (m : ℤ) * (c d * d) = c d * ((m : ℤ) * d) := by ring
        rw [h2]; exact dvd_mul_of_dvd_right h1 _
      exact Int.ofNat_dvd.1 (hmS ▸ hdvdZ)
    · -- `m * setGcd S ∣ setGcd T`
      obtain ⟨F, c, hFT, hbez⟩ := setGcd_bezout hT
      have hdvdZ : ((m * setGcd S : ℕ) : ℤ) ∣ (setGcd T : ℤ) := by
        rw [hbez]
        refine Finset.dvd_sum fun z hz ↦ ?_
        rcases hFT z hz with ⟨d, hdS, rfl⟩
        have h1 : (setGcd S : ℤ) ∣ d := setGcd_dvd hS hdS
        have h2 : ((m * setGcd S : ℕ) : ℤ) ∣ (m : ℤ) * d := by
          push_cast; exact mul_dvd_mul_left (m : ℤ) h1
        exact dvd_mul_of_dvd_right h2 _
      exact Int.ofNat_dvd.1 hdvdZ
  have hB_g_all : ∀ B', Derived B B' → setGcd (unionSucc B') = h := by
    intro B' hDB'
    obtain ⟨C', D', rfl, hDA'⟩ := hB_to_A B' hDB'
    let U := ⋃ j : Fin n, D' j
    have hU : HasNonzero U := by
      obtain ⟨z, hz, hz0⟩ := hU_all (mkA C' D') hDA'
      rcases Set.mem_iUnion.1 hz with ⟨j, d, hd, rfl⟩
      exact ⟨d, Set.mem_iUnion.2 ⟨j, hd⟩, fun h0' ↦ hz0 (by simp [h0'])⟩
    have hA_un : unionSucc (mkA C' D') = {z | ∃ d ∈ U, (g : ℤ) * d = z} := by
      ext z; simp only [unionSucc, mkA, Fin.cases_succ, Set.mem_iUnion, Set.mem_ofPred_eq, U]
      exact ⟨fun ⟨i, d, hd, h⟩ ↦ ⟨d, ⟨i, hd⟩, h⟩, fun ⟨d, ⟨i, hd⟩, h⟩ ↦ ⟨i, d, hd, h⟩⟩
    have hB_un : unionSucc (mkB C' D') = {z | ∃ d ∈ U, (h : ℤ) * d = z} := by
      ext z; simp only [unionSucc, mkB, Fin.cases_succ, Set.mem_iUnion, Set.mem_ofPred_eq, U]
      exact ⟨fun ⟨i, d, hd, h⟩ ↦ ⟨d, ⟨i, hd⟩, h⟩, fun ⟨d, ⟨i, hd⟩, h⟩ ↦ ⟨i, d, hd, h⟩⟩
    have hAg := hg_all (mkA C' D') hDA'
    rw [hA_un, hgcd_scale g U hg hU] at hAg
    have hUg1 : setGcd U = 1 := by
      have : g * setGcd U = g * 1 := by simpa using hAg
      exact Nat.eq_of_mul_eq_mul_left hg this
    rw [hB_un, hgcd_scale h U hh1 hU, hUg1, mul_one]
  have hB_IX : ∃ Fmax : ℕ, ∀ B', Derived B B' → minDiff (unionSucc B') ≤ Fmax := by
    obtain ⟨Fmax, hFmax⟩ := hIX
    refine ⟨h * Fmax, fun B' hDB' ↦ ?_⟩
    obtain ⟨C', D', rfl, hDA'⟩ := hB_to_A B' hDB'
    have h0UA : (0 : ℤ) ∈ unionSucc (mkA C' D') := by
      by_cases hn0 : n = 0
      · exfalso; subst hn0; rcases hU_all (mkA C' D') hDA' with ⟨z, hz, _⟩; simp [unionSucc] at hz
      · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, derived_zero_mem hDA' h0 _⟩
    obtain ⟨hf1, c, hcA, hcfA⟩ := minDiff_spec h0UA (hU_all (mkA C' D') hDA')
    rcases Set.mem_iUnion.1 hcA with ⟨j₁, d₁, hd₁, rfl⟩
    rcases Set.mem_iUnion.1 hcfA with ⟨j₂, d₂, hd₂, hEq⟩
    have hdlt : d₁ < d₂ := by nlinarith
    have hdiff : d₂ - d₁ ≤ (minDiff (unionSucc (mkA C' D')) : ℤ) := by nlinarith
    have h0UB : (0 : ℤ) ∈ unionSucc (mkB C' D') := by
      by_cases hn0 : n = 0
      · exfalso; subst hn0; rcases hB_U_all (mkB C' D') hDB' with ⟨z, hz, _⟩; simp [unionSucc] at hz
      · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, derived_zero_mem hDB' hB0 _⟩
    have hle := minDiff_le_diff h0UB (hB_U_all (mkB C' D') hDB')
      (Set.mem_iUnion.2 ⟨j₁, d₁, hd₁, rfl⟩) (Set.mem_iUnion.2 ⟨j₂, d₂, hd₂, rfl⟩) (by nlinarith)
    have hFm := hFmax (mkA C' D') hDA'
    have hmul : (h : ℤ) * (d₂ - d₁) ≤ (h : ℤ) * (Fmax : ℤ) := by nlinarith
    have : (minDiff (unionSucc (mkB C' D')) : ℤ) ≤ (h : ℤ) * (Fmax : ℤ) := by linarith
    exact_mod_cast this
  -- Step 4: Density scaling `setDens (sysSum B) = (g / h) * setDens (sysSum A)` and
  -- `jointDens B = (g / h) * jointDens A`, plus `EvAll (sysSum B) → EvEq (periodicHull (sysSum A) g) (sysSum A)`!
  -- First describe `sysSum A` and `sysSum B` via eq. (22):
  let sumD : Set ℤ := {s | ∃ f : Fin n → ℤ, (∀ j, f j ∈ D j) ∧ ∑ j, f j = s}
  let Sμ (μ : Fin h) : Set ℤ := {t | ∃ c ∈ C μ, ∃ s ∈ sumD, c + s = t}
  have hsysA : sysSum A = ⋃ μ : Fin h, {z | ∃ t ∈ Sμ μ, (g : ℤ) * t + r μ = z} := by
    rw [hA_eq]; ext z
    simp only [sysSum, mkA, Set.mem_iUnion, Set.mem_ofPred_eq, Sμ, sumD]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rcases Set.mem_iUnion.1 (hf 0) with ⟨μ, c, hc, hfc⟩
      have hfd : ∀ j : Fin n, ∃ d ∈ D j, (g : ℤ) * d = f j.succ := fun j ↦ hf j.succ
      choose d hdD hdeq using hfd
      refine ⟨μ, c + ∑ j, d j, ⟨c, hc, ∑ j, d j, ⟨d, hdD, rfl⟩, rfl⟩, ?_⟩
      rw [Fin.sum_univ_succ, ← hfc, mul_add, Finset.mul_sum]
      simp_rw [hdeq]; ring
    · rintro ⟨μ, _, ⟨c, hc, _, ⟨d, hdD, rfl⟩, rfl⟩, rfl⟩
      refine ⟨fun i ↦ Fin.cases ((g : ℤ) * c + r μ) (fun j ↦ (g : ℤ) * d j) i, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ ?_ i
        · exact Set.mem_iUnion.2 ⟨μ, c, hc, rfl⟩
        · exact fun j ↦ ⟨d j, hdD j, rfl⟩
      · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]; ring
  have hsysB : sysSum B = ⋃ μ : Fin h, {z | ∃ t ∈ Sμ μ, (h : ℤ) * t + (μ.1 : ℤ) = z} := by
    ext z
    simp only [sysSum, B, mkB, Set.mem_iUnion, Set.mem_ofPred_eq, Sμ, sumD]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rcases Set.mem_iUnion.1 (hf 0) with ⟨μ, c, hc, hfc⟩
      have hfd : ∀ j : Fin n, ∃ d ∈ D j, (h : ℤ) * d = f j.succ := fun j ↦ hf j.succ
      choose d hdD hdeq using hfd
      refine ⟨μ, c + ∑ j, d j, ⟨c, hc, ∑ j, d j, ⟨d, hdD, rfl⟩, rfl⟩, ?_⟩
      rw [Fin.sum_univ_succ, ← hfc, mul_add, Finset.mul_sum]
      simp_rw [hdeq]; ring
    · rintro ⟨μ, _, ⟨c, hc, _, ⟨d, hdD, rfl⟩, rfl⟩, rfl⟩
      refine ⟨fun i ↦ Fin.cases ((h : ℤ) * c + (μ.1 : ℤ)) (fun j ↦ (h : ℤ) * d j) i, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ ?_ i
        · exact Set.mem_iUnion.2 ⟨μ, c, hc, rfl⟩
        · exact fun j ↦ ⟨d j, hdD j, rfl⟩
      · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]; ring
  -- Helper: disjoint union counting for `⋃ μ : Fin h, {m * t + s μ | t ∈ T μ}` when `s μ` are distinct mod `m`!
  have hdisj_count : ∀ (T : Fin h → Set ℤ) (m : ℕ) (s : Fin h → ℤ),
      (∀ μ₁ μ₂, μ₁ ≠ μ₂ → ¬ ((m : ℤ) ∣ s μ₁ - s μ₂)) → ∀ x : ℕ,
      countIcc (⋃ μ : Fin h, {z | ∃ t ∈ T μ, (m : ℤ) * t + s μ = z}) 1 ((m * x : ℕ) : ℤ) =
        ∑ μ : Fin h, countIcc {z | ∃ t ∈ T μ, (m : ℤ) * t + s μ = z} 1 ((m * x : ℕ) : ℤ) := by
    intro T m s hdist x
    unfold countIcc
    rw [← Finset.card_biUnion]
    · congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_iUnion]
      tauto
    · intro μ₁ _ μ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases (Finset.mem_filter.1 h1).2 with ⟨t₁, _, rfl⟩
      rcases (Finset.mem_filter.1 h2).2 with ⟨t₂, _, hEq⟩
      exact hdist μ₁ μ₂ hne ⟨t₂ - t₁, by linarith⟩
  have hh_ne_mod : ∀ μ₁ μ₂ : Fin h, μ₁ ≠ μ₂ → ¬ ((h : ℤ) ∣ (μ₁.1 : ℤ) - (μ₂.1 : ℤ)) := by
    intro μ₁ μ₂ hne hdvd
    have hmod : (μ₁.1 : ℤ) % (h : ℤ) = (μ₂.1 : ℤ) % (h : ℤ) :=
      Int.modEq_iff_dvd.2 (dvd_sub_comm.1 hdvd)
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact hne (Fin.ext (by omega))
  -- Apply Statement VI to `B`!
  rcases kneser_VI hh1 B hB0 hBconsec hB_U_all hB_g_all hB_IX with hB_dens | hB_ev
  · -- Deduce `setDens (sysSum A) ≥ jointDens A` from `setDens (sysSum B) ≥ jointDens B`!
    left
    have hdens_scale : ∀ (fA fB : ℕ → ℝ) (K : ℝ),
        Monotone fA → (∀ x, 0 ≤ fA x) → (∃ CA, ∀ x, fA x ≤ CA * (x : ℝ)) →
        Monotone fB → (∀ x, 0 ≤ fB x) → (∃ CB, ∀ x, fB x ≤ CB * (x : ℝ)) →
        (∀ x : ℕ, |fB (h * x) - fA (g * x)| ≤ K) →
        liminf (fun x : ℕ ↦ fB x / (x : ℝ)) atTop =
          ((g : ℝ) / (h : ℝ)) * liminf (fun x : ℕ ↦ fA x / (x : ℝ)) atTop := by
      intro fA fB K hmA hnnA hCA hmB hnnB hCB hdiff
      have hsubB := liminf_div_mul_eq hh1 hmB hnnB hCB
      have hsubA := liminf_div_mul_eq hg hmA hnnA hCA
      rw [← hsubB, ← hsubA]
      -- `fB (h * x) / (h * x) = (g / h) * (fA (g * x) / (g * x)) + O(1 / x)`!
      have hbB : IsBoundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ fB (h * x) / ((h * x : ℕ) : ℝ)) :=
        ⟨0, eventually_map.2 (Eventually.of_forall fun x ↦ div_nonneg (hnnB _) (Nat.cast_nonneg _))⟩
      have hcB : IsCoboundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ fB (h * x) / ((h * x : ℕ) : ℝ)) := by
        obtain ⟨CB, hCB'⟩ := hCB
        refine IsBoundedUnder.isCoboundedUnder_ge ⟨max CB 0, eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
        change fB (h * x) / ((h * x : ℕ) : ℝ) ≤ max CB 0
        rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.mul_pos hh1 hx))]
        exact (hCB' _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      have hbA : IsBoundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ fA (g * x) / ((g * x : ℕ) : ℝ)) :=
        ⟨0, eventually_map.2 (Eventually.of_forall fun x ↦ div_nonneg (hnnA _) (Nat.cast_nonneg _))⟩
      have hcA : IsCoboundedUnder (· ≥ ·) atTop (fun x : ℕ ↦ fA (g * x) / ((g * x : ℕ) : ℝ)) := by
        obtain ⟨CA, hCA'⟩ := hCA
        refine IsBoundedUnder.isCoboundedUnder_ge ⟨max CA 0, eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
        change fA (g * x) / ((g * x : ℕ) : ℝ) ≤ max CA 0
        rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.mul_pos hg hx))]
        exact (hCA' _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      have hgh_pos : (0 : ℝ) < (g : ℝ) / (h : ℝ) := div_pos (Nat.cast_pos.2 hg) (Nat.cast_pos.2 hh1)
      have hbA_scaled : IsBoundedUnder (· ≥ ·) atTop
          (fun x : ℕ ↦ ((g : ℝ) / (h : ℝ)) * (fA (g * x) / ((g * x : ℕ) : ℝ))) := by
        rcases hbA with ⟨M, hM⟩
        rw [eventually_map] at hM
        exact ⟨((g : ℝ) / (h : ℝ)) * M, eventually_map.2
          (by filter_upwards [hM] with x hx; exact mul_le_mul_of_nonneg_left hx hgh_pos.le)⟩
      have hcA_scaled : IsCoboundedUnder (· ≥ ·) atTop
          (fun x : ℕ ↦ ((g : ℝ) / (h : ℝ)) * (fA (g * x) / ((g * x : ℕ) : ℝ))) := by
        rcases hcA with ⟨M, hM⟩
        refine ⟨((g : ℝ) / (h : ℝ)) * M, fun b hb ↦ ?_⟩
        rw [eventually_map] at hb
        have : b / ((g : ℝ) / (h : ℝ)) ≤ M := hM (b / ((g : ℝ) / (h : ℝ))) (eventually_map.2
          (by filter_upwards [hb] with x hx; change b / ((g : ℝ) / (h : ℝ)) ≤ _; exact (div_le_iff₀ hgh_pos).2 (by linarith)))
        have hmul := (div_le_iff₀ hgh_pos).1 this
        linarith
      -- First show `liminf (fB (h*x)/(h*x)) = liminf ((g/h) * (fA (g*x)/(g*x)))`
      have hmul_liminf : liminf (fun x : ℕ ↦ ((g : ℝ) / (h : ℝ)) * (fA (g * x) / ((g * x : ℕ) : ℝ))) atTop =
          ((g : ℝ) / (h : ℝ)) * liminf (fun x : ℕ ↦ fA (g * x) / ((g * x : ℕ) : ℝ)) atTop := by
        apply le_antisymm
        · refine liminf_le_of_le hbA_scaled fun b hb ↦ ?_
          have : b / ((g : ℝ) / (h : ℝ)) ≤ liminf (fun x : ℕ ↦ fA (g * x) / ((g * x : ℕ) : ℝ)) atTop := by
            refine le_liminf_of_le hcA ?_
            filter_upwards [hb] with x hx
            exact (div_le_iff₀ hgh_pos).2 (by linarith)
          have hmul := (div_le_iff₀ hgh_pos).1 this
          linarith
        · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
          have hc' : c / ((g : ℝ) / (h : ℝ)) < liminf (fun x : ℕ ↦ fA (g * x) / ((g * x : ℕ) : ℝ)) atTop :=
            (div_lt_iff₀ hgh_pos).2 (by linarith)
          refine le_liminf_of_le hcA_scaled ?_
          filter_upwards [eventually_lt_of_lt_liminf hc' hbA] with x hx
          have hmul := ((div_lt_iff₀ hgh_pos).1 hx).le
          linarith
      rw [← hmul_liminf]
      refine liminf_eq_of_O1_diff hbB hcB hbA_scaled hcA_scaled (max K 0 / (h : ℝ)) ?_
      · refine eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩
        have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx
        have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 hh1
        have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.2 hg
        have hEq : ((g : ℝ) / (h : ℝ)) * (fA (g * x) / ((g * x : ℕ) : ℝ)) =
            fA (g * x) / ((h * x : ℕ) : ℝ) := by push_cast; field_simp
        rw [hEq, ← sub_div, abs_div,
          abs_of_pos (a := ((h * x : ℕ) : ℝ)) (Nat.cast_pos.2 (Nat.mul_pos hh1 hx))]
        have h1 : |fB (h * x) - fA (g * x)| ≤ max K 0 := (hdiff x).trans (le_max_left _ _)
        push_cast
        rw [div_div]
        exact div_le_div_of_nonneg_right h1 (mul_pos hhpos hxpos).le
    -- Apply `hdens_scale` to `sysSum A` vs `sysSum B`!
    have hsetDens_eq : setDens (sysSum B) = ((g : ℝ) / (h : ℝ)) * setDens (sysSum A) := by
      let K : ℝ := ∑ μ : Fin h, ((2 * (r μ).natAbs + 2 * g + 2 + 2 * μ.1 + 2 * h + 2 : ℕ) : ℝ)
      refine hdens_scale (fun x ↦ (countIcc (sysSum A) 1 (x : ℤ) : ℝ))
        (fun x ↦ (countIcc (sysSum B) 1 (x : ℤ) : ℝ)) K
        (fun _ _ hle ↦ Nat.cast_le.2 (countIcc_mono_right (Int.ofNat_le.2 hle)))
        (fun _ ↦ Nat.cast_nonneg _)
        ⟨1, fun x ↦ by rw [one_mul]; exact_mod_cast countIcc_one_le _ x⟩
        (fun _ _ hle ↦ Nat.cast_le.2 (countIcc_mono_right (Int.ofNat_le.2 hle)))
        (fun _ ↦ Nat.cast_nonneg _)
        ⟨1, fun x ↦ by rw [one_mul]; exact_mod_cast countIcc_one_le _ x⟩
        (fun x ↦ ?_)
      rw [hsysA, hsysB, hdisj_count Sμ g r hr_ne_mod x, hdisj_count Sμ h (fun μ ↦ (μ.1 : ℤ)) hh_ne_mod x]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
      have h1 := countIcc_scale_shift_diff_le (Sμ μ) g hg (r μ) x
      have h2 := countIcc_scale_shift_diff_le (Sμ μ) h hh1 (μ.1 : ℤ) x
      have h1R : |(countIcc {z | ∃ c ∈ Sμ μ, (g : ℤ) * c + r μ = z} 1 ((g * x : ℕ) : ℤ) : ℝ) -
          (countIcc (Sμ μ) 1 (x : ℤ) : ℝ)| ≤ (2 * ((r μ).natAbs + g + 1) : ℕ) := by
        rw [abs_natCast_sub_eq_natAbs]; exact_mod_cast h1
      have h2R : |(countIcc {z | ∃ c ∈ Sμ μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℝ) -
          (countIcc (Sμ μ) 1 (x : ℤ) : ℝ)| ≤ (2 * (μ.1 + h + 1) : ℕ) := by
        rw [abs_natCast_sub_eq_natAbs]
        simpa using (show (((countIcc {z | ∃ c ∈ Sμ μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℤ) -
          (countIcc (Sμ μ) 1 (x : ℤ) : ℤ)).natAbs : ℝ) ≤ (2 * ((μ.1 : ℤ).natAbs + h + 1) : ℕ) by exact_mod_cast h2)
      have htri : |(countIcc {z | ∃ c ∈ Sμ μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℝ) -
          (countIcc {z | ∃ c ∈ Sμ μ, (g : ℤ) * c + r μ = z} 1 ((g * x : ℕ) : ℤ) : ℝ)| ≤
          |(countIcc {z | ∃ c ∈ Sμ μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℝ) -
            (countIcc (Sμ μ) 1 (x : ℤ) : ℝ)| +
          |(countIcc {z | ∃ c ∈ Sμ μ, (g : ℤ) * c + r μ = z} 1 ((g * x : ℕ) : ℤ) : ℝ) -
            (countIcc (Sμ μ) 1 (x : ℤ) : ℝ)| := by
        have := abs_sub_le
          (countIcc {z | ∃ c ∈ Sμ μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℝ)
          (countIcc (Sμ μ) 1 (x : ℤ) : ℝ)
          (countIcc {z | ∃ c ∈ Sμ μ, (g : ℤ) * c + r μ = z} 1 ((g * x : ℕ) : ℤ) : ℝ)
        rw [abs_sub_comm (countIcc (Sμ μ) 1 (x : ℤ) : ℝ)] at this
        exact this
      push_cast at h1R h2R htri ⊢
      linarith
    -- Apply `hdens_scale` to `jointDens A` vs `jointDens B`!
    have hjointDens_eq : jointDens B = ((g : ℝ) / (h : ℝ)) * jointDens A := by
      let K : ℝ := (∑ μ : Fin h, ((2 * (r μ).natAbs + 2 * g + 2 + 2 * μ.1 + 2 * h + 2 : ℕ) : ℝ)) +
        (n : ℝ) * ((2 * g + 2 + 2 * h + 2 : ℕ) : ℝ)
      refine hdens_scale (fun x ↦ ∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ))
        (fun x ↦ ∑ i : Fin (n + 1), (countIcc (B i) 1 (x : ℤ) : ℝ)) K
        (fun _ _ hle ↦ Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.2 (countIcc_mono_right (Int.ofNat_le.2 hle)))
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        ⟨(n + 1 : ℝ), fun x ↦ by
          calc ∑ i : Fin (n + 1), (countIcc (A i) 1 (x : ℤ) : ℝ)
              ≤ ∑ _i : Fin (n + 1), (x : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast countIcc_one_le _ x
            _ = (n + 1 : ℝ) * (x : ℝ) := by simp⟩
        (fun _ _ hle ↦ Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.2 (countIcc_mono_right (Int.ofNat_le.2 hle)))
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        ⟨(n + 1 : ℝ), fun x ↦ by
          calc ∑ i : Fin (n + 1), (countIcc (B i) 1 (x : ℤ) : ℝ)
              ≤ ∑ _i : Fin (n + 1), (x : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast countIcc_one_le _ x
            _ = (n + 1 : ℝ) * (x : ℝ) := by simp⟩
        (fun x ↦ ?_)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hsplit : ((countIcc (B 0) 1 ((h * x : ℕ) : ℤ) : ℝ) + ∑ j : Fin n, (countIcc (B j.succ) 1 ((h * x : ℕ) : ℤ) : ℝ)) -
          ((countIcc (A 0) 1 ((g * x : ℕ) : ℤ) : ℝ) + ∑ j : Fin n, (countIcc (A j.succ) 1 ((g * x : ℕ) : ℤ) : ℝ)) =
          ((countIcc (B 0) 1 ((h * x : ℕ) : ℤ) : ℝ) - (countIcc (A 0) 1 ((g * x : ℕ) : ℤ) : ℝ)) +
          ∑ j : Fin n, ((countIcc (B j.succ) 1 ((h * x : ℕ) : ℤ) : ℝ) - (countIcc (A j.succ) 1 ((g * x : ℕ) : ℤ) : ℝ)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · -- Bound `|B 0 (hx) - A 0 (gx)|`
        have hA0 : A 0 = ⋃ μ : Fin h, {z | ∃ c ∈ C μ, (g : ℤ) * c + r μ = z} := by rw [hA_eq]; rfl
        have hB0' : B 0 = ⋃ μ : Fin h, {z | ∃ c ∈ C μ, (h : ℤ) * c + (μ.1 : ℤ) = z} := rfl
        rw [hA0, hB0', hdisj_count C g r hr_ne_mod x, hdisj_count C h (fun μ ↦ (μ.1 : ℤ)) hh_ne_mod x]
        push_cast; rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
        have h1 := countIcc_scale_shift_diff_le (C μ) g hg (r μ) x
        have h2 := countIcc_scale_shift_diff_le (C μ) h hh1 (μ.1 : ℤ) x
        have h1R : |(countIcc {z | ∃ c ∈ C μ, (g : ℤ) * c + r μ = z} 1 ((g * x : ℕ) : ℤ) : ℝ) -
            (countIcc (C μ) 1 (x : ℤ) : ℝ)| ≤ (2 * ((r μ).natAbs + g + 1) : ℕ) := by
          rw [abs_natCast_sub_eq_natAbs]; exact_mod_cast h1
        have h2R : |(countIcc {z | ∃ c ∈ C μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℝ) -
            (countIcc (C μ) 1 (x : ℤ) : ℝ)| ≤ (2 * (μ.1 + h + 1) : ℕ) := by
          rw [abs_natCast_sub_eq_natAbs]
          simpa using (show (((countIcc {z | ∃ c ∈ C μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℤ) -
            (countIcc (C μ) 1 (x : ℤ) : ℤ)).natAbs : ℝ) ≤ (2 * ((μ.1 : ℤ).natAbs + h + 1) : ℕ) by exact_mod_cast h2)
        have htri := abs_sub_le
          (countIcc {z | ∃ c ∈ C μ, (h : ℤ) * c + (μ.1 : ℤ) = z} 1 ((h * x : ℕ) : ℤ) : ℝ)
          (countIcc (C μ) 1 (x : ℤ) : ℝ)
          (countIcc {z | ∃ c ∈ C μ, (g : ℤ) * c + r μ = z} 1 ((g * x : ℕ) : ℤ) : ℝ)
        rw [abs_sub_comm (countIcc (C μ) 1 (x : ℤ) : ℝ)] at htri
        push_cast at h1R h2R htri ⊢; linarith
      · -- Bound `|∑ (B j.succ (hx) - A j.succ (gx))|`
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin n, |(countIcc (B j.succ) 1 ((h * x : ℕ) : ℤ) : ℝ) -
              (countIcc (A j.succ) 1 ((g * x : ℕ) : ℤ) : ℝ)|
            ≤ ∑ _j : Fin n, ((2 * g + 2 + 2 * h + 2 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hAj : A j.succ = {z | ∃ d ∈ D j, (g : ℤ) * d + 0 = z} := by
                rw [hA_eq]; ext z; simp [mkA]
              have hBj : B j.succ = {z | ∃ d ∈ D j, (h : ℤ) * d + 0 = z} := by
                ext z; simp [B, mkB]
              rw [hAj, hBj]
              have h1 := countIcc_scale_shift_diff_le (D j) g hg 0 x
              have h2 := countIcc_scale_shift_diff_le (D j) h hh1 0 x
              have h1R : |(countIcc {z | ∃ d ∈ D j, (g : ℤ) * d + 0 = z} 1 ((g * x : ℕ) : ℤ) : ℝ) -
                  (countIcc (D j) 1 (x : ℤ) : ℝ)| ≤ (2 * (g + 1) : ℕ) := by
                rw [abs_natCast_sub_eq_natAbs]; simpa using (show (((countIcc {z | ∃ d ∈ D j, (g : ℤ) * d + 0 = z} 1 ((g * x : ℕ) : ℤ) : ℤ) -
                  (countIcc (D j) 1 (x : ℤ) : ℤ)).natAbs : ℝ) ≤ (2 * ((0 : ℤ).natAbs + g + 1) : ℕ) by exact_mod_cast h1)
              have h2R : |(countIcc {z | ∃ d ∈ D j, (h : ℤ) * d + 0 = z} 1 ((h * x : ℕ) : ℤ) : ℝ) -
                  (countIcc (D j) 1 (x : ℤ) : ℝ)| ≤ (2 * (h + 1) : ℕ) := by
                rw [abs_natCast_sub_eq_natAbs]; simpa using (show (((countIcc {z | ∃ d ∈ D j, (h : ℤ) * d + 0 = z} 1 ((h * x : ℕ) : ℤ) : ℤ) -
                  (countIcc (D j) 1 (x : ℤ) : ℤ)).natAbs : ℝ) ≤ (2 * ((0 : ℤ).natAbs + h + 1) : ℕ) by exact_mod_cast h2)
              have htri := abs_sub_le
                (countIcc {z | ∃ d ∈ D j, (h : ℤ) * d + 0 = z} 1 ((h * x : ℕ) : ℤ) : ℝ)
                (countIcc (D j) 1 (x : ℤ) : ℝ)
                (countIcc {z | ∃ d ∈ D j, (g : ℤ) * d + 0 = z} 1 ((g * x : ℕ) : ℤ) : ℝ)
              rw [abs_sub_comm (countIcc (D j) 1 (x : ℤ) : ℝ)] at htri
              push_cast at h1R h2R htri ⊢; linarith
          _ = (n : ℝ) * ((2 * g + 2 + 2 * h + 2 : ℕ) : ℝ) := by simp; ring
    rw [hsetDens_eq, hjointDens_eq] at hB_dens
    have hgh_pos : (0 : ℝ) < (g : ℝ) / (h : ℝ) := div_pos (Nat.cast_pos.2 hg) (Nat.cast_pos.2 hh1)
    exact le_of_mul_le_mul_left hB_dens hgh_pos
  · -- `EvAll (sysSum B)` implies `EvEq (periodicHull (sysSum A) g) (sysSum A)`!
    right
    rcases hB_ev with ⟨M, hM⟩
    -- Every `Sμ μ` contains all integers `t ≥ T₀` (for `T₀ := |M| + 2`)!
    let T₀ : ℤ := (M.natAbs : ℤ) + 2
    have hSμ_ev : ∀ (μ : Fin h) (t : ℤ), T₀ ≤ t → t ∈ Sμ μ := by
      intro μ t ht
      have hBmem : (h : ℤ) * t + (μ.1 : ℤ) ∈ sysSum B := hM _ (by
        dsimp [T₀] at ht
        have hMle : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
        have hht : t ≤ (h : ℤ) * t := by nlinarith
        have hμ0 : (0 : ℤ) ≤ (μ.1 : ℤ) := Int.natCast_nonneg _
        linarith)
      rw [hsysB] at hBmem
      rcases Set.mem_iUnion.1 hBmem with ⟨μ', t', ht', hEq⟩
      have hdvd : (h : ℤ) ∣ (μ'.1 : ℤ) - (μ.1 : ℤ) := ⟨t - t', by linarith⟩
      have hμeq : μ' = μ := by
        by_contra hne; exact hh_ne_mod μ' μ hne hdvd
      subst hμeq
      have hteq : t' = t := by nlinarith
      rwa [← hteq]
    let Rmax : ℤ := (((Finset.univ : Finset (Fin h)).sup (fun μ ↦ (r μ).natAbs) : ℕ) : ℤ)
    refine ⟨(g : ℤ) * T₀ + Rmax + 1, fun z hz ↦ ?_⟩
    constructor
    · rintro ⟨a, haA, hdvd⟩
      rw [hsysA] at haA ⊢
      rcases Set.mem_iUnion.1 haA with ⟨μ, t₀, _, rfl⟩
      -- `(g : ℤ) ∣ z - (g * t₀ + r μ)`, so `z = g * t + r μ` for some `t ≥ T₀`!
      obtain ⟨q, hq⟩ := hdvd
      let t : ℤ := t₀ + q
      have hz_eq : (g : ℤ) * t + r μ = z := by dsimp [t]; linarith
      have hr_le : r μ ≤ Rmax := by
        have h1 : (r μ).natAbs ≤ (Finset.univ : Finset (Fin h)).sup (fun μ ↦ (r μ).natAbs) :=
          Finset.le_sup (f := fun μ ↦ (r μ).natAbs) (Finset.mem_univ μ)
        have h2 : ((r μ).natAbs : ℤ) ≤ Rmax := Int.ofNat_le.2 h1
        have h3 : r μ ≤ ((r μ).natAbs : ℤ) := Int.le_natAbs
        linarith
      have ht_ge : T₀ ≤ t := by nlinarith
      exact Set.mem_iUnion.2 ⟨μ, t, hSμ_ev μ t ht_ge, hz_eq⟩
    · intro hzA
      exact ⟨z, hzA, by simp⟩

/-- **Statement IV of Kneser (1953)** (pp. 468, 470–471):
If `0 ∈ A i` for all `i : Fin (n + 1)`, then either `setDens (sysSum A) ≥ jointDens A`,
or there exist a subset `C ⊆ sysSum A` with `0 ∈ C` and `g ≥ 1` such that `EvEq (periodicHull C g) C`. -/
theorem kneser_IV {n : ℕ} (A : Fin (n + 1) → Set ℤ)
    (h0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i) :
    setDens (sysSum A) ≥ jointDens A ∨
      ∃ (C : Set ℤ) (g : ℕ), (0 : ℤ) ∈ C ∧ C ⊆ sysSum A ∧ 1 ≤ g ∧ EvEq (periodicHull C g) C := by
  classical
  -- Case 1: Some derived system `A'` has `¬ HasNonzero (unionSucc A')`, i.e. `A' j.succ = {0}` for all `j`.
  by_cases htriv : ∃ A', Derived A A' ∧ ¬ HasNonzero (unionSucc A')
  · left
    obtain ⟨A', hDA', hno⟩ := htriv
    have hA'0_sub : A' 0 ⊆ sysSum A := fun z hz ↦
      derived_sysSum_subset hDA'
        ⟨fun i ↦ Fin.cases z (fun _ ↦ 0) i,
         fun i ↦ Fin.cases hz (fun j ↦ derived_zero_mem hDA' h0 j.succ) i,
         by simp [Fin.sum_univ_succ]⟩
    have hzero_succ : ∀ (j : Fin n) (x : ℕ), countIcc (A' j.succ) 1 (x : ℤ) = 0 := by
      intro j x
      unfold countIcc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hmem
      exact hno ⟨z, Set.mem_iUnion.2 ⟨j, hmem⟩, by have := (Finset.mem_Icc.1 hz).1; omega⟩
    have hjd_eq : jointDens A' = setDens (A' 0) := by
      unfold jointDens setDens
      congr 1; funext x
      rw [Fin.sum_univ_succ]
      have h0s : ∑ j : Fin n, (countIcc (A' j.succ) 1 (x : ℤ) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ by simp [hzero_succ j x]
      rw [h0s, add_zero]
    rw [← derived_jointDens_eq hDA', hjd_eq]
    exact setDens_mono hA'0_sub
  -- Otherwise EVERY derived system `A'` has `HasNonzero (unionSucc A')`!
  push Not at htriv
  -- Case 2: `minDiff (unionSucc A')` is unbounded over all derived systems `A'`!
  by_cases hIX : ∃ Fmax : ℕ, ∀ A', Derived A A' → minDiff (unionSucc A') ≤ Fmax
  · -- Condition IX holds! Maximize `setGcd (unionSucc A') ≤ minDiff (unionSucc A') ≤ Fmax`!
    obtain ⟨Fmax, hFmax⟩ := hIX
    have hG_ne : ((Finset.range (Fmax + 1)).filter
        (fun d ↦ ∃ B, Derived A B ∧ setGcd (unionSucc B) = d)).Nonempty := by
      refine ⟨setGcd (unionSucc A), Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, A, derived_refl A, rfl⟩⟩
      have h0U : (0 : ℤ) ∈ unionSucc A := by
        by_cases hn0 : n = 0
        · exfalso; subst hn0; rcases htriv A (derived_refl A) with ⟨z, hz, _⟩; simp [unionSucc] at hz
        · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, h0 _⟩
      exact Nat.lt_succ_of_le ((setGcd_le_minDiff h0U (htriv A (derived_refl A))).trans
        (hFmax A (derived_refl A)))
    obtain ⟨g, hgmem, hgmax⟩ := Finset.exists_max_image _ id hG_ne
    obtain ⟨A₁, hDA₁, hgA₁⟩ := (Finset.mem_filter.1 hgmem).2
    have hg1 : 1 ≤ g := by rw [← hgA₁]; exact setGcd_pos (htriv A₁ hDA₁)
    have hg_const : ∀ B, Derived A₁ B → setGcd (unionSucc B) = g := by
      intro B hDB
      have hAB := derived_trans hDA₁ hDB
      have h0UB : (0 : ℤ) ∈ unionSucc B := by
        by_cases hn0 : n = 0
        · exfalso; subst hn0; rcases htriv B hAB with ⟨z, hz, _⟩; simp [unionSucc] at hz
        · exact Set.mem_iUnion.2 ⟨⟨0, by omega⟩, derived_zero_mem hAB h0 _⟩
      have hle : setGcd (unionSucc B) ≤ g := by
        have hmemB : setGcd (unionSucc B) ∈ (Finset.range (Fmax + 1)).filter
            (fun d ↦ ∃ B', Derived A B' ∧ setGcd (unionSucc B') = d) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
            ((setGcd_le_minDiff h0UB (htriv B hAB)).trans (hFmax B hAB))), B, hAB, rfl⟩
        exact hgmax _ hmemB
      have hge : g ≤ setGcd (unionSucc B) := by
        rw [← hgA₁]
        have hsub : unionSucc B ⊆ unionSucc A₁ := fun z hz ↦ by
          rcases Set.mem_iUnion.1 hz with ⟨j, hj⟩
          exact Set.mem_iUnion.2 ⟨j, derived_succ_subset hDB j hj⟩
        exact setGcd_le_of_subset (htriv B hAB) hsub
      omega
    -- Apply Statement V to `A₁`!
    rcases kneser_V hg1 A₁ (derived_zero_mem hDA₁ h0)
      (fun B hDB ↦ htriv B (derived_trans hDA₁ hDB))
      hg_const
      ⟨Fmax, fun B hDB ↦ hFmax B (derived_trans hDA₁ hDB)⟩ with hdens₁ | hev₁
    · left
      rw [derived_jointDens_eq hDA₁] at hdens₁
      exact hdens₁.trans (setDens_mono (derived_sysSum_subset hDA₁))
    · right
      refine ⟨sysSum A₁, g, ?_, derived_sysSum_subset hDA₁, hg1, hev₁⟩
      exact ⟨fun _ ↦ 0, derived_zero_mem hDA₁ h0, by simp⟩
  · -- Unbounded `minDiff (unionSucc A')`: by equation (18), `setDens (sysSum A) ≥ jointDens A`!
    left
    push Not at hIX
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let F : ℕ := Nat.ceil ((n : ℝ) / ε) + 1
    obtain ⟨A', hDA', hfgt⟩ := hIX F
    have h18 := dens_ge_jointDens_sub_div_minDiff A' (derived_zero_mem hDA' h0) (htriv A' hDA')
    rw [derived_jointDens_eq hDA'] at h18
    have hsub : setDens (sysSum A') ≤ setDens (sysSum A) := setDens_mono (derived_sysSum_subset hDA')
    have hdiv_le : (n : ℝ) / (minDiff (unionSucc A') : ℝ) ≤ ε := by
      have hfpos : (0 : ℝ) < (minDiff (unionSucc A') : ℝ) := by
        have : 1 ≤ minDiff (unionSucc A') := by omega
        exact Nat.cast_pos.2 this
      rw [div_le_iff₀ hfpos]
      have h1 : (n : ℝ) / ε ≤ (F : ℝ) := (Nat.le_ceil _).trans (by dsimp [F]; push_cast; linarith)
      have h2 : (F : ℝ) ≤ (minDiff (unionSucc A') : ℝ) := by exact_mod_cast hfgt.le
      have h3 : (n : ℝ) / ε ≤ (minDiff (unionSucc A') : ℝ) := h1.trans h2
      exact ((div_le_iff₀ hε).1 h3).trans_eq (mul_comm _ _)
    linarith

end Kneser

/-- **Supercritical Kneser AP Theorem** (corollary of Kneser 1953, Statement IV):
If `X 0, ..., X (m-1) ⊆ ℕ` (`m ≥ 2`) each contain `0` and satisfy
`∑ i, |X i ∩ [0, N]| ≥ 2 * N` for all sufficiently large `N`, then the sumset
`X 0 + ⋯ + X (m-1)` contains an infinite arithmetic progression `[N₀, ∞) ∩ (a + gℤ)`. -/
theorem kneser_supercritical_ap {m : ℕ} (hm : 2 ≤ m) (X : Fin m → Set ℕ)
    (h0 : ∀ i, 0 ∈ X i)
    (hdens : ∀ᶠ N in atTop, 2 * N ≤ ∑ i : Fin m, countZero (X i) N) :
    ∃ (g N₀ a : ℕ), 1 ≤ g ∧ 1 ≤ N₀ ∧ a < g ∧
      ∀ n ≥ N₀, n % g = a →
        ∃ f : Fin m → ℕ, (∀ i, f i ∈ X i) ∧ ∑ i, f i = n := by
  classical
  -- Rewrite `m = (m - 1) + 1` and embed `X i ⊆ ℕ` into `A i ⊆ ℤ`.
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let A : Fin (n + 1) → Set ℤ := fun i ↦ (fun k : ℕ ↦ (k : ℤ)) '' X i
  have hA0 : ∀ i : Fin (n + 1), (0 : ℤ) ∈ A i := fun i ↦ ⟨0, h0 i, rfl⟩
  -- Show `jointDens A ≥ 2 > 1 ≥ setDens (sysSum A)`!
  have hjd_ge2 : (2 : ℝ) ≤ Kneser.jointDens A := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hev_c : ∀ᶠ x : ℕ in atTop,
        c ≤ (∑ i : Fin (n + 1), (Kneser.countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ) := by
      have hlim : Tendsto (fun x : ℕ ↦ (2 : ℝ) - ((n + 1 : ℕ) : ℝ) / (x : ℝ)) atTop (nhds (2 - 0)) :=
        tendsto_const_nhds.sub (Kneser.tendsto_const_div_nat ((n + 1 : ℕ) : ℝ))
      rw [sub_zero] at hlim
      filter_upwards [hdens, hlim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with x hx1 hx2 hx3
      have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.2 hx3
      have hcnt : ∀ i : Fin (n + 1), countZero (X i) x ≤ Kneser.countIcc (A i) 1 (x : ℤ) + 1 := by
        intro i
        rw [Kneser.countIcc_eq_countPos_of_nonneg]
        unfold countZero countPos
        have hsub : (Finset.range (x + 1)).filter (· ∈ X i) ⊆
            insert 0 ((Finset.Icc 1 x).filter (· ∈ X i)) := by
          intro k hk
          rcases Finset.mem_filter.1 hk with ⟨hkr, hkX⟩
          by_cases hk0 : k = 0
          · subst hk0; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2
              ⟨Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hkr; omega⟩, hkX⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hsum_nat : 2 * x ≤ (∑ i : Fin (n + 1), Kneser.countIcc (A i) 1 (x : ℤ)) + (n + 1) := by
        calc 2 * x ≤ ∑ i : Fin (n + 1), countZero (X i) x := hx1
          _ ≤ ∑ i : Fin (n + 1), (Kneser.countIcc (A i) 1 (x : ℤ) + 1) :=
              Finset.sum_le_sum fun i _ ↦ hcnt i
          _ = (∑ i : Fin (n + 1), Kneser.countIcc (A i) 1 (x : ℤ)) + (n + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
      have hsumR : 2 * (x : ℝ) - ((n + 1 : ℕ) : ℝ) ≤
          ∑ i : Fin (n + 1), (Kneser.countIcc (A i) 1 (x : ℤ) : ℝ) := by
        have hR : (2 * (x : ℝ)) ≤
            (∑ i : Fin (n + 1), (Kneser.countIcc (A i) 1 (x : ℤ) : ℝ)) + ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hsum_nat
        linarith
      have hdiv' : (2 : ℝ) - ((n + 1 : ℕ) : ℝ) / (x : ℝ) ≤
          (∑ i : Fin (n + 1), (Kneser.countIcc (A i) 1 (x : ℤ) : ℝ)) / (x : ℝ) := by
        rw [le_div_iff₀ hxpos, sub_mul, div_mul_cancel₀ _ hxpos.ne']
        exact hsumR
      exact hx2.le.trans hdiv'
    exact le_liminf_of_le (Kneser.jointDens_cobddBelow A) hev_c
  -- Apply Kneser's Statement IV!
  rcases Kneser.kneser_IV A hA0 with hdens_ge | ⟨C, g, h0C, hCsub, hg1, M, hM⟩
  · exfalso
    have hle1 := Kneser.setDens_le_one (Kneser.sysSum A)
    linarith
  · -- Take `a = 0`, `N₀ = max M.toNat 1`!
    refine ⟨g, max M.toNat 1, 0, hg1, le_max_right _ _, hg1, fun k hk hmod ↦ ?_⟩
    have hk_geM : M ≤ (k : ℤ) := by
      have : M.toNat ≤ k := le_trans (le_max_left _ _) hk
      omega
    have hk_hull : (k : ℤ) ∈ Kneser.periodicHull C g := by
      refine ⟨0, h0C, ?_⟩
      rw [sub_zero]
      exact Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hmod)
    have hk_C : (k : ℤ) ∈ C := (hM (k : ℤ) hk_geM).1 hk_hull
    have hk_sum : (k : ℤ) ∈ Kneser.sysSum A := hCsub hk_C
    rcases hk_sum with ⟨fZ, hfZ, hsumZ⟩
    have hf_ex : ∀ i : Fin (n + 1), ∃ v ∈ X i, (v : ℤ) = fZ i := fun i ↦ hfZ i
    choose f hfX hfeq using hf_ex
    refine ⟨f, hfX, ?_⟩
    have hcast : ((∑ i : Fin (n + 1), f i : ℕ) : ℤ) = (k : ℤ) := by
      rw [Nat.cast_sum]
      simpa [hfeq] using hsumZ
    exact_mod_cast hcast

end Erdos338
