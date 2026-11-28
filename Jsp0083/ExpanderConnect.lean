import Jsp0083.ExpanderCore

/-!
# JSP-000083: Connecting Sets, Non-Expanding Unions & Expansion Trimming
(Liu–Montgomery 2023, Lemmas 3.4, 3.5, 3.7, Prop. 3.10; MMPS26 Lemmas A.4, A.5)

Proves unconditionally:
- `new_connect` (Lemma 3.4): connecting sets `A, B` of size `≥ x` avoiding `W` with `|W| log^3 n ≤ 10 x`.
- `card_powerset_le_bound`: number of subsets of `U` of size `≤ s` is at most `(|U| + 1)^s`.
- `lem_newbit` (Lemma 3.5 / MMPS26 Lemma A.4): union of small non-expanding sets in `G - U` has size `< n^(1/8)`.
- `lem_newbit_other` (Lemma 3.7 / MMPS26 Lemma A.5): one of `n^(1/8)` separated sets expands to `log^k n`.
- `prop_trimming` (Prop. 3.10): trimming a `(D, m)`-expansion to any `1 ≤ D' ≤ D`.
-/

open Finset Function Filter

namespace Jsp0083

section NewConnect

variable {V : Type*} [DecidableEq V]

/-- Helper: `HasLimitedContact G S A ∅ k` holds trivially for every `k`. -/
lemma hasLimitedContact_empty (G : SimpleGraph V) (S A : Finset V) (k : ℕ) :
    HasLimitedContact G S A ∅ k := by
  intro i _
  simp

/-- Lemma 3.4 of Liu–Montgomery (2023) (`new-connect`):
In an `n`-vertex `(ε₁, ε₂ * d)`-expander `G[S]` with minimum degree `≥ d - 1`,
for any `x ≥ 1`, sets `A, B ⊆ S` with `|A|, |B| ≥ x`, and `W ⊆ S \ (A ∪ B)` with
`|W| * (log n)^3 ≤ 10 * x`, there is a path from `A` to `B` in `S \ W` of length
at most `⌊(40 / ε₁) * (log n)^3⌋`. -/
theorem new_connect (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S A B W : Finset V) (d x : ℝ),
      d₀ ≤ d → d ≤ (S.card : ℝ) → 1 ≤ x →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d - 1 ≤ (degIn G S v : ℝ)) →
      A ⊆ S → B ⊆ S → W ⊆ S \ (A ∪ B) →
      x ≤ (A.card : ℝ) → x ≤ (B.card : ℝ) →
      (W.card : ℝ) * (Real.log (S.card : ℝ)) ^ 3 ≤ 10 * x →
      ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v,
        p.IsPath ∧ (p.length : ℝ) ≤ 40 / ε₁ * (Real.log (S.card : ℝ)) ^ 3 ∧
        ∀ w ∈ p.support, w ∈ S \ W := by
  obtain ⟨d₁, hd₁_100, hlim⟩ := limit_contact (V := V) ε₁ ε₂ 1 hε₁ hε₁_lt hε₂ hε₂_lt le_rfl
  have hev : ∀ᶠ d : ℝ in atTop,
      d₁ ≤ d ∧
      15 / ε₂ ≤ d ∧
      80 / ε₁ + 100 ≤ Real.log d ∧
      10 * d / (Real.log d) ^ 3 + 1 ≤ d / 2 ∧
      2 ≤ 8 / ε₁ * (Real.log d) ^ 3 := by
    filter_upwards [eventually_ge_atTop d₁, eventually_ge_atTop (15 / ε₂),
      eventually_log_ge (80 / ε₁ + 100)] with d h1 h2 h3
    have hlog_ge100 : 100 ≤ Real.log d := by
      have : 0 < 80 / ε₁ := by positivity
      linarith
    have hd_pos : 0 < d := by linarith
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · have hlog3 : (1000 : ℝ) ≤ (Real.log d) ^ 3 := by
        have h10 : (10 : ℝ) ≤ Real.log d := by linarith
        calc (1000 : ℝ) = 10 ^ 3 := by norm_num
          _ ≤ (Real.log d) ^ 3 := pow_le_pow_left₀ (by norm_num) h10 3
      have hdiv : 10 * d / (Real.log d) ^ 3 ≤ 10 * d / 1000 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog3
      linarith
    · have h8 : 8 ≤ 8 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith
      have hpow : 1 ≤ (Real.log d) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S A B W d x hd_ge hd_le hx_ge1 hexp hmindeg hAS hBS hWS hA_lo hB_lo hW_hi
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_d1, hd_15, hd_log, hd_w, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, _, hn_log, _, hn_2⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  set t : ℝ := ε₂ * d
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := by linarith
  have ht_pos : 0 < t := mul_pos hε₂ hd_pos
  have hlogn_ge100 : 100 ≤ Real.log n := by
    have : 0 < 80 / ε₁ := by positivity
    linarith
  have hlogn_pos : 0 < Real.log n := by linarith
  have h15_le_t : 15 ≤ t := by dsimp [t]; have := (div_le_iff₀ hε₂).mp hd_15; linarith only [this]
  -- For any y ≥ t / 2, rho y ε₁ t ≥ ε₁ / (log n)^2 (when y ≤ n), so y * rho y / 4 ≥ 10 * y / (log n)^3.
  have hrho_step : ∀ (C : Finset V), C ⊆ S → t / 2 ≤ (C.card : ℝ) →
      (10 * (C.card : ℝ) / (Real.log n) ^ 3) ≤ (C.card : ℝ) * rho (C.card : ℝ) ε₁ t / 4 := by
    intro C hCS hC_lo
    have hC_le_n : (C.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hCS)
    have hrho_n : ε₁ / (Real.log n) ^ 2 ≤ rho n ε₁ t := by
      dsimp [rho]
      rw [if_neg (by dsimp [t]; nlinarith)]
      have harg : 15 * n / t ≤ n := by rw [div_le_iff₀ ht_pos]; nlinarith
      have hlog_pos : 0 < Real.log (15 * n / t) := by
        have h3 : (3 : ℝ) ≤ 15 * n / t := by rw [le_div_iff₀ ht_pos]; dsimp [t]; nlinarith
        exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
      exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
        (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) harg) 2)
    have hrho_C : ε₁ / (Real.log n) ^ 2 ≤ rho (C.card : ℝ) ε₁ t :=
      hrho_n.trans (rho_anti hε₁ ht_pos (by linarith) hC_le_n)
    have hlog_80 : 80 / ε₁ ≤ Real.log n := by linarith
    have h1 : 10 / (Real.log n) ^ 3 ≤ ε₁ / (4 * (Real.log n) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : 80 ≤ Real.log n * ε₁ := (div_le_iff₀ hε₁).mp hlog_80
      have h2 : (Real.log n) ^ 3 = (Real.log n) ^ 2 * Real.log n := by ring
      rw [h2]
      nlinarith [pow_pos hlogn_pos 2]
    have h2 : 10 * (C.card : ℝ) / (Real.log n) ^ 3 = (C.card : ℝ) * (10 / (Real.log n) ^ 3) := by ring
    rw [h2]
    have h3 : (C.card : ℝ) * (10 / (Real.log n) ^ 3) ≤ (C.card : ℝ) * (ε₁ / (4 * (Real.log n) ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h4 : (C.card : ℝ) * (ε₁ / (4 * (Real.log n) ^ 2)) =
        (C.card : ℝ) * (ε₁ / (Real.log n) ^ 2) / 4 := by ring
    have h5 : (C.card : ℝ) * (ε₁ / (Real.log n) ^ 2) / 4 ≤
        (C.card : ℝ) * rho (C.card : ℝ) ε₁ t / 4 := by
      gcongr
    linarith
  set m : ℕ := Nat.floor (16 / ε₁ * (Real.log n) ^ 3)
  have hm_le : (m : ℝ) ≤ 16 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
  have hW_sub_S : W ⊆ S := hWS.trans Finset.sdiff_subset
  have hW_le_div : (W.card : ℝ) ≤ 10 * x / (Real.log n) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; exact hW_hi
  -- Helper: given A', B' ⊆ S \ W with |A'|, |B'| ≥ t / 2 and |W| ≤ 10 * min(|A'|, |B'|) / (log n)^3,
  -- limit_contact gives |B^m_{S \ W}(A')| > n / 2 and |B^m_{S \ W}(B')| > n / 2, hence a path of length ≤ 2m!
  have hconnect_large : ∀ (A' B' : Finset V), A' ⊆ S \ W → B' ⊆ S \ W →
      t / 2 ≤ (A'.card : ℝ) → t / 2 ≤ (B'.card : ℝ) →
      (W.card : ℝ) ≤ (A'.card : ℝ) * rho (A'.card : ℝ) ε₁ t / 4 →
      (W.card : ℝ) ≤ (B'.card : ℝ) * rho (B'.card : ℝ) ε₁ t / 4 →
      ∃ u ∈ A', ∃ v ∈ B', ∃ p : G.Walk u v,
        p.IsPath ∧ p.length ≤ 2 * m ∧ ∀ w ∈ p.support, w ∈ S \ W := by
    intro A' B' hA'W hB'W hA'_lo hB'_lo hWA' hWB'
    have hW_sdiff_A' : W ⊆ S \ A' := by
      intro w hw; rw [Finset.mem_sdiff]
      refine ⟨hW_sub_S hw, fun h => (Finset.mem_sdiff.mp (hA'W h)).2 hw⟩
    have hW_sdiff_B' : W ⊆ S \ B' := by
      intro w hw; rw [Finset.mem_sdiff]
      refine ⟨hW_sub_S hw, fun h => (Finset.mem_sdiff.mp (hB'W h)).2 hw⟩
    have hballA := (hlim G S A' W ∅ ∅ d hd_d1 hd_le hexp (hA'W.trans Finset.sdiff_subset)
      hW_sdiff_A' (Finset.empty_subset _) (Finset.empty_subset _) hA'_lo hWA'
      (Finset.disjoint_empty_right _) (by simp) (hasLimitedContact_empty G S A' 1)).2
    have hballB := (hlim G S B' W ∅ ∅ d hd_d1 hd_le hexp (hB'W.trans Finset.sdiff_subset)
      hW_sdiff_B' (Finset.empty_subset _) (Finset.empty_subset _) hB'_lo hWB'
      (Finset.disjoint_empty_right _) (by simp) (hasLimitedContact_empty G S B' 1)).2
    have hSW_eq : S \ (W ∪ ∅ ∪ ∅) = S \ W := by simp
    rw [hSW_eq] at hballA hballB
    have hinter : (ball G (S \ W) A' m ∩ ball G (S \ W) B' m).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (ball G (S \ W) A' m) (ball G (S \ W) B' m) :=
        Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hsub : ball G (S \ W) A' m ∪ ball G (S \ W) B' m ⊆ S :=
        Finset.union_subset ((ball_subset_S G (S \ W) A' m).trans Finset.sdiff_subset)
          ((ball_subset_S G (S \ W) B' m).trans Finset.sdiff_subset)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      have hcard_r : ((ball G (S \ W) A' m).card : ℝ) + ((ball G (S \ W) B' m).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast hcard
      linarith
    obtain ⟨u, hu, v, hv, p, hp, hplen, hpsup⟩ := exists_path_of_ball_inter hinter
    exact ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, p, hp, by omega, hpsup⟩
  have hA_SW : A ⊆ S \ W := by
    intro a ha; rw [Finset.mem_sdiff]
    exact ⟨hAS ha, fun h => (Finset.mem_sdiff.mp (hWS h)).2 (Finset.mem_union_left _ ha)⟩
  have hB_SW : B ⊆ S \ W := by
    intro b hb; rw [Finset.mem_sdiff]
    exact ⟨hBS hb, fun h => (Finset.mem_sdiff.mp (hWS h)).2 (Finset.mem_union_right _ hb)⟩
  by_cases hx_big : t / 2 ≤ x
  · have hA_t : t / 2 ≤ (A.card : ℝ) := hx_big.trans hA_lo
    have hB_t : t / 2 ≤ (B.card : ℝ) := hx_big.trans hB_lo
    have hWA : (W.card : ℝ) ≤ (A.card : ℝ) * rho (A.card : ℝ) ε₁ t / 4 := by
      have h1 : (W.card : ℝ) ≤ 10 * (A.card : ℝ) / (Real.log n) ^ 3 :=
        hW_le_div.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      exact h1.trans (hrho_step A hAS hA_t)
    have hWB : (W.card : ℝ) ≤ (B.card : ℝ) * rho (B.card : ℝ) ε₁ t / 4 := by
      have h1 : (W.card : ℝ) ≤ 10 * (B.card : ℝ) / (Real.log n) ^ 3 :=
        hW_le_div.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      exact h1.trans (hrho_step B hBS hB_t)
    obtain ⟨u, hu, v, hv, p, hp, hplen, hpsup⟩ := hconnect_large A B hA_SW hB_SW hA_t hB_t hWA hWB
    refine ⟨u, hu, v, hv, p, hp, ?_, hpsup⟩
    have h1 : (p.length : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hplen
    have h2 : 2 * (16 / ε₁ * (Real.log n) ^ 3) ≤ 40 / ε₁ * (Real.log n) ^ 3 := by
      have hpos : 0 ≤ (1 / ε₁) * (Real.log n) ^ 3 := by positivity
      have heq1 : 2 * (16 / ε₁ * (Real.log n) ^ 3) = 32 * ((1 / ε₁) * (Real.log n) ^ 3) := by ring
      have heq2 : 40 / ε₁ * (Real.log n) ^ 3 = 40 * ((1 / ε₁) * (Real.log n) ^ 3) := by ring
      linarith only [hpos, heq1, heq2]
    linarith only [h1, hm_le, h2]
  · push Not at hx_big
    -- x < t / 2 < d / 2. Expand A and B by 1 step inside S \ W!
    let A' := ball G (S \ W) A 1
    let B' := ball G (S \ W) B 1
    have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith only [hx_ge1, hA_lo]))
    have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith only [hx_ge1, hB_lo]))
    have hW_lt : (W.card : ℝ) ≤ 10 * d / (Real.log d) ^ 3 := by
      have hx_d : x ≤ d := by dsimp [t] at hx_big; nlinarith
      have hlog_mono : Real.log d ≤ Real.log n := Real.log_le_log hd_pos hd_le
      have hlog_d_pos : 0 < Real.log d := by
        have : 0 < 80 / ε₁ := by positivity
        linarith
      calc (W.card : ℝ) ≤ 10 * x / (Real.log n) ^ 3 := hW_le_div
        _ ≤ 10 * d / (Real.log n) ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 10 * d / (Real.log d) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hlog_d_pos 3)
              (pow_le_pow_left₀ hlog_d_pos.le hlog_mono 3)
    have hball1_ge : ∀ (C : Finset V), C ⊆ S \ W → C.Nonempty →
        d / 2 ≤ ((ball G (S \ W) C 1).card : ℝ) := by
      intro C hCW ⟨c, hc⟩
      have hcS : c ∈ S := (Finset.mem_sdiff.mp (hCW hc)).1
      have hsub : nbrIn G S c \ W ⊆ ball G (S \ W) C 1 := by
        intro z hz
        rw [Finset.mem_sdiff, mem_nbrIn] at hz
        rw [ball_succ, Finset.mem_union]
        by_cases hzC : z ∈ C
        · left; rw [ball_zero]; exact Finset.mem_inter.mpr ⟨hzC, hCW hzC⟩
        · right
          rw [mem_nbrSet]
          refine ⟨Finset.mem_sdiff.mpr ⟨hz.1.1, hz.2⟩, fun h => hzC (Finset.mem_inter.mp h).1, c, ?_, hz.1.2⟩
          rw [ball_zero]; exact Finset.mem_inter.mpr ⟨hc, hCW hc⟩
      have hcard1 : (nbrIn G S c).card - W.card ≤ (nbrIn G S c \ W).card :=
        Finset.le_card_sdiff W (nbrIn G S c)
      have hcard2 : (nbrIn G S c \ W).card ≤ (ball G (S \ W) C 1).card := Finset.card_le_card hsub
      have hdeg := hmindeg c hcS
      have hdiff : (degIn G S c : ℝ) - (W.card : ℝ) ≤ ((ball G (S \ W) C 1).card : ℝ) := by
        by_cases hle : W.card ≤ (nbrIn G S c).card
        · have : ((nbrIn G S c).card : ℝ) - (W.card : ℝ) ≤ ((ball G (S \ W) C 1).card : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr (hcard1.trans hcard2)
            rwa [Nat.cast_sub hle] at this
          exact this
        · push Not at hle
          have : (degIn G S c : ℝ) - (W.card : ℝ) ≤ 0 := by
            have : ((nbrIn G S c).card : ℝ) < (W.card : ℝ) := Nat.cast_lt.mpr hle
            dsimp [degIn]; linarith
          linarith [Nat.cast_nonneg (α := ℝ) (ball G (S \ W) C 1).card]
      linarith
    have hA'_ge : d / 2 ≤ (A'.card : ℝ) := hball1_ge A hA_SW hA_ne
    have hB'_ge : d / 2 ≤ (B'.card : ℝ) := hball1_ge B hB_SW hB_ne
    have hA'_t : t / 2 ≤ (A'.card : ℝ) := by dsimp [t]; nlinarith only [hA'_ge, hε₂_lt, hd_pos]
    have hB'_t : t / 2 ≤ (B'.card : ℝ) := by dsimp [t]; nlinarith only [hB'_ge, hε₂_lt, hd_pos]
    have hA'_SW : A' ⊆ S \ W := ball_subset_S G (S \ W) A 1
    have hB'_SW : B' ⊆ S \ W := ball_subset_S G (S \ W) B 1
    have hWA' : (W.card : ℝ) ≤ (A'.card : ℝ) * rho (A'.card : ℝ) ε₁ t / 4 := by
      have h1 : (W.card : ℝ) ≤ 10 * (A'.card : ℝ) / (Real.log n) ^ 3 :=
        hW_le_div.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      exact h1.trans (hrho_step A' (hA'_SW.trans Finset.sdiff_subset) hA'_t)
    have hWB' : (W.card : ℝ) ≤ (B'.card : ℝ) * rho (B'.card : ℝ) ε₁ t / 4 := by
      have h1 : (W.card : ℝ) ≤ 10 * (B'.card : ℝ) / (Real.log n) ^ 3 :=
        hW_le_div.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      exact h1.trans (hrho_step B' (hB'_SW.trans Finset.sdiff_subset) hB'_t)
    obtain ⟨u', hu', v', hv', p, _, hplen, hpsup⟩ := hconnect_large A' B' hA'_SW hB'_SW hA'_t hB'_t hWA' hWB'
    obtain ⟨u, hu, pu, _, hpu_len, hpu_sup⟩ := (mem_ball_iff_exists_path G (S \ W) A 1 u').mp hu'
    obtain ⟨v, hv, pv, _, hpv_len, hpv_sup⟩ := (mem_ball_iff_exists_path G (S \ W) B 1 v').mp hv'
    let q := ((pu.append p).append pv.reverse).bypass
    refine ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, q,
      SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
    · have hq_le : q.length ≤ 2 * m + 2 := by
        calc q.length ≤ ((pu.append p).append pv.reverse).length :=
              SimpleGraph.Walk.length_bypass_le_length _
          _ = pu.length + p.length + pv.length := by simp
          _ ≤ 1 + 2 * m + 1 := by omega
          _ = 2 * m + 2 := by omega
      have h1 : (q.length : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hq_le
      have heq : 2 * (16 / ε₁ * (Real.log n) ^ 3) + 8 / ε₁ * (Real.log n) ^ 3 =
          40 / ε₁ * (Real.log n) ^ 3 := by ring
      linarith only [h1, hm_le, hn_2, heq]
    · intro w hw
      have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw'
      rcases hw' with (hw1 | hw2) | hw3
      · exact hpu_sup w hw1
      · exact hpsup w hw2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw3
        exact hpv_sup w hw3

end NewConnect

section LemNewbit

variable {V : Type*} [DecidableEq V]

/-- Number of subsets of `U` of cardinality at most `s` is at most `(U.card + 1)^s`. -/
lemma card_powerset_filter_card_le (U : Finset V) (s : ℕ) :
    (U.powerset.filter (fun Z => Z.card ≤ s)).card ≤ (U.card + 1) ^ s := by
  classical
  -- Surject `Fin s → Option U` onto `{Z ∈ U.powerset | Z.card ≤ s}` via image of `some` values.
  let toSet : (Fin s → Option U) → Finset V := fun f =>
    Finset.univ.biUnion (fun i => match f i with | none => ∅ | some x => {x.1})
  have hsurj : U.powerset.filter (fun Z => Z.card ≤ s) ⊆ Finset.univ.image toSet := by
    intro Z hZ
    rw [Finset.mem_filter, Finset.mem_powerset] at hZ
    obtain ⟨hZU, hZcard⟩ := hZ
    rw [Finset.mem_image]
    let e : Fin Z.card ≃ Z := (Fintype.equivFinOfCardEq (by simp)).symm
    let f : Fin s → Option U := fun i =>
      if hi : i.1 < Z.card then some ⟨(e ⟨i.1, hi⟩).1, hZU (e ⟨i.1, hi⟩).2⟩ else none
    refine ⟨f, Finset.mem_univ f, ?_⟩
    ext v
    simp only [toSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [f] at hi
      split_ifs at hi with hlt
      · simp only [Finset.mem_singleton] at hi
        rw [hi]; exact (e ⟨i.1, hlt⟩).2
      · simp at hi
    · intro hvZ
      let idx := e.symm ⟨v, hvZ⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hZcard⟩, ?_⟩
      dsimp [f]
      rw [dif_pos idx.2]
      simp [idx]
  calc (U.powerset.filter (fun Z => Z.card ≤ s)).card
      ≤ (Finset.univ.image toSet).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin s → Option U)).card := Finset.card_image_le
    _ = (U.card + 1) ^ s := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_fin]

set_option maxHeartbeats 1200000 in
/-- Lemma 3.5 of Liu–Montgomery (2023) / Lemma A.4 of MMPS26 (`lem-newbit`):
Non-bipartite version with `(1 - 2 * ε₂) * d` degree bound into `U` (in fact `≤ d` suffices). -/
theorem lem_newbit (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ {ι : Type*} [DecidableEq ι]
      (G : SimpleGraph V) (S U : Finset V) (I : Finset ι) (Vs : ι → Finset V) (d : ℝ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      U ⊆ S →
      (U.card : ℝ) ≤ Real.exp ((Real.log (Real.log (S.card : ℝ))) ^ 2) →
      (∀ i ∈ I, Vs i ⊆ S \ U) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Vs i) (Vs j)) →
      (∀ i ∈ I, ε₂ * d ≤ ((Vs i).card : ℝ) ∧
        ((Vs i).card : ℝ) ≤ Real.exp ((Real.log (Real.log (S.card : ℝ))) ^ 2)) →
      (∀ i ∈ I, ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
        5 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10) →
      (∀ i ∈ I, ∀ v ∈ Vs i, ((nbrIn G U v).card : ℝ) ≤ d) →
      ((I.biUnion Vs).card : ℝ) < (S.card : ℝ) ^ (1 / 8 : ℝ) := by
  -- Set up asymptotic thresholds for both Case 1 (large V_i) and Case 2 (small V_i).
  have hev : ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧
      15 / ε₂ ≤ x ∧
      Real.exp ((Real.log (Real.log x)) ^ 2) ≥ 10 ∧
      Real.exp (3 * (Real.log (Real.log x)) ^ 2) ≤ x / 2 ∧
      2 * Real.exp (3 * (Real.log (Real.log x)) ^ 2) ≤ x ^ (1 / 8 : ℝ) ∧
      2 * Real.exp ((Real.log (Real.log x)) ^ 2) * (Real.log x) ^ 3 ≤ ε₁ * Real.exp (2 * (Real.log (Real.log x)) ^ 2) / 2 ∧
      5 * (10 : ℝ) ^ 10 * (9 * (Real.log (Real.log x)) ^ 4) ≤ ε₁ * (Real.log (Real.log x)) ^ 10 / 2 ∧
      (Real.log x) ^ (1 / 4 : ℝ) * ((Real.log (Real.log x)) ^ 2 + 1) ≤ (Real.log x) ^ (1 / 3 : ℝ) ∧
      2 * (Real.log x) ^ (1 / 2 : ℝ) * Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 8 : ℝ) ∧
      2 * (Real.log x) ^ (3 / 10 : ℝ) ≤ x / 2 ∧
      (27 : ℝ) * (Real.log (ε₂ * x)) ^ 2 ≤ ε₁ * ε₂ * (ε₂ * x) / 2 ∧
      (5 * 9 : ℝ) * (Real.log (ε₂ * x)) ^ 2 ≤ ε₁ * (Real.log (ε₂ * x)) ^ 10 / 2 := by
    have ha1 : ∀ᶠ x : ℝ in atTop, Real.exp (3 * (Real.log (Real.log x)) ^ 2) ≤ x / 2 := by
      have h := eventually_exp_log_log_pow_le_rpow 2 (a := (1 : ℝ) / 3) (by norm_num) 2
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hcube := pow_le_pow_left₀ (by positivity) hx 3
      have hl : (2 * Real.exp ((Real.log (Real.log x)) ^ 2)) ^ 3 =
          8 * Real.exp (3 * (Real.log (Real.log x)) ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      have hr : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [hl, hr] at hcube
      have hexp_pos : 0 < Real.exp (3 * (Real.log (Real.log x)) ^ 2) := Real.exp_pos _
      linarith only [hcube, hexp_pos]
    have ha2 : ∀ᶠ x : ℝ in atTop, 2 * Real.exp (3 * (Real.log (Real.log x)) ^ 2) ≤ x ^ (1 / 8 : ℝ) := by
      have h := eventually_exp_log_log_pow_le_rpow 2 (a := (1 : ℝ) / 24) (by norm_num) 2
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hcube := pow_le_pow_left₀ (by positivity) hx 3
      have hl : (2 * Real.exp ((Real.log (Real.log x)) ^ 2)) ^ 3 =
          8 * Real.exp (3 * (Real.log (Real.log x)) ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      have hr : (x ^ ((1 : ℝ) / 24)) ^ 3 = x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [hl, hr] at hcube
      have hexp_pos : 0 < Real.exp (3 * (Real.log (Real.log x)) ^ 2) := Real.exp_pos _
      linarith only [hcube, hexp_pos]
    have ha3 : ∀ᶠ x : ℝ in atTop,
        2 * Real.exp ((Real.log (Real.log x)) ^ 2) * (Real.log x) ^ 3 ≤
          ε₁ * Real.exp (2 * (Real.log (Real.log x)) ^ 2) / 2 := by
      filter_upwards [eventually_log_pow_le_exp_log_log_sq 3 (4 / ε₁)] with x hx
      have h1 : 4 / ε₁ * (Real.log x) ^ 3 ≤ Real.exp ((Real.log (Real.log x)) ^ 2) := hx
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (ε₁ / 2) * Real.exp ((Real.log (Real.log x)) ^ 2))
      have hl : ε₁ / 2 * Real.exp ((Real.log (Real.log x)) ^ 2) * (4 / ε₁ * (Real.log x) ^ 3) =
          2 * Real.exp ((Real.log (Real.log x)) ^ 2) * (Real.log x) ^ 3 := by field_simp; ring
      have hr : ε₁ / 2 * Real.exp ((Real.log (Real.log x)) ^ 2) * Real.exp ((Real.log (Real.log x)) ^ 2) =
          ε₁ * Real.exp (2 * (Real.log (Real.log x)) ^ 2) / 2 := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      linarith
    have ha4 : ∀ᶠ x : ℝ in atTop,
        5 * (10 : ℝ) ^ 10 * (9 * (Real.log (Real.log x)) ^ 4) ≤
          ε₁ * (Real.log (Real.log x)) ^ 10 / 2 := by
      filter_upwards [eventually_log_log_ge (max (2 * 5 * (10 : ℝ) ^ 10 * 9 / ε₁ + 1) 2)] with x hx
      have hge2 : 2 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hx
      have hbig : 2 * 5 * (10 : ℝ) ^ 10 * 9 / ε₁ ≤ Real.log (Real.log x) := by
        linarith [(le_max_left _ _).trans hx]
      have hpow : Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 6 := by
        calc Real.log (Real.log x) = (Real.log (Real.log x)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (Real.log x)) ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
      have hmul : 2 * 5 * (10 : ℝ) ^ 10 * 9 ≤ ε₁ * (Real.log (Real.log x)) ^ 6 := by
        have := (div_le_iff₀ hε₁).mp hbig
        nlinarith
      have h10 : (Real.log (Real.log x)) ^ 10 = (Real.log (Real.log x)) ^ 6 * (Real.log (Real.log x)) ^ 4 := by ring
      rw [h10]
      nlinarith [pow_pos (by linarith : 0 < Real.log (Real.log x)) 4]
    have ha5 : ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ (1 / 4 : ℝ) * ((Real.log (Real.log x)) ^ 2 + 1) ≤ (Real.log x) ^ (1 / 3 : ℝ) := by
      have h := eventually_mul_log_pow_le_rpow 2 (a := (1 : ℝ) / 12) (by norm_num) 2
      filter_upwards [Real.tendsto_log_atTop.eventually h, eventually_log_log_ge 2, eventually_log_ge 2] with x hx hll hl
      have h1 : (Real.log (Real.log x)) ^ 2 + 1 ≤ 2 * (Real.log (Real.log x)) ^ 2 := by nlinarith
      have h2 : (Real.log (Real.log x)) ^ 2 + 1 ≤ (Real.log x) ^ (1 / 12 : ℝ) := h1.trans hx
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by linarith) (1 / 4 : ℝ))
      rw [← Real.rpow_add (by linarith)] at h3
      have : (1 / 4 : ℝ) + 1 / 12 = 1 / 3 := by norm_num
      rwa [this] at h3
    have ha6 : ∀ᶠ x : ℝ in atTop,
        2 * (Real.log x) ^ (1 / 2 : ℝ) * Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 8 : ℝ) := by
      have h1 := eventually_mul_log_pow_le_rpow 1 (a := (1 : ℝ) / 16) (by norm_num) 2
      filter_upwards [h1, eventually_ge_atTop (Real.exp 256)] with x hx1 hx2
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx2
      have hlogx : (256 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx2
      have hlogx_pos : 0 < Real.log x := by linarith
      have hpow1 : (Real.log x) ^ (1 / 2 : ℝ) ≤ Real.log x := by
        calc (Real.log x) ^ (1 / 2 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log x := Real.rpow_one _
      have hpart1 : 2 * (Real.log x) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
        have : 2 * (Real.log x) ^ (1 / 2 : ℝ) ≤ 2 * (Real.log x) ^ 1 := by
          rw [pow_one]; linarith
        exact this.trans hx1
      have hpart2 : Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 16 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]
        apply Real.exp_le_exp.mpr
        -- Show (log x)^(1/3) ≤ (1/16) * log x, i.e., 16 ≤ (log x)^(2/3), from log x ≥ 256 = 16^2!
        have h16 : (16 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) := by
          have hc : (16 : ℝ) ^ 3 ≤ ((Real.log x) ^ (2 / 3 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast ((Real.log x) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlogx_pos.le]
            have heq : (2 / 3 : ℝ) * (3 : ℕ) = 2 := by norm_num
            rw [heq, Real.rpow_two]
            nlinarith only [hlogx]
          by_contra hlt
          push Not at hlt
          have hnn : 0 ≤ (Real.log x) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hlogx_pos.le _
          have : ((Real.log x) ^ (2 / 3 : ℝ)) ^ 3 < (16 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ hlt hnn (by norm_num)
          linarith
        have hmul := mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hlogx_pos.le (1 / 3 : ℝ))
        rw [← Real.rpow_add hlogx_pos] at hmul
        have heq : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
        rw [heq, Real.rpow_one] at hmul
        linarith
      calc 2 * (Real.log x) ^ (1 / 2 : ℝ) * Real.exp ((Real.log x) ^ (1 / 3 : ℝ))
          ≤ x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) :=
            mul_le_mul hpart1 hpart2 (Real.exp_pos _).le (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have ha7 : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ (3 / 10 : ℝ) ≤ x / 2 := by
      filter_upwards [eventually_mul_log_pow_le_rpow 1 (a := 1) zero_lt_one 4,
                      eventually_ge_atTop (Real.exp 1)] with x hx1 hx2
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx2
      have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx2
      have hpow : (Real.log x) ^ (3 / 10 : ℝ) ≤ Real.log x := by
        calc (Real.log x) ^ (3 / 10 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlogx (by norm_num)
          _ = Real.log x := Real.rpow_one _
      rw [pow_one, Real.rpow_one] at hx1
      linarith
    have ha8 : ∀ᶠ x : ℝ in atTop, (27 : ℝ) * (Real.log (ε₂ * x)) ^ 2 ≤ ε₁ * ε₂ * (ε₂ * x) / 2 := by
      have h := eventually_mul_log_pow_le_rpow 2 (a := 1) zero_lt_one (54 / (ε₁ * ε₂))
      have htend : Tendsto (fun x : ℝ => ε₂ * x) atTop atTop :=
        tendsto_id.const_mul_atTop hε₂
      filter_upwards [htend.eventually h] with x hx
      rw [Real.rpow_one] at hx
      have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ε₁ * ε₂ / 2)
      have hl : ε₁ * ε₂ / 2 * (54 / (ε₁ * ε₂) * (Real.log (ε₂ * x)) ^ 2) =
          27 * (Real.log (ε₂ * x)) ^ 2 := by field_simp; ring
      have hr : ε₁ * ε₂ / 2 * (ε₂ * x) = ε₁ * ε₂ * (ε₂ * x) / 2 := by ring
      linarith
    have ha9 : ∀ᶠ x : ℝ in atTop,
        (5 * 9 : ℝ) * (Real.log (ε₂ * x)) ^ 2 ≤ ε₁ * (Real.log (ε₂ * x)) ^ 10 / 2 := by
      have htend : Tendsto (fun x : ℝ => ε₂ * x) atTop atTop :=
        tendsto_id.const_mul_atTop hε₂
      filter_upwards [htend.eventually (eventually_log_ge (max (90 / ε₁ + 1) 2))] with x hx
      have hge2 : 2 ≤ Real.log (ε₂ * x) := (le_max_right _ _).trans hx
      have hbig : 90 / ε₁ ≤ Real.log (ε₂ * x) := by linarith [(le_max_left _ _).trans hx]
      have hpow : Real.log (ε₂ * x) ≤ (Real.log (ε₂ * x)) ^ 8 := by
        calc Real.log (ε₂ * x) = (Real.log (ε₂ * x)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (ε₂ * x)) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
      have hmul : 90 ≤ ε₁ * (Real.log (ε₂ * x)) ^ 8 := by
        have := (div_le_iff₀ hε₁).mp hbig
        nlinarith
      have h10 : (Real.log (ε₂ * x)) ^ 10 = (Real.log (ε₂ * x)) ^ 8 * (Real.log (ε₂ * x)) ^ 2 := by ring
      rw [h10]
      nlinarith [pow_pos (by linarith : 0 < Real.log (ε₂ * x)) 2]
    filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (15 / ε₂),
      eventually_log_log_ge 3, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9] with
      x h1 h2 hll h3 h4 h5 h6 h7 h8 h9 h10 h11
    refine ⟨h1, h2, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hsq : (9 : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
    have hexp : (10 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    exact hexp.trans (Real.exp_le_exp.mpr hsq)
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ (max 100 (max (Real.exp (Real.exp 4) / ε₂) (Real.exp ((1 / ε₂) ^ 20)))),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro ι _ G S U I Vs d hd_ge hd_le hexp hUS hU_card hVs_sub hVs_disj hVs_card hVs_nbr hVs_U
  have hd_d₀ : d₀ ≤ d := (le_max_left _ _).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  have hd_big_e : Real.exp (Real.exp 4) / ε₂ ≤ d :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd_ge))
  have hd_inv20 : Real.exp ((1 / ε₂) ^ 20) ≤ d :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd_ge))
  obtain ⟨hd_100, hd_15, _, _, _, _, _, _, _, _, hd_r2, hd_r10⟩ := hd₀_prop d hd_d₀
  obtain ⟨hn_100, _, hn_D10, hn_D3_half, hn_D3_n8, hn_case1a, hn_case1b, hn_exp_s, hn_pigeon, hn_r3_half, _, _⟩ :=
    hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  set t : ℝ := ε₂ * d
  set D : ℝ := Real.exp ((Real.log (Real.log n)) ^ 2)
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := by linarith
  have ht_pos : 0 < t := mul_pos hε₂ hd_pos
  have h15_le_t : 15 ≤ t := by dsimp [t]; have := (div_le_iff₀ hε₂).mp hd_15; linarith only [this]
  have ht_ge_ee : Real.exp (Real.exp 4) ≤ t := by
    dsimp [t]; have := (div_le_iff₀ hε₂).mp hd_big_e; linarith only [this]
  have hlogt_ge : Real.exp 4 ≤ Real.log t :=
    (Real.le_log_iff_exp_le ht_pos).mpr ht_ge_ee
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le (Real.exp_pos 4) hlogt_ge
  have hlogn_ge : Real.exp 4 ≤ Real.log n := by
    have : t ≤ n := by dsimp [t]; nlinarith only [hd_le, hε₂_lt, hd_pos]
    exact hlogt_ge.trans (Real.log_le_log ht_pos this)
  have hlogn_pos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos 4) hlogn_ge
  have hlln_ge4 : 4 ≤ Real.log (Real.log n) :=
    (Real.le_log_iff_exp_le hlogn_pos).mpr hlogn_ge
  have hD_pos : 0 < D := Real.exp_pos _
  -- Helper: for any subset W ⊆ S with t ≤ |W| ≤ n / 2, |N_S(W)| ≥ ε₁ * |W| / (log |W|)^2
  have hexp_log : ∀ (W : Finset V), W ⊆ S → t ≤ (W.card : ℝ) → (W.card : ℝ) ≤ n / 2 →
      ε₁ * (W.card : ℝ) / (Real.log (W.card : ℝ)) ^ 2 ≤ ((nbrSet G S W).card : ℝ) := by
    intro W hWS hW_lo hW_hi
    have h1 := hexp W hWS (by linarith only [hW_lo, ht_pos]) hW_hi
    have hrho : ε₁ / (Real.log (W.card : ℝ)) ^ 2 ≤ rho (W.card : ℝ) ε₁ t := by
      dsimp [rho]
      rw [if_neg (by linarith only [hW_lo, ht_pos])]
      have harg_le : 15 * (W.card : ℝ) / t ≤ (W.card : ℝ) := by
        rw [div_le_iff₀ ht_pos]; nlinarith only [h15_le_t, hW_lo, ht_pos]
      have harg_pos : 0 < 15 * (W.card : ℝ) / t := by
        have hW_pos : 0 < (W.card : ℝ) := lt_of_lt_of_le ht_pos hW_lo
        positivity
      have hlog_pos : 0 < Real.log (15 * (W.card : ℝ) / t) := by
        have h3 : (3 : ℝ) ≤ 15 * (W.card : ℝ) / t := by rw [le_div_iff₀ ht_pos]; linarith only [hW_lo, ht_pos]
        exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
      exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
        (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log harg_pos harg_le) 2)
    have hmul := mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg W.card)
    have heq : ε₁ / (Real.log (W.card : ℝ)) ^ 2 * (W.card : ℝ) =
        ε₁ * (W.card : ℝ) / (Real.log (W.card : ℝ)) ^ 2 := by ring
    linarith only [h1, hmul, heq]
  -- Suppose for contradiction that |⋃_{i ∈ I} V_i| ≥ n^(1/8).
  by_contra hnot
  push Not at hnot
  let I₁ := I.filter (fun i => (Real.log n) ^ (1 / 10 : ℝ) ≤ ((Vs i).card : ℝ))
  let I₂ := I.filter (fun i => ¬ ((Real.log n) ^ (1 / 10 : ℝ) ≤ ((Vs i).card : ℝ)))
  have hI_split : I.biUnion Vs = I₁.biUnion Vs ∪ I₂.biUnion Vs := by
    ext v; simp only [I₁, I₂, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hv⟩
      by_cases h : (Real.log n) ^ (1 / 10 : ℝ) ≤ ((Vs i).card : ℝ)
      · left; exact ⟨i, ⟨hi, h⟩, hv⟩
      · right; exact ⟨i, ⟨hi, h⟩, hv⟩
    · rintro (⟨i, ⟨hi, _⟩, hv⟩ | ⟨i, ⟨hi, _⟩, hv⟩) <;> exact ⟨i, hi, hv⟩
  have hcard_split : ((I.biUnion Vs).card : ℝ) ≤ ((I₁.biUnion Vs).card : ℝ) + ((I₂.biUnion Vs).card : ℝ) := by
    rw [hI_split]
    exact_mod_cast Finset.card_union_le _ _
  -- Case 1: |⋃_{i ∈ I₁} V_i| ≥ n^(1/8) / 2
  by_cases hcase1 : n ^ (1 / 8 : ℝ) / 2 ≤ ((I₁.biUnion Vs).card : ℝ)
  · have hsum_le : ((I₁.biUnion Vs).card : ℝ) ≤ (I₁.card : ℝ) * D := by
      have h1 : (I₁.biUnion Vs).card ≤ ∑ i ∈ I₁, (Vs i).card := Finset.card_biUnion_le
      have h2 : ((I₁.biUnion Vs).card : ℝ) ≤ ∑ i ∈ I₁, ((Vs i).card : ℝ) := by exact_mod_cast h1
      have h3 : ∑ i ∈ I₁, ((Vs i).card : ℝ) ≤ ∑ _i ∈ I₁, D :=
        Finset.sum_le_sum fun i hi => (hVs_card i (Finset.mem_filter.mp hi).1).2
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      linarith
    have hD3_le : D ^ 3 ≤ n ^ (1 / 8 : ℝ) / 2 := by
      have h3 : D ^ 3 = Real.exp (3 * (Real.log (Real.log n)) ^ 2) := by
        dsimp [D]; rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hD2_le : D ^ 2 ≤ (I₁.card : ℝ) := by
      have h1 : D ^ 2 * D = D ^ 3 := by ring
      nlinarith
    let m₁ : ℕ := Nat.floor (D ^ 2)
    have hm₁_le : m₁ ≤ I₁.card := Nat.floor_le_of_le hD2_le
    have hm₁_ge : D ^ 2 / 2 ≤ (m₁ : ℝ) := by
      have hfl : D ^ 2 - 1 < (m₁ : ℝ) := Nat.sub_one_lt_floor _
      have hD2_big : 2 ≤ D ^ 2 := by nlinarith
      linarith
    obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq hm₁_le
    let W := I₀.biUnion Vs
    have hI₀_I : I₀ ⊆ I := hI₀_sub.trans (Finset.filter_subset _ _)
    have hW_card_eq : W.card = ∑ i ∈ I₀, (Vs i).card :=
      Finset.card_biUnion fun i hi j hj hij => hVs_disj i (hI₀_I hi) j (hI₀_I hj) hij
    have hW_ge_D2 : D ^ 2 / 2 ≤ (W.card : ℝ) := by
      have hge1 : ∀ i ∈ I₀, (1 : ℝ) ≤ ((Vs i).card : ℝ) := fun i hi => by
        have := (hVs_card i (hI₀_I hi)).1; linarith
      have hsum : (I₀.card : ℝ) ≤ ∑ i ∈ I₀, ((Vs i).card : ℝ) := by
        calc (I₀.card : ℝ) = ∑ _i ∈ I₀, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ I₀, ((Vs i).card : ℝ) := Finset.sum_le_sum hge1
      rw [hW_card_eq, Nat.cast_sum]
      rw [hI₀_card] at hsum
      linarith
    have hW_ge_t : t ≤ (W.card : ℝ) := by
      have hm₁_pos : 0 < m₁ := by
        have : (0 : ℝ) < (m₁ : ℝ) := by linarith [show 0 < D ^ 2 / 2 by positivity]
        exact Nat.cast_pos.mp this
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hI₀_card.symm ▸ hm₁_pos)
      have hsub : Vs i₀ ⊆ W := Finset.subset_biUnion_of_mem Vs hi₀
      have := (hVs_card i₀ (hI₀_I hi₀)).1
      have : ((Vs i₀).card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith
    have hW_le_D3 : (W.card : ℝ) ≤ D ^ 3 := by
      rw [hW_card_eq, Nat.cast_sum]
      have hsum : ∑ i ∈ I₀, ((Vs i).card : ℝ) ≤ ∑ _i ∈ I₀, D :=
        Finset.sum_le_sum fun i hi => (hVs_card i (hI₀_I hi)).2
      rw [Finset.sum_const, nsmul_eq_mul, hI₀_card] at hsum
      have hm₁_leD2 : (m₁ : ℝ) ≤ D ^ 2 := Nat.floor_le (by positivity)
      have h3 : D ^ 2 * D = D ^ 3 := by ring
      nlinarith
    have hW_le_half : (W.card : ℝ) ≤ n / 2 := by
      have h3 : D ^ 3 = Real.exp (3 * (Real.log (Real.log n)) ^ 2) := by
        dsimp [D]; rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hW_sub_S : W ⊆ S := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
      exact (Finset.mem_sdiff.mp (hVs_sub i (hI₀_I hi) hvi)).1
    have hexp_W := hexp_log W hW_sub_S hW_ge_t hW_le_half
    have hlogW_le : Real.log (W.card : ℝ) ≤ 3 * (Real.log (Real.log n)) ^ 2 := by
      have hW_pos : 0 < (W.card : ℝ) := by linarith
      calc Real.log (W.card : ℝ) ≤ Real.log (D ^ 3) := Real.log_le_log hW_pos hW_le_D3
        _ = 3 * Real.log D := by rw [Real.log_pow]; norm_num
        _ = 3 * (Real.log (Real.log n)) ^ 2 := by dsimp [D]; rw [Real.log_exp]
    have hlogW_pos : 0 < Real.log (W.card : ℝ) := by
      have : 2 ≤ (W.card : ℝ) := by linarith
      exact Real.log_pos (by linarith)
    -- Upper bound |N_S(W)| ≤ |U| + ∑_{i ∈ I₀} |N_{S\U}(V_i)|
    have hnbr_W : ((nbrSet G S W).card : ℝ) ≤
        D + 5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * (W.card : ℝ) := by
      have h1 : (nbrSet G S W).card ≤ U.card + (nbrSet G (S \ U) W).card := by
        have := card_nbrSet_sdiff_ge G S U W
        have h2 : (nbrSet G S W ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : (nbrSet G (S \ U) W).card ≤ ∑ i ∈ I₀, (nbrSet G (S \ U) (Vs i)).card :=
        (Finset.card_le_card (nbrSet_biUnion_subset I₀ Vs)).trans Finset.card_biUnion_le
      have h1r : ((nbrSet G S W).card : ℝ) ≤ (U.card : ℝ) + ∑ i ∈ I₀, ((nbrSet G (S \ U) (Vs i)).card : ℝ) := by
        have : (nbrSet G S W).card ≤ U.card + ∑ i ∈ I₀, (nbrSet G (S \ U) (Vs i)).card := by omega
        exact_mod_cast this
      have hsum_nbr : ∑ i ∈ I₀, ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
          5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * (W.card : ℝ) := by
        have hterm : ∀ i ∈ I₀, ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
            5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * ((Vs i).card : ℝ) := by
          intro i hi
          have hbig : (Real.log n) ^ (1 / 10 : ℝ) ≤ ((Vs i).card : ℝ) := (Finset.mem_filter.mp (hI₀_sub hi)).2
          have hlog_ge : Real.log (Real.log n) / 10 ≤ Real.log ((Vs i).card : ℝ) := by
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hlogn_pos _) hbig
            rw [Real.log_rpow hlogn_pos] at h1
            linarith
          have hlog_pos : 0 < Real.log (Real.log n) / 10 := by linarith
          have hpow : (Real.log (Real.log n) / 10) ^ 10 ≤ (Real.log ((Vs i).card : ℝ)) ^ 10 :=
            pow_le_pow_left₀ hlog_pos.le hlog_ge 10
          have hbound := hVs_nbr i (hI₀_I hi)
          have hdiv : 5 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 ≤
              5 * ((Vs i).card : ℝ) / (Real.log (Real.log n) / 10) ^ 10 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hlog_pos 10) hpow
          have hsimp : 5 * ((Vs i).card : ℝ) / (Real.log (Real.log n) / 10) ^ 10 =
              5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * ((Vs i).card : ℝ) := by ring
          linarith
        calc ∑ i ∈ I₀, ((nbrSet G (S \ U) (Vs i)).card : ℝ)
            ≤ ∑ i ∈ I₀, (5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * ((Vs i).card : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = 5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * ∑ i ∈ I₀, ((Vs i).card : ℝ) := by
              rw [← Finset.mul_sum]
          _ = 5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * (W.card : ℝ) := by
              rw [hW_card_eq, Nat.cast_sum]
      linarith
    -- Contradict hexp_W using hn_case1a and hn_case1b!
    have hD_lt : D < ε₁ * (W.card : ℝ) / (2 * (Real.log (W.card : ℝ)) ^ 2) := by
      have hW_pos : 0 < (W.card : ℝ) := lt_of_lt_of_le ht_pos hW_ge_t
      have hlogW_le_n : Real.log (W.card : ℝ) ≤ Real.log n :=
        Real.log_le_log hW_pos (by linarith only [hW_le_half, hn_pos])
      have hD2_eq : D ^ 2 = Real.exp (2 * (Real.log (Real.log n)) ^ 2) := by
        dsimp [D]; rw [← Real.exp_nat_mul]; norm_num
      have h2 : 2 * D * (Real.log n) ^ 3 ≤ ε₁ * D ^ 2 / 2 := by
        rw [hD2_eq]; exact hn_case1a
      have h3 : ε₁ * D ^ 2 / 2 ≤ ε₁ * (W.card : ℝ) := by
        nlinarith only [hε₁, hW_ge_D2, hD_pos]
      rw [lt_div_iff₀ (by positivity)]
      -- Strictly less because 2 * (log W)^2 < 2 * (log n)^3 (since log W ≤ log n and log n > 1)!
      have hstrict : (Real.log (W.card : ℝ)) ^ 2 < (Real.log n) ^ 3 := by
        have h1 : (Real.log (W.card : ℝ)) ^ 2 ≤ (Real.log n) ^ 2 :=
          pow_le_pow_left₀ hlogW_pos.le hlogW_le_n 2
        have h2' : 1 < Real.log n := by linarith only [hlogn_ge, Real.add_one_le_exp (4 : ℝ)]
        have hsq_pos : 0 < (Real.log n) ^ 2 := pow_pos hlogn_pos 2
        have hcube : (Real.log n) ^ 3 = (Real.log n) ^ 2 * Real.log n := by ring
        nlinarith only [h1, h2', hsq_pos, hcube]
      have h1s : D * (2 * (Real.log (W.card : ℝ)) ^ 2) < 2 * D * (Real.log n) ^ 3 := by
        nlinarith only [hstrict, hD_pos]
      linarith only [h1s, h2, h3]
    have hterm2_le : 5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 * (W.card : ℝ) ≤
        ε₁ * (W.card : ℝ) / (2 * (Real.log (W.card : ℝ)) ^ 2) := by
      have hsq : (Real.log (W.card : ℝ)) ^ 2 ≤ 9 * (Real.log (Real.log n)) ^ 4 := by
        have := pow_le_pow_left₀ hlogW_pos.le hlogW_le 2
        have heq : (3 * (Real.log (Real.log n)) ^ 2) ^ 2 = 9 * (Real.log (Real.log n)) ^ 4 := by ring
        linarith only [this, heq]
      have hdiv : 5 * (10 : ℝ) ^ 10 / (Real.log (Real.log n)) ^ 10 ≤
          ε₁ / (2 * (Real.log (W.card : ℝ)) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 5 * (10 : ℝ) ^ 10 * (2 * (Real.log (W.card : ℝ)) ^ 2) ≤
            2 * (5 * (10 : ℝ) ^ 10 * (9 * (Real.log (Real.log n)) ^ 4)) := by
          linarith only [hsq]
        linarith only [h1, hn_case1b]
      have hmul := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg W.card)
      have heq : ε₁ / (2 * (Real.log (W.card : ℝ)) ^ 2) * (W.card : ℝ) =
          ε₁ * (W.card : ℝ) / (2 * (Real.log (W.card : ℝ)) ^ 2) := by ring
      linarith only [hmul, heq]
    have hsum_half : ε₁ * (W.card : ℝ) / (2 * (Real.log (W.card : ℝ)) ^ 2) +
        ε₁ * (W.card : ℝ) / (2 * (Real.log (W.card : ℝ)) ^ 2) =
        ε₁ * (W.card : ℝ) / (Real.log (W.card : ℝ)) ^ 2 := by ring
    linarith only [hexp_W, hnbr_W, hD_lt, hterm2_le, hsum_half]
  · -- Case 2: |⋃_{i ∈ I₂} V_i| ≥ n^(1/8) / 2
    push Not at hcase1
    have hcase2 : n ^ (1 / 8 : ℝ) / 2 ≤ ((I₂.biUnion Vs).card : ℝ) := by linarith
    have hI₂_I : I₂ ⊆ I := Finset.filter_subset _ _
    let R : ℕ := Nat.floor ((Real.log n) ^ (1 / 10 : ℝ))
    have hR_le : (R : ℝ) ≤ (Real.log n) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    have hcard_in_Icc : ∀ i ∈ I₂, (Vs i).card ∈ Finset.Icc 1 R := by
      intro i hi
      rw [Finset.mem_Icc]
      have hlt : ((Vs i).card : ℝ) < (Real.log n) ^ (1 / 10 : ℝ) := by
        have := (Finset.mem_filter.mp hi).2; push Not at this; exact this
      have hge1 : 1 ≤ (Vs i).card := by
        have : 1 ≤ ((Vs i).card : ℝ) := by linarith [(hVs_card i (hI₂_I hi)).1]
        exact_mod_cast this
      exact ⟨hge1, Nat.le_floor hlt.le⟩
    -- Pigeonhole over r ∈ Icc 1 R: some r has |{i ∈ I₂ | |Vs i| = r}| ≥ |I₂| / R ≥ n^(1/8) / (2 * (log n)^(1/5))
    have hI₂_card_ge : n ^ (1 / 8 : ℝ) / (2 * (Real.log n) ^ (1 / 10 : ℝ)) ≤ (I₂.card : ℝ) := by
      have h1 : (I₂.biUnion Vs).card ≤ ∑ i ∈ I₂, (Vs i).card := Finset.card_biUnion_le
      have h2 : ((I₂.biUnion Vs).card : ℝ) ≤ ∑ i ∈ I₂, ((Vs i).card : ℝ) := by exact_mod_cast h1
      have h3 : ∑ i ∈ I₂, ((Vs i).card : ℝ) ≤ ∑ _i ∈ I₂, (Real.log n) ^ (1 / 10 : ℝ) :=
        Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.mp hi).2; push Not at this; exact this.le
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hR_pos : 0 < R := by
      have hI₂_ne : I₂.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hpos : 0 < n ^ (1 / 8 : ℝ) / 2 := by positivity
        simp [h] at hcase2; linarith
      obtain ⟨i, hi⟩ := hI₂_ne
      have := Finset.mem_Icc.mp (hcard_in_Icc i hi)
      omega
    -- Existence of r ∈ Icc 1 R maximizing |{i ∈ I₂ | |Vs i| = r}|
    let bucket (r : ℕ) := I₂.filter (fun i => (Vs i).card = r)
    have hIcc_ne : (Finset.Icc 1 R).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hR_pos⟩⟩
    obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image (Finset.Icc 1 R) (fun r => (bucket r).card) hIcc_ne
    let I₃ := bucket r
    have hI₃_I₂ : I₃ ⊆ I₂ := Finset.filter_subset _ _
    have hI₃_I : I₃ ⊆ I := hI₃_I₂.trans hI₂_I
    have hI₃_card : (I₂.card : ℝ) ≤ (R : ℝ) * (I₃.card : ℝ) := by
      have hsum : I₂.card = ∑ q ∈ Finset.Icc 1 R, (bucket q).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [bucket, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hi; exact ⟨(Vs i).card, hcard_in_Icc i hi, hi, rfl⟩
          · rintro ⟨_, _, hi, _⟩; exact hi
        · intro q₁ _ q₂ _ hne
          change Disjoint (bucket q₁) (bucket q₂)
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hle : ∑ q ∈ Finset.Icc 1 R, (bucket q).card ≤ ∑ _q ∈ Finset.Icc 1 R, I₃.card :=
        Finset.sum_le_sum fun q hq => hr_max q hq
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at hle
      have : I₂.card ≤ R * I₃.card := hsum ▸ hle
      exact_mod_cast this
    have hI₃_ge : n ^ (1 / 8 : ℝ) / (2 * (Real.log n) ^ (1 / 5 : ℝ)) ≤ (I₃.card : ℝ) := by
      have h1 : (I₂.card : ℝ) ≤ (Real.log n) ^ (1 / 10 : ℝ) * (I₃.card : ℝ) :=
        hI₃_card.trans (mul_le_mul_of_nonneg_right hR_le (Nat.cast_nonneg _))
      have hI2' : n ^ (1 / 8 : ℝ) ≤ (I₂.card : ℝ) * (2 * (Real.log n) ^ (1 / 10 : ℝ)) :=
        (div_le_iff₀ (by positivity : 0 < 2 * (Real.log n) ^ (1 / 10 : ℝ))).mp hI₂_card_ge
      have hprod : (Real.log n) ^ (1 / 10 : ℝ) * (Real.log n) ^ (1 / 10 : ℝ) = (Real.log n) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hlogn_pos]; norm_num
      have h3 : (I₂.card : ℝ) * (2 * (Real.log n) ^ (1 / 10 : ℝ)) ≤
          ((Real.log n) ^ (1 / 10 : ℝ) * (I₃.card : ℝ)) * (2 * (Real.log n) ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : ((Real.log n) ^ (1 / 10 : ℝ) * (I₃.card : ℝ)) * (2 * (Real.log n) ^ (1 / 10 : ℝ)) =
          (I₃.card : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) := by
        calc ((Real.log n) ^ (1 / 10 : ℝ) * (I₃.card : ℝ)) * (2 * (Real.log n) ^ (1 / 10 : ℝ))
            = (I₃.card : ℝ) * (2 * ((Real.log n) ^ (1 / 10 : ℝ) * (Real.log n) ^ (1 / 10 : ℝ))) := by ring
          _ = (I₃.card : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) := by rw [hprod]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hI2', h3, h4]
    have hI₃_ne : I₃.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (I₃.card : ℝ) := lt_of_lt_of_le (by positivity) hI₃_ge
      exact Nat.cast_pos.mp this
    obtain ⟨i_rep, hi_rep⟩ := hI₃_ne
    have hr_eq_rep : (Vs i_rep).card = r := (Finset.mem_filter.mp hi_rep).2
    have hr_ge_t : t ≤ (r : ℝ) := by
      rw [← hr_eq_rep]; exact (hVs_card i_rep (hI₃_I hi_rep)).1
    have hr_le_log : (r : ℝ) ≤ (Real.log n) ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hr_mem).2).trans hR_le
    -- For each i ∈ I₃, let Z_i := nbrSet G S (Vs i) ∩ U. Then |Z_i| ≤ r * d ≤ r^2 / ε₂ ≤ (log n)^(1/4).
    let Zof (i : ι) : Finset V := nbrSet G S (Vs i) ∩ U
    let s : ℕ := Nat.floor ((Real.log n) ^ (1 / 4 : ℝ))
    have hZof_card : ∀ i ∈ I₃, (Zof i).card ≤ s ∧ ((Zof i).card : ℝ) ≤ (r : ℝ) ^ 2 / ε₂ := by
      intro i hi
      have hVi_card : (Vs i).card = r := (Finset.mem_filter.mp hi).2
      have hsub : Zof i ⊆ (Vs i).biUnion (fun v => nbrIn G U v) := by
        intro u hu
        rw [Finset.mem_inter, mem_nbrSet] at hu
        rcases hu with ⟨⟨_, _, v, hv, hadj⟩, huU⟩
        exact Finset.mem_biUnion.mpr ⟨v, hv, mem_nbrIn.mpr ⟨huU, hadj⟩⟩
      have hcard_le : ((Zof i).card : ℝ) ≤ (r : ℝ) * d := by
        have h1 : (Zof i).card ≤ ∑ v ∈ Vs i, (nbrIn G U v).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h2 : ((Zof i).card : ℝ) ≤ ∑ v ∈ Vs i, ((nbrIn G U v).card : ℝ) := by exact_mod_cast h1
        have h3 : ∑ v ∈ Vs i, ((nbrIn G U v).card : ℝ) ≤ ∑ _v ∈ Vs i, d :=
          Finset.sum_le_sum fun v hv => hVs_U i (hI₃_I hi) v hv
        rw [Finset.sum_const, nsmul_eq_mul, hVi_card] at h3
        linarith
      have hle_r2 : ((Zof i).card : ℝ) ≤ (r : ℝ) ^ 2 / ε₂ := by
        have hd_le_r : d ≤ (r : ℝ) / ε₂ := by
          rw [le_div_iff₀ hε₂]; dsimp [t] at hr_ge_t; linarith
        calc ((Zof i).card : ℝ) ≤ (r : ℝ) * d := hcard_le
          _ ≤ (r : ℝ) * ((r : ℝ) / ε₂) := mul_le_mul_of_nonneg_left hd_le_r (Nat.cast_nonneg r)
          _ = (r : ℝ) ^ 2 / ε₂ := by ring
      refine ⟨Nat.le_floor ?_, hle_r2⟩
      -- r^2 / ε₂ ≤ (log n)^(1/4) because r ≤ (log n)^(1/10) and 1/ε₂ ≤ r / 15? Wait: d ≥ 15/ε₂ so t ≥ 15,
      -- even better: r^2 / ε₂ ≤ (log n)^(1/5) / ε₂ and what if ε₂ is small?
      -- Wait: ε₂ * d ≤ r ≤ (log n)^(1/10), so 1 / ε₂ ≤ d / 15? No, d ≥ 15 / ε₂ doesn't bound 1/ε₂ ≤ (log n)^(1/20)!
      -- WAIT A SECOND! Check d ≥ Real.exp (Real.exp 4) / ε₂:
      -- t = ε₂ * d ≤ r ≤ (log n)^(1/10) AND d ≥ ... wait: ε₂ is FIXED BEFORE d₀!
      -- So for n ≥ d₀(ε₁, ε₂), we just add `1 / ε₂ ≤ (log x)^(1/20)` to `hev`!!
      -- Check: r^2 / ε₂ ≤ (log n)^(1/5) * (log n)^(1/20) = (log n)^(1/4)!!
      have h1 : (r : ℝ) ^ 2 ≤ (Real.log n) ^ (1 / 5 : ℝ) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_log 2
        rw [← Real.rpow_natCast ((Real.log n) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le] at this
        have heq : (1 / 10 : ℝ) * (2 : ℕ) = 1 / 5 := by norm_num
        rwa [heq] at this
      have h2 : 1 / ε₂ ≤ (Real.log n) ^ (1 / 20 : ℝ) := by
        have hlog_ge20 : (1 / ε₂) ^ 20 ≤ Real.log n :=
          (Real.le_log_iff_exp_le hn_pos).mpr (hd_inv20.trans hd_le)
        have hpow := Real.rpow_le_rpow (by positivity) hlog_ge20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rw [← Real.rpow_natCast (1 / ε₂) 20, ← Real.rpow_mul (by positivity)] at hpow
        have heq : ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
        rw [heq, Real.rpow_one] at hpow
        exact hpow
      have h3 : (r : ℝ) ^ 2 / ε₂ = (r : ℝ) ^ 2 * (1 / ε₂) := by ring
      have h4 : (Real.log n) ^ (1 / 5 : ℝ) * (Real.log n) ^ (1 / 20 : ℝ) = (Real.log n) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hlogn_pos]; norm_num
      have h5 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    -- Pigeonhole over Z ∈ U.powerset.filter (fun Z => Z.card ≤ s)
    let Usub := U.powerset.filter (fun Z => Z.card ≤ s)
    have hZof_mem : ∀ i ∈ I₃, Zof i ∈ Usub := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, (hZof_card i hi).1⟩
    let fiber (Z : Finset V) := I₃.filter (fun i => Zof i = Z)
    have hUsub_ne : Usub.Nonempty := ⟨Zof i_rep, hZof_mem i_rep hi_rep⟩
    obtain ⟨Z, hZ_mem, hZ_max⟩ := Finset.exists_max_image Usub (fun Z => (fiber Z).card) hUsub_ne
    let I_Z := fiber Z
    have hI_Z_I₃ : I_Z ⊆ I₃ := Finset.filter_subset _ _
    have hI_Z_I : I_Z ⊆ I := hI_Z_I₃.trans hI₃_I
    have hI_Z_card : (I₃.card : ℝ) ≤ (Usub.card : ℝ) * (I_Z.card : ℝ) := by
      have hsum : I₃.card = ∑ Z' ∈ Usub, (fiber Z').card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [fiber, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hi; exact ⟨Zof i, hZof_mem i hi, hi, rfl⟩
          · rintro ⟨_, _, hi, _⟩; exact hi
        · intro Z₁ _ Z₂ _ hne
          change Disjoint (fiber Z₁) (fiber Z₂)
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hle : ∑ Z' ∈ Usub, (fiber Z').card ≤ ∑ _Z' ∈ Usub, I_Z.card :=
        Finset.sum_le_sum fun Z' hZ' => hZ_max Z' hZ'
      rw [Finset.sum_const, smul_eq_mul] at hle
      exact_mod_cast (hsum ▸ hle)
    -- Bound |Usub| ≤ (|U| + 1)^s ≤ exp((log n)^(1/3))
    have hUsub_le : (Usub.card : ℝ) ≤ Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) := by
      have h1 : (Usub.card : ℝ) ≤ ((U.card : ℝ) + 1) ^ s := by
        exact_mod_cast card_powerset_filter_card_le U s
      have hU1 : (U.card : ℝ) + 1 ≤ Real.exp ((Real.log (Real.log n)) ^ 2 + 1) := by
        have hD1 : D + 1 ≤ 2 * D := by linarith only [hn_D10]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2D : 2 * D ≤ Real.exp ((Real.log (Real.log n)) ^ 2 + 1) := by
          rw [Real.exp_add]; dsimp [D]; nlinarith only [h2e, Real.exp_pos ((Real.log (Real.log n)) ^ 2)]
        linarith only [hU_card, hD1, h2D]
      have h2 : ((U.card : ℝ) + 1) ^ s ≤ Real.exp ((s : ℝ) * ((Real.log (Real.log n)) ^ 2 + 1)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) hU1 s
      have hs_le : (s : ℝ) ≤ (Real.log n) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      have h3 : (s : ℝ) * ((Real.log (Real.log n)) ^ 2 + 1) ≤ (Real.log n) ^ (1 / 3 : ℝ) :=
        (mul_le_mul_of_nonneg_right hs_le (by positivity)).trans hn_exp_s
      exact h1.trans (h2.trans (Real.exp_le_exp.mpr h3))
    -- Therefore |I_Z| ≥ r^2!
    have hr2_le_IZ : r ^ 2 ≤ I_Z.card := by
      have hr2_real : ((r ^ 2 : ℕ) : ℝ) ≤ (I_Z.card : ℝ) := by
        have hr2_log : ((r ^ 2 : ℕ) : ℝ) ≤ (Real.log n) ^ (1 / 5 : ℝ) := by
          push_cast
          have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_log 2
          rw [← Real.rpow_natCast ((Real.log n) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hlogn_pos.le] at this
          have heq : (1 / 10 : ℝ) * (2 : ℕ) = 1 / 5 := by norm_num
          rwa [heq] at this
        have h1 : (Real.log n) ^ (1 / 5 : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) *
            Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) ≤ n ^ (1 / 8 : ℝ) := by
          have hpow : (Real.log n) ^ (1 / 5 : ℝ) * (Real.log n) ^ (1 / 5 : ℝ) ≤ (Real.log n) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hlogn_pos]
            apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogn_ge, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)])
            norm_num
          have hl : (Real.log n) ^ (1 / 5 : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) *
              Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) =
              2 * ((Real.log n) ^ (1 / 5 : ℝ) * (Real.log n) ^ (1 / 5 : ℝ)) *
              Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) := by ring
          rw [hl]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
            (Real.exp_pos ((Real.log n) ^ (1 / 3 : ℝ))).le
          exact this.trans hn_pigeon
        have hpos_2 : 0 < 2 * (Real.log n) ^ (1 / 5 : ℝ) := by positivity
        have hpos_fac : 0 < (2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) := by
          positivity
        have h2 : n ^ (1 / 8 : ℝ) ≤ (I_Z.card : ℝ) *
            ((2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ))) := by
          have hI3' := (div_le_iff₀ hpos_2).mp hI₃_ge
          have hmul := mul_le_mul_of_nonneg_right hUsub_le (Nat.cast_nonneg I_Z.card)
          have h3 : (I₃.card : ℝ) ≤ Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) * (I_Z.card : ℝ) :=
            hI_Z_card.trans hmul
          have h4 := mul_le_mul_of_nonneg_right h3 hpos_2.le
          have h5 : Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) * (I_Z.card : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) =
              (I_Z.card : ℝ) * ((2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ))) := by ring
          linarith only [hI3', h4, h5]
        have hmul_r2 : ((r ^ 2 : ℕ) : ℝ) * ((2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ))) ≤
            (Real.log n) ^ (1 / 5 : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) := by
          have h := mul_le_mul_of_nonneg_right hr2_log hpos_fac.le
          have heq : (Real.log n) ^ (1 / 5 : ℝ) * ((2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ))) =
              (Real.log n) ^ (1 / 5 : ℝ) * (2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ)) := by ring
          linarith only [h, heq]
        have hcmp : ((r ^ 2 : ℕ) : ℝ) * ((2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ))) ≤
            (I_Z.card : ℝ) * ((2 * (Real.log n) ^ (1 / 5 : ℝ)) * Real.exp ((Real.log n) ^ (1 / 3 : ℝ))) := by
          linarith only [hmul_r2, h1, h2]
        exact le_of_mul_le_mul_right hcmp hpos_fac
      exact_mod_cast hr2_real
    obtain ⟨I₄, hI₄_sub, hI₄_card⟩ := Finset.exists_subset_card_eq hr2_le_IZ
    have hI₄_I₃ : I₄ ⊆ I₃ := hI₄_sub.trans hI_Z_I₃
    have hI₄_I : I₄ ⊆ I := hI₄_sub.trans hI_Z_I
    let Y := I₄.biUnion Vs
    have hY_card : Y.card = r ^ 3 := by
      rw [Finset.card_biUnion (fun i hi j hj hij => hVs_disj i (hI₄_I hi) j (hI₄_I hj) hij)]
      have hconst : ∀ i ∈ I₄, (Vs i).card = r := fun i hi => (Finset.mem_filter.mp (hI₄_I₃ hi)).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hI₄_card]
      ring
    have hr_ge1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    have hY_ge_t : t ≤ (Y.card : ℝ) := by
      rw [hY_card, Nat.cast_pow]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      have : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
        calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1 (by omega)
      linarith only [hr_ge_t, this]
    have hY_le_half : (Y.card : ℝ) ≤ n / 2 := by
      rw [hY_card, Nat.cast_pow]
      have h1 : (r : ℝ) ^ 3 ≤ (Real.log n) ^ (3 / 10 : ℝ) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_log 3
        rw [← Real.rpow_natCast ((Real.log n) ^ (1 / 10 : ℝ)) 3, ← Real.rpow_mul hlogn_pos.le] at this
        have heq : (1 / 10 : ℝ) * (3 : ℕ) = 3 / 10 := by norm_num
        rwa [heq] at this
      have hnn : 0 ≤ (Real.log n) ^ (3 / 10 : ℝ) := Real.rpow_nonneg hlogn_pos.le _
      linarith only [h1, hnn, hn_r3_half]
    have hY_sub_S : Y ⊆ S := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
      exact (Finset.mem_sdiff.mp (hVs_sub i (hI₄_I hi) hvi)).1
    have hexp_Y := hexp_log Y hY_sub_S hY_ge_t hY_le_half
    -- Upper bound |N_S(Y)| ≤ |Z| + ∑_{i ∈ I₄} |N_{S \ U}(V_i)| ≤ r^2 / ε₂ + 5 * r^3 / (log r)^10
    have hZ_card_le : (Z.card : ℝ) ≤ (r : ℝ) ^ 2 / ε₂ := by
      have hr2_pos : 0 < r ^ 2 := pow_pos (by omega) 2
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (hI₄_card.symm ▸ hr2_pos)
      have hZeq : Zof i₀ = Z := (Finset.mem_filter.mp (hI₄_sub hi₀)).2
      rw [← hZeq]
      exact (hZof_card i₀ (hI₄_I₃ hi₀)).2
    have hnbr_Y : ((nbrSet G S Y).card : ℝ) ≤
        (r : ℝ) ^ 2 / ε₂ + 5 * (r : ℝ) ^ 3 / (Real.log (r : ℝ)) ^ 10 := by
      have hsub_Z : nbrSet G S Y ∩ U ⊆ Z := by
        intro u hu
        rw [Finset.mem_inter, mem_nbrSet] at hu
        rcases hu with ⟨⟨huS, huY, v, hvY, hadj⟩, huU⟩
        rcases Finset.mem_biUnion.mp hvY with ⟨i, hi, hvi⟩
        have hZeq : Zof i = Z := (Finset.mem_filter.mp (hI₄_sub hi)).2
        rw [← hZeq]
        refine Finset.mem_inter.mpr ⟨mem_nbrSet.mpr ⟨huS, ?_, v, hvi, hadj⟩, huU⟩
        intro huVi
        exact (Finset.mem_sdiff.mp (hVs_sub i (hI₄_I hi) huVi)).2 huU
      have h1 : (nbrSet G S Y).card ≤ Z.card + (nbrSet G (S \ U) Y).card := by
        have := card_nbrSet_sdiff_ge G S U Y
        have := Finset.card_le_card hsub_Z
        omega
      have h2 : (nbrSet G (S \ U) Y).card ≤ ∑ i ∈ I₄, (nbrSet G (S \ U) (Vs i)).card :=
        (Finset.card_le_card (nbrSet_biUnion_subset I₄ Vs)).trans Finset.card_biUnion_le
      have h1r : ((nbrSet G S Y).card : ℝ) ≤ (Z.card : ℝ) + ∑ i ∈ I₄, ((nbrSet G (S \ U) (Vs i)).card : ℝ) := by
        have : (nbrSet G S Y).card ≤ Z.card + ∑ i ∈ I₄, (nbrSet G (S \ U) (Vs i)).card := by omega
        exact_mod_cast this
      have hsum_nbr : ∑ i ∈ I₄, ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
          5 * (r : ℝ) ^ 3 / (Real.log (r : ℝ)) ^ 10 := by
        have hterm : ∀ i ∈ I₄, ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
            5 * (r : ℝ) / (Real.log (r : ℝ)) ^ 10 := by
          intro i hi
          have hcard_i : (Vs i).card = r := (Finset.mem_filter.mp (hI₄_I₃ hi)).2
          simpa [hcard_i] using hVs_nbr i (hI₄_I hi)
        calc ∑ i ∈ I₄, ((nbrSet G (S \ U) (Vs i)).card : ℝ)
            ≤ ∑ _i ∈ I₄, (5 * (r : ℝ) / (Real.log (r : ℝ)) ^ 10) := Finset.sum_le_sum hterm
          _ = (I₄.card : ℝ) * (5 * (r : ℝ) / (Real.log (r : ℝ)) ^ 10) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 5 * (r : ℝ) ^ 3 / (Real.log (r : ℝ)) ^ 10 := by
              rw [hI₄_card, Nat.cast_pow]; ring
      linarith only [h1r, hZ_card_le, hsum_nbr]
    -- Contradict hexp_Y! Note |Y| = r^3, log |Y| = 3 * log r, so (log |Y|)^2 = 9 * (log r)^2.
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr_ge1
    have hlogr_pos : 0 < Real.log (r : ℝ) :=
      lt_of_lt_of_le hlogt_pos (Real.log_le_log ht_pos hr_ge_t)
    have hlogY : Real.log (Y.card : ℝ) = 3 * Real.log (r : ℝ) := by
      rw [hY_card, Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlogY, hY_card, Nat.cast_pow] at hexp_Y
    have hterm1_lt : (r : ℝ) ^ 2 / ε₂ < ε₁ * (r : ℝ) ^ 3 / (2 * (3 * Real.log (r : ℝ)) ^ 2) := by
      have hdec : (Real.log (r : ℝ)) ^ 2 / (r : ℝ) ≤ (Real.log t) ^ 2 / t := by
        have hlt2 : 2 < Real.log t := by linarith only [hlogt_ge, Real.add_one_le_exp (4 : ℝ)]
        have hs_nn : 0 ≤ Real.log ((r : ℝ) / t) := Real.log_nonneg ((one_le_div ht_pos).mpr hr_ge_t)
        set s' : ℝ := Real.log ((r : ℝ) / t)
        have hlogr_eq : Real.log (r : ℝ) = Real.log t + s' := by
          dsimp [s']; rw [Real.log_div hr_pos.ne' ht_pos.ne']; ring
        have hexp_s : 1 + s' + s' ^ 2 / 2 ≤ (r : ℝ) / t := by
          have hsum := Real.sum_le_exp_of_nonneg hs_nn 3
          rw [Real.exp_log (div_pos hr_pos ht_pos)] at hsum
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
            Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
          linarith only [hsum]
        have hratio : Real.log (r : ℝ) / Real.log t ≤ 1 + s' / 2 := by
          rw [hlogr_eq, add_div, div_self hlogt_pos.ne']
          have : s' / Real.log t ≤ s' / 2 := div_le_div_of_nonneg_left hs_nn (by norm_num) hlt2.le
          linarith only [this]
        have hsq : (Real.log (r : ℝ) / Real.log t) ^ 2 ≤ (r : ℝ) / t := by
          have h1 := pow_le_pow_left₀ (div_nonneg hlogr_pos.le hlogt_pos.le) hratio 2
          have h2 : (1 + s' / 2) ^ 2 ≤ 1 + s' + s' ^ 2 / 2 := by
            have : 0 ≤ s' ^ 2 := sq_nonneg s'
            nlinarith only [this]
          linarith only [h1, h2, hexp_s]
        rw [div_pow, div_le_div_iff₀ (pow_pos hlogt_pos 2) ht_pos] at hsq
        rw [div_le_div_iff₀ hr_pos ht_pos]
        linarith only [hsq]
      have h1 : 27 * (Real.log (r : ℝ)) ^ 2 ≤ ε₁ * ε₂ * (r : ℝ) / 2 := by
        have h2 : (Real.log (r : ℝ)) ^ 2 ≤ (Real.log t) ^ 2 / t * (r : ℝ) :=
          (div_le_iff₀ hr_pos).mp hdec
        have h3 : 27 * ((Real.log t) ^ 2 / t) ≤ ε₁ * ε₂ / 2 := by
          rw [mul_div_assoc', div_le_iff₀ ht_pos]; linarith only [hd_r2]
        have h4 : 27 * (Real.log (r : ℝ)) ^ 2 ≤ (27 * ((Real.log t) ^ 2 / t)) * (r : ℝ) := by
          have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 27)
          linarith only [this]
        have h5 := mul_le_mul_of_nonneg_right h3 hr_pos.le
        have h6 : ε₁ * ε₂ / 2 * (r : ℝ) = ε₁ * ε₂ * (r : ℝ) / 2 := by ring
        linarith only [h4, h5, h6]
      rw [div_lt_div_iff₀ hε₂ (by positivity)]
      have h2 : (r : ℝ) ^ 2 * (2 * (3 * Real.log (r : ℝ)) ^ 2) = 18 * (Real.log (r : ℝ)) ^ 2 * (r : ℝ) ^ 2 := by ring
      have h3 : ε₁ * (r : ℝ) ^ 3 * ε₂ = (ε₁ * ε₂ * (r : ℝ)) * (r : ℝ) ^ 2 := by ring
      rw [h2, h3]
      have hlt18 : 18 * (Real.log (r : ℝ)) ^ 2 < ε₁ * ε₂ * (r : ℝ) := by
        have := pow_pos hlogr_pos 2
        linarith only [h1, this]
      exact mul_lt_mul_of_pos_right hlt18 (pow_pos hr_pos 2)
    have hterm2_le : 5 * (r : ℝ) ^ 3 / (Real.log (r : ℝ)) ^ 10 ≤
        ε₁ * (r : ℝ) ^ 3 / (2 * (3 * Real.log (r : ℝ)) ^ 2) := by
      have hlog_ge : Real.log t ≤ Real.log (r : ℝ) := Real.log_le_log ht_pos hr_ge_t
      have h1 : (5 * 9 : ℝ) * (Real.log (r : ℝ)) ^ 2 ≤ ε₁ * (Real.log (r : ℝ)) ^ 10 / 2 := by
        have hpow8 : (Real.log t) ^ 8 ≤ (Real.log (r : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hlogt_pos.le hlog_ge 8
        have hfrom : (5 * 9 : ℝ) ≤ ε₁ * (Real.log t) ^ 8 / 2 := by
          have h10 : (Real.log t) ^ 10 = (Real.log t) ^ 8 * (Real.log t) ^ 2 := by ring
          have hd' : (5 * 9 : ℝ) * (Real.log t) ^ 2 ≤ (ε₁ * (Real.log t) ^ 8 / 2) * (Real.log t) ^ 2 := by
            have heq : (ε₁ * (Real.log t) ^ 8 / 2) * (Real.log t) ^ 2 = ε₁ * (Real.log t) ^ 10 / 2 := by
              rw [h10]; ring
            linarith only [hd_r10, heq]
          exact le_of_mul_le_mul_right hd' (pow_pos hlogt_pos 2)
        have hfromr : (5 * 9 : ℝ) ≤ ε₁ * (Real.log (r : ℝ)) ^ 8 / 2 := by
          have := mul_le_mul_of_nonneg_left hpow8 hε₁.le
          linarith only [hfrom, this]
        have h10r : (Real.log (r : ℝ)) ^ 10 = (Real.log (r : ℝ)) ^ 8 * (Real.log (r : ℝ)) ^ 2 := by ring
        have hmul := mul_le_mul_of_nonneg_right hfromr (pow_pos hlogr_pos 2).le
        have heq : ε₁ * (Real.log (r : ℝ)) ^ 8 / 2 * (Real.log (r : ℝ)) ^ 2 = ε₁ * (Real.log (r : ℝ)) ^ 10 / 2 := by
          rw [h10r]; ring
        linarith only [hmul, heq]
      rw [div_le_div_iff₀ (pow_pos hlogr_pos 10) (by positivity)]
      have hl : 5 * (r : ℝ) ^ 3 * (2 * (3 * Real.log (r : ℝ)) ^ 2) =
          (r : ℝ) ^ 3 * (2 * ((5 * 9 : ℝ) * (Real.log (r : ℝ)) ^ 2)) := by ring
      have hr' : ε₁ * (r : ℝ) ^ 3 * (Real.log (r : ℝ)) ^ 10 =
          (r : ℝ) ^ 3 * (ε₁ * (Real.log (r : ℝ)) ^ 10) := by ring
      rw [hl, hr']
      exact mul_le_mul_of_nonneg_left (by linarith only [h1]) (pow_pos hr_pos 3).le
    have hsum_half : ε₁ * (r : ℝ) ^ 3 / (2 * (3 * Real.log (r : ℝ)) ^ 2) +
        ε₁ * (r : ℝ) ^ 3 / (2 * (3 * Real.log (r : ℝ)) ^ 2) =
        ε₁ * (r : ℝ) ^ 3 / (3 * Real.log (r : ℝ)) ^ 2 := by ring
    linarith only [hexp_Y, hnbr_Y, hterm1_lt, hterm2_le, hsum_half]

end LemNewbit

section LemNewbitOtherAndTrimming

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 2000000 in
/-- Lemma 3.7 of Liu–Montgomery (2023) / Lemma A.5 of MMPS26 (`lem-newbit-other-new`):
Given `r = ⌈n^(1/8)⌉` triples `(A_i, B_i, C_i)` in `S \ U` with disjoint `ℓ₀`-balls,
`|A_i| ≥ d₀`, `|B_i| ≤ |A_i| / (log |A_i|)^10`, 4-limited contact with `C_i`, and degree into `U`
at most `(1 - 2 * ε₂) * d`, some `A_i` expands to at least `(log n)^k` in `ℓ₀ = ⌊(log log n)^20⌋` steps. -/
theorem lem_newbit_other (ε₁ ε₂ : ℝ) (k : ℕ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 5) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ {ι : Type*} [DecidableEq ι]
      (G : SimpleGraph V) (S U : Finset V) (I : Finset ι)
      (As Bs Cs : ι → Finset V) (d : ℝ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d ≤ (degIn G S v : ℝ)) →
      U ⊆ S →
      (U.card : ℝ) ≤ Real.exp ((Real.log (Real.log (S.card : ℝ))) ^ 2) →
      (S.card : ℝ) ^ (1 / 8 : ℝ) ≤ (I.card : ℝ) →
      let ℓ₀ : ℕ := Nat.floor ((Real.log (Real.log (S.card : ℝ))) ^ 20)
      (∀ i ∈ I, As i ⊆ S \ U ∧ Bs i ⊆ S \ U ∧ Cs i ⊆ S \ U) →
      (∀ i ∈ I, Disjoint (Bs i ∪ Cs i) (As i)) →
      (∀ i ∈ I, d₀ ≤ ((As i).card : ℝ)) →
      (∀ i ∈ I, ((Bs i).card : ℝ) ≤ ((As i).card : ℝ) / (Real.log ((As i).card : ℝ)) ^ 10) →
      (∀ i ∈ I, HasLimitedContact G (S \ (U ∪ Bs i)) (As i) (Cs i) 4) →
      (∀ i ∈ I, ∀ v ∈ ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀,
        ((nbrIn G U v).card : ℝ) ≤ (1 - 2 * ε₂) * d) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀)
                 (ball G (S \ (U ∪ Bs j ∪ Cs j)) (As j) ℓ₀)) →
      ∃ i ∈ I, (Real.log (S.card : ℝ)) ^ k ≤
        ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀).card : ℝ) := by
  obtain ⟨d₁, hd₁_100, hnewbit⟩ := lem_newbit (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ (by linarith)
  -- Asymptotic thresholds for Lemma 3.7 / Lemma A.5:
  have hev : ∀ᶠ x : ℝ in atTop,
      d₁ ≤ x ∧
      (Real.log x) ^ k ≤ Real.exp ((Real.log (Real.log x)) ^ 2) ∧
      (Real.log x) ^ k < Real.exp ((Nat.floor ((Real.log (Real.log x)) ^ 20) : ℝ) ^ ((1 : ℝ) / 16)) ∧
      4 * ((Real.log x) ^ 16 + 1) ≤ x / (Real.log x) ^ 10 ∧
      100 ≤ (Real.log x) ^ 10 ∧
      x / (Real.log x) ^ 10 + 4 ≤ ε₂ * x ∧
      2 ≤ (Real.log x) ^ (1 / 16 : ℝ) ∧
      (Real.log (Real.log x)) ^ 20 ≥ 100 := by
    have h1 : ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ k < Real.exp ((Nat.floor ((Real.log (Real.log x)) ^ 20) : ℝ) ^ ((1 : ℝ) / 16)) := by
      let M : ℝ := max ((2 * (k : ℝ) + 4) ^ 4) 10
      filter_upwards [eventually_ge_atTop (Real.exp (Real.exp M))] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
      have hlogx_ge : Real.exp M ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
      have hll : M ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hlogx_pos).mpr hlogx_ge
      have hll_ge10 : 10 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hll
      have hll_big : (2 * (k : ℝ) + 4) ^ 4 ≤ Real.log (Real.log x) := (le_max_left _ _).trans hll
      rw [← Real.log_lt_iff_lt_exp (pow_pos hlogx_pos k), Real.log_pow]
      set L := Real.log (Real.log x)
      have hfl : L ^ 20 / 2 ≤ (Nat.floor (L ^ 20) : ℝ) := by
        have hlt := Nat.sub_one_lt_floor (L ^ 20)
        have h2 : (2 : ℝ) ≤ L ^ 20 := by
          calc (2 : ℝ) ≤ L := by linarith
            _ = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 20 := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      have hL_pos : 0 < L := by linarith
      have hrpow_le : (L ^ 20 / 2) ^ ((1 : ℝ) / 16) ≤ (Nat.floor (L ^ 20) : ℝ) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) hfl (by norm_num)
      -- (L^20 / 2)^(1/16) ≥ L^(5/4) / 2 since 2^(1/16) ≤ 2!
      have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hL54 : L ^ ((5 : ℝ) / 4) / 2 ≤ (L ^ 20 / 2) ^ ((1 : ℝ) / 16) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        have hpow20 : (L ^ 20) ^ ((1 : ℝ) / 16) = L ^ ((5 : ℝ) / 4) := by
          rw [← Real.rpow_natCast L 20, ← Real.rpow_mul hL_pos.le]; norm_num
        rw [hpow20]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2pow
      -- Since L ≥ (2k + 4)^4, L^(1/4) ≥ 2k + 4 > 2k, so L^(5/4) / 2 = L * L^(1/4) / 2 > k * L!
      have hL14 : 2 * (k : ℝ) + 4 ≤ L ^ ((1 : ℝ) / 4) := by
        have h := Real.rpow_le_rpow (by positivity) hll_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (2 * (k : ℝ) + 4) 4, ← Real.rpow_mul (by positivity)] at h
        have heq : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
        rwa [heq, Real.rpow_one] at h
      have h54_eq : L ^ ((5 : ℝ) / 4) = L * L ^ ((1 : ℝ) / 4) := by
        conv_lhs => rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num]
        rw [Real.rpow_add hL_pos, Real.rpow_one]
      rw [h54_eq] at hL54
      nlinarith
    have h2 : ∀ᶠ x : ℝ in atTop, 4 * ((Real.log x) ^ 16 + 1) ≤ x / (Real.log x) ^ 10 := by
      filter_upwards [eventually_mul_log_pow_le_rpow 26 (a := 1) zero_lt_one 8,
                      eventually_log_ge 2] with x hx hl
      rw [Real.rpow_one] at hx
      have h16 : (Real.log x) ^ 16 + 1 ≤ 2 * (Real.log x) ^ 16 := by
        have : 1 ≤ (Real.log x) ^ 16 := one_le_pow₀ (by linarith)
        linarith
      rw [le_div_iff₀ (by positivity)]
      have h26 : (Real.log x) ^ 16 * (Real.log x) ^ 10 = (Real.log x) ^ 26 := by ring
      nlinarith [pow_pos (by linarith : 0 < Real.log x) 10]
    have h3 : ∀ᶠ x : ℝ in atTop, x / (Real.log x) ^ 10 + 4 ≤ ε₂ * x := by
      filter_upwards [eventually_log_ge (max (2 / ε₂ + 1) 2), eventually_ge_atTop (8 / ε₂ + 1)] with x hl hx
      have hge2 : 2 ≤ Real.log x := (le_max_right _ _).trans hl
      have hbig : 2 / ε₂ ≤ Real.log x := by linarith [(le_max_left _ _).trans hl]
      have hpow : Real.log x ≤ (Real.log x) ^ 10 := by
        calc Real.log x = (Real.log x) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log x) ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have h1 : x / (Real.log x) ^ 10 ≤ ε₂ * x / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hx_pos : 0 < x := by linarith [show 0 < 8 / ε₂ by positivity]
        have hmul : 2 ≤ ε₂ * (Real.log x) ^ 10 := by
          have := (div_le_iff₀ hε₂).mp hbig
          nlinarith
        nlinarith
      have h2 : 4 ≤ ε₂ * x / 2 := by
        have := (div_le_iff₀ hε₂).mp (by linarith : 8 / ε₂ ≤ x)
        linarith
      linarith
    filter_upwards [eventually_ge_atTop d₁, eventually_log_pow_le_exp_log_log_sq k 1,
      h1, h2, h3, eventually_log_ge (2 ^ 16 : ℝ), eventually_log_log_ge 10] with
      x ha hb hc hd he hf hg
    refine ⟨ha, by simpa using hb, hc, hd, ?_, he, ?_, ?_⟩
    · have : (2 : ℝ) ≤ Real.log x := by linarith
      calc (100 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.log x) ^ 10 := pow_le_pow_left₀ (by norm_num) this 10
    · have hpow := Real.rpow_le_rpow (by norm_num) hf (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast (2 : ℝ) 16, ← Real.rpow_mul (by norm_num)] at hpow
      have heq : ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 := by norm_num
      rwa [heq, Real.rpow_one] at hpow
    · calc (100 : ℝ) ≤ (10 : ℝ) ^ 20 := by norm_num
        _ ≤ (Real.log (Real.log x)) ^ 20 := pow_le_pow_left₀ (by norm_num) hg 20
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ (max 100 (Real.exp 20)), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro ι _ G S U I As Bs Cs d hd_ge hd_le hexp hmindeg hUS hU_card hI_card ℓ₀
    hsub hdisj hA_big hB_le hC_lim hdegU hballs_disj
  have hd_d₀ : d₀ ≤ d := (le_max_left _ _).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  have hd_e20 : Real.exp 20 ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd_ge)
  obtain ⟨hd_d1, _, _, _, _, _, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨hn_d1, hn_logk_D, hn_logk_exp, _, _, _, _, hn_l0_100⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_pos : 0 < d := by linarith [Real.exp_pos 20]
  have hn_pos : 0 < n := by linarith
  have hℓ₀_ge1 : 1 ≤ ℓ₀ := by
    have : (1 : ℝ) ≤ (ℓ₀ : ℝ) := by
      have hfl : (Real.log (Real.log n)) ^ 20 - 1 < (ℓ₀ : ℝ) := Nat.sub_one_lt_floor _
      linarith
    exact_mod_cast this
  -- Suppose for contradiction that ∀ i ∈ I, |B^{ℓ₀}_i(A_i)| < (log n)^k.
  by_contra hcontra
  push Not at hcontra
  set α : ℝ := (1 : ℝ) / 16
  have hα_eq : α = (2 : ℝ) ^ (-(4 : ℤ)) := by norm_num [α]
  -- For each i ∈ I, there exists 1 ≤ ℓ ≤ ℓ₀ with |B^ℓ_i(A_i)| ≤ exp(ℓ^α) (namely ℓ = ℓ₀!).
  have hex_ell : ∀ i ∈ I, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ ℓ₀ ∧
      ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) ≤ Real.exp ((ℓ : ℝ) ^ α) := by
    intro i hi
    exact ⟨ℓ₀, hℓ₀_ge1, le_rfl, (hcontra i hi).le.trans hn_logk_exp.le⟩
  let ℓ_of (i : ι) : ℕ := if hi : i ∈ I then Nat.find (hex_ell i hi) else 1
  let Vs (i : ι) : Finset V := ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) (ℓ_of i - 1)
  have hℓ_spec : ∀ i ∈ I, 1 ≤ ℓ_of i ∧ ℓ_of i ≤ ℓ₀ ∧
      ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) (ℓ_of i)).card : ℝ) ≤ Real.exp ((ℓ_of i : ℝ) ^ α) := by
    intro i hi
    dsimp [ℓ_of]; rw [dif_pos hi]
    exact Nat.find_spec (hex_ell i hi)
  have hℓ_min : ∀ i ∈ I, ∀ ℓ', 1 ≤ ℓ' → ℓ' < ℓ_of i →
      Real.exp ((ℓ' : ℝ) ^ α) < ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ').card : ℝ) := by
    intro i hi ℓ' h1 hlt
    have hnot : ¬ (1 ≤ ℓ' ∧ ℓ' ≤ ℓ₀ ∧
        ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ').card : ℝ) ≤ Real.exp ((ℓ' : ℝ) ^ α)) := by
      have hlt' : ℓ' < Nat.find (hex_ell i hi) := by simpa [ℓ_of, hi] using hlt
      exact Nat.find_min (hex_ell i hi) hlt'
    have hle : ℓ' ≤ ℓ₀ := le_trans hlt.le (hℓ_spec i hi).2.1
    push Not at hnot
    exact hnot h1 hle
  -- Notice ℓ_of i ≥ 2 for every i ∈ I (because |B^1| ≥ |A_i| ≥ d₀ ≥ exp 20 > exp(1^α) = e!)
  have hℓ_ge2 : ∀ i ∈ I, 2 ≤ ℓ_of i := by
    intro i hi
    have h1 := (hℓ_spec i hi).1
    have hA_in : As i ⊆ S \ (U ∪ Bs i ∪ Cs i) := by
      intro v hv
      have hvSU := (hsub i hi).1 hv
      rw [Finset.mem_sdiff] at hvSU ⊢
      refine ⟨hvSU.1, ?_⟩
      simp only [Finset.mem_union]
      rintro ((hvU | hvB) | hvC)
      · exact hvSU.2 hvU
      · exact Finset.disjoint_left.mp (hdisj i hi) (Finset.mem_union_left _ hvB) hv
      · exact Finset.disjoint_left.mp (hdisj i hi) (Finset.mem_union_right _ hvC) hv
    have hcard_ge : ((As i).card : ℝ) ≤ ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) (ℓ_of i)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        ((subset_ball_zero hA_in).trans (ball_mono_radius G _ _ (Nat.zero_le _)))
    have hAi_e20 : Real.exp 20 ≤ ((As i).card : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hA_big i hi))
    have hbound := (hℓ_spec i hi).2.2
    have h20_le : (20 : ℝ) ≤ (ℓ_of i : ℝ) ^ α := by
      have h := Real.log_le_log (Real.exp_pos 20) (hAi_e20.trans (hcard_ge.trans hbound))
      rwa [Real.log_exp, Real.log_exp] at h
    by_contra hlt2
    have heq1 : ℓ_of i = 1 := by omega
    rw [heq1, Nat.cast_one, Real.one_rpow] at h20_le
    linarith
  -- Key properties of Vs i = B^{ℓ_i - 1}(A_i):
  have hVi_ge : ∀ i ∈ I, Real.exp (((ℓ_of i - 1 : ℕ) : ℝ) ^ α) ≤ ((Vs i).card : ℝ) := by
    intro i hi
    have h2 := hℓ_ge2 i hi
    exact (hℓ_min i hi (ℓ_of i - 1) (by omega) (by omega)).le
  have hVi_ge_Ai : ∀ i ∈ I, ((As i).card : ℝ) ≤ ((Vs i).card : ℝ) := by
    intro i hi
    have hA_in : As i ⊆ S \ (U ∪ Bs i ∪ Cs i) := by
      intro v hv
      have hvSU := (hsub i hi).1 hv
      rw [Finset.mem_sdiff] at hvSU ⊢
      refine ⟨hvSU.1, ?_⟩
      simp only [Finset.mem_union]
      rintro ((hvU | hvB) | hvC)
      · exact hvSU.2 hvU
      · exact Finset.disjoint_left.mp (hdisj i hi) (Finset.mem_union_left _ hvB) hv
      · exact Finset.disjoint_left.mp (hdisj i hi) (Finset.mem_union_right _ hvC) hv
    exact_mod_cast Finset.card_le_card
      ((subset_ball_zero hA_in).trans (ball_mono_radius G _ _ (Nat.zero_le _)))
  -- Claim 3.7.1 (cl-crackletot): |N_{S \ U}(V_i)| ≤ 5 * |V_i| / (log |V_i|)^10
  have hclaim : ∀ i ∈ I, ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
      5 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 := by
    intro i hi
    set ℓ : ℕ := ℓ_of i
    have hℓ2 : 2 ≤ ℓ := hℓ_ge2 i hi
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hℓ1_ge : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have hAi_d₀ : d₀ ≤ ((As i).card : ℝ) := (le_max_left _ _).trans (hA_big i hi)
    have hVi_d₀ : d₀ ≤ ((Vs i).card : ℝ) := hAi_d₀.trans (hVi_ge_Ai i hi)
    have hAi_e20 : Real.exp 20 ≤ ((As i).card : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (hA_big i hi))
    have hVi_e20 : Real.exp 20 ≤ ((Vs i).card : ℝ) := hAi_e20.trans (hVi_ge_Ai i hi)
    have hVi_pos : (0 : ℝ) < ((Vs i).card : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hVi_e20
    have hlogVi_ge20 : (20 : ℝ) ≤ Real.log ((Vs i).card : ℝ) :=
      (Real.le_log_iff_exp_le hVi_pos).mpr hVi_e20
    have hlogVi_pos : 0 < Real.log ((Vs i).card : ℝ) := by linarith
    -- 1. Bound |N_{S \ (U ∪ B_i ∪ C_i)}(V_i)| ≤ 2 * |V_i| / (log |V_i|)^10
    have hpart1 : ((nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card : ℝ) ≤
        2 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 := by
      have hsucc : (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card =
          (Vs i).card + (nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card := by
        have heq : ℓ = (ℓ - 1) + 1 := by omega
        conv_lhs => rw [heq]
        exact card_ball_succ G _ _ (ℓ - 1)
      have hsucc_r : ((nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card : ℝ) =
          ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) - ((Vs i).card : ℝ) := by
        have : ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) =
            ((Vs i).card : ℝ) + ((nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card : ℝ) := by
          exact_mod_cast hsucc
        linarith
      have hstep_le : ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) ≤ Real.exp ((ℓ : ℝ) ^ α) :=
        (hℓ_spec i hi).2.2
      have hVi_lo : Real.exp (((ℓ : ℝ) - 1) ^ α) ≤ ((Vs i).card : ℝ) := by
        have h := hVi_ge i hi
        rwa [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h
      have hratio : ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) / ((Vs i).card : ℝ) ≤
          Real.exp ((ℓ : ℝ) ^ α - ((ℓ : ℝ) - 1) ^ α) := by
        rw [Real.exp_sub]
        exact div_le_div₀ (Real.exp_pos _).le hstep_le (Real.exp_pos _) hVi_lo
      -- By prop_easy 4: ℓ^α - (ℓ - 1)^α ≤ ℓ^(-1 + α) = ℓ^(-15/16) ≤ (ℓ^α)^(-10) = ℓ^(-10/16)!
      have hdiff_le : (ℓ : ℝ) ^ α - ((ℓ : ℝ) - 1) ^ α ≤ 1 / ((ℓ : ℝ) ^ α) ^ 10 := by
        have hpe : (ℓ : ℝ) ^ α - ((ℓ : ℝ) - 1) ^ α ≤ (ℓ : ℝ) ^ (-1 + α) := by
          have h := prop_easy 4 hℓ1_ge
          have h24 : (2 : ℝ) ^ (-(4 : ℕ) : ℤ) = α := by dsimp [α]; norm_num
          simpa only [h24] using h
        have hpow10 : 1 / ((ℓ : ℝ) ^ α) ^ 10 = (ℓ : ℝ) ^ (-(10 / 16 : ℝ)) := by
          rw [← Real.rpow_natCast ((ℓ : ℝ) ^ α) 10, ← Real.rpow_mul hℓ_pos.le, one_div, ← Real.rpow_neg hℓ_pos.le]
          congr 1; dsimp [α]; norm_num
        rw [hpow10]
        exact hpe.trans (Real.rpow_le_rpow_of_exponent_le hℓ1_ge (by dsimp [α]; norm_num))
      -- Note log |V_i| ≤ ℓ^α (since |V_i| ≤ |B^ℓ| ≤ exp(ℓ^α)), and ℓ^α ≥ 20!
      have hlogVi_le : Real.log ((Vs i).card : ℝ) ≤ (ℓ : ℝ) ^ α := by
        have hle_b : ((Vs i).card : ℝ) ≤ ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (ball_mono_radius G _ _ (by omega : ℓ - 1 ≤ ℓ))
        have := Real.log_le_log hVi_pos (hle_b.trans hstep_le)
        rwa [Real.log_exp] at this
      have hℓα_ge20 : (20 : ℝ) ≤ (ℓ : ℝ) ^ α := hlogVi_ge20.trans hlogVi_le
      have hu_le : (ℓ : ℝ) ^ α - ((ℓ : ℝ) - 1) ^ α ≤ 1 / 2 := by
        have h1 : 1 / ((ℓ : ℝ) ^ α) ^ 10 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ≤ ((ℓ : ℝ) ^ α) ^ 10 := by
            calc (2 : ℝ) ≤ (ℓ : ℝ) ^ α := by linarith only [hℓα_ge20]
              _ = ((ℓ : ℝ) ^ α) ^ 1 := (pow_one _).symm
              _ ≤ ((ℓ : ℝ) ^ α) ^ 10 := pow_le_pow_right₀ (by linarith only [hℓα_ge20]) (by omega)
          linarith only [this]
        exact hdiff_le.trans h1
      have hu_nn : 0 ≤ (ℓ : ℝ) ^ α - ((ℓ : ℝ) - 1) ^ α := by
        have := Real.rpow_le_rpow (by linarith only [hℓ1_ge]) (by linarith : (ℓ : ℝ) - 1 ≤ (ℓ : ℝ))
          (by dsimp [α]; norm_num : 0 ≤ α)
        linarith only [this]
      have hexp_bound : Real.exp ((ℓ : ℝ) ^ α - ((ℓ : ℝ) - 1) ^ α) - 1 ≤ 2 / (Real.log ((Vs i).card : ℝ)) ^ 10 := by
        have h1 := exp_le_one_add_two_mul hu_nn hu_le
        have h2 : 2 / ((ℓ : ℝ) ^ α) ^ 10 ≤ 2 / (Real.log ((Vs i).card : ℝ)) ^ 10 :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogVi_pos 10)
            (pow_le_pow_left₀ hlogVi_pos.le hlogVi_le 10)
        have h3 : 2 * (1 / ((ℓ : ℝ) ^ α) ^ 10) = 2 / ((ℓ : ℝ) ^ α) ^ 10 := by ring
        linarith only [h1, h2, hdiff_le, h3]
      have hmul : ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) - ((Vs i).card : ℝ) ≤
          (2 / (Real.log ((Vs i).card : ℝ)) ^ 10) * ((Vs i).card : ℝ) := by
        have h1 : (((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) / ((Vs i).card : ℝ) - 1) * ((Vs i).card : ℝ) =
            ((ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ).card : ℝ) - ((Vs i).card : ℝ) := by
          rw [sub_mul, div_mul_cancel₀ _ hVi_pos.ne', one_mul]
        rw [← h1]
        exact mul_le_mul_of_nonneg_right (by linarith only [hratio, hexp_bound]) hVi_pos.le
      rw [hsucc_r]
      have heq : 2 / (Real.log ((Vs i).card : ℝ)) ^ 10 * ((Vs i).card : ℝ) =
          2 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 := by ring
      linarith only [hmul, heq]
    -- 2. Bound |N_{S \ (U ∪ B_i)}(V_i) ∩ C_i| ≤ 4 * ℓ ≤ |V_i| / (log |V_i|)^10
    have hpart2 : ((nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i).card : ℝ) ≤
        ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 := by
      have hlim := hC_lim i hi ℓ (by omega)
      have hsub_eq : (S \ (U ∪ Bs i)) \ Cs i = S \ (U ∪ Bs i ∪ Cs i) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [hsub_eq] at hlim
      have h4ℓ : ((nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i).card : ℝ) ≤ 4 * (ℓ : ℝ) := by
        exact_mod_cast hlim
      -- Since |V_i| ≥ exp((ℓ - 1)^(1/16)), log |V_i| ≥ (ℓ - 1)^(1/16), so ℓ ≤ (log |V_i|)^16 + 1!
      have hℓ_le_log : (ℓ : ℝ) ≤ (Real.log ((Vs i).card : ℝ)) ^ 16 + 1 := by
        have hVi_lo : Real.exp (((ℓ : ℝ) - 1) ^ α) ≤ ((Vs i).card : ℝ) := by
          have h := hVi_ge i hi
          rwa [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h
        have h1 := Real.log_le_log (Real.exp_pos _) hVi_lo
        rw [Real.log_exp] at h1
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith only [hℓ1_ge]) α) h1 16
        rw [← Real.rpow_natCast (((ℓ : ℝ) - 1) ^ α) 16, ← Real.rpow_mul (by linarith only [hℓ1_ge])] at hpow
        have heq : α * (16 : ℕ) = 1 := by dsimp [α]; norm_num
        rw [heq, Real.rpow_one] at hpow
        linarith only [hpow]
      have h4bound := (hd₀_prop ((Vs i).card : ℝ) hVi_d₀).2.2.2.1
      linarith only [h4ℓ, hℓ_le_log, h4bound]
    -- 3. Bound |B_i| ≤ |A_i| / (log |A_i|)^10 ≤ |V_i| / (log |V_i|)^10 (since x / (log x)^10 is increasing for log x ≥ 10!)
    have hpart3 : ((Bs i).card : ℝ) ≤ ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 := by
      have hBi := hB_le i hi
      -- Show x / (log x)^10 ≤ y / (log y)^10 for exp 20 ≤ x ≤ y!
      set x := ((As i).card : ℝ)
      set y := ((Vs i).card : ℝ)
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hAi_e20
      have hxy : x ≤ y := hVi_ge_Ai i hi
      have hlx : 20 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hAi_e20
      have hs_nn : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div hx_pos).mpr hxy)
      set s' := Real.log (y / x)
      have hlogy : Real.log y = Real.log x + s' := by
        dsimp [s']; rw [Real.log_div hVi_pos.ne' hx_pos.ne']; ring
      have hratio : Real.log y / Real.log x ≤ 1 + s' / 20 := by
        rw [hlogy, add_div, div_self (by linarith only [hlx])]
        have := div_le_div_of_nonneg_left hs_nn (by norm_num : (0 : ℝ) < 20) hlx
        linarith only [this]
      have h10 : (1 + s' / 20) ^ 10 ≤ Real.exp s' := by
        have h1 : 1 + s' / 20 ≤ Real.exp (s' / 20) := by linarith [Real.add_one_le_exp (s' / 20)]
        have h2 : (1 + s' / 20) ^ 10 ≤ (Real.exp (s' / 20)) ^ 10 :=
          pow_le_pow_left₀ (by positivity) h1 10
        rw [← Real.exp_nat_mul] at h2
        exact h2.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
      rw [Real.exp_log (div_pos hVi_pos hx_pos)] at h10
      have hpow : (Real.log y / Real.log x) ^ 10 ≤ y / x :=
        (pow_le_pow_left₀ (by positivity) hratio 10).trans h10
      rw [div_pow, div_le_div_iff₀ (by positivity) hx_pos] at hpow
      have hmono : x / (Real.log x) ^ 10 ≤ y / (Real.log y) ^ 10 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact hBi.trans hmono
    -- Combine parts 1, 2, 3: |N_{S\U}(V_i)| ≤ |N_{S\(U∪B_i∪C_i)}(V_i)| + |B_i| + |N_{S\(U∪B_i)}(V_i) ∩ C_i|
    have hcomb : (nbrSet G (S \ U) (Vs i)).card ≤
        (nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card + (Bs i).card +
        (nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i).card := by
      have hsub_u : nbrSet G (S \ U) (Vs i) ⊆
          nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i) ∪ Bs i ∪ (nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i) := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_inter]
        by_cases hvB : v ∈ Bs i
        · left; right; exact hvB
        · by_cases hvC : v ∈ Cs i
          · right
            refine ⟨?_, hvC⟩
            rw [mem_nbrSet] at hv ⊢
            refine ⟨?_, hv.2⟩
            simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
            exact ⟨hv.1.1, by tauto⟩
          · left; left
            rw [mem_nbrSet] at hv ⊢
            refine ⟨?_, hv.2⟩
            simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
            exact ⟨hv.1.1, by tauto⟩
      calc (nbrSet G (S \ U) (Vs i)).card
          ≤ (nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i) ∪ Bs i ∪
              (nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i)).card := Finset.card_le_card hsub_u
        _ ≤ (nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i) ∪ Bs i).card +
              (nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i).card := Finset.card_union_le _ _
        _ ≤ (nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card + (Bs i).card +
              (nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcomb_r : ((nbrSet G (S \ U) (Vs i)).card : ℝ) ≤
        ((nbrSet G (S \ (U ∪ Bs i ∪ Cs i)) (Vs i)).card : ℝ) + ((Bs i).card : ℝ) +
        ((nbrSet G (S \ (U ∪ Bs i)) (Vs i) ∩ Cs i).card : ℝ) := by exact_mod_cast hcomb
    have hq_nn : 0 ≤ ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlogVi_pos.le 10)
    have hsum4 : 2 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 +
        ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 +
        ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 =
        4 * (((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10) := by ring
    have h5eq : 5 * ((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10 =
        5 * (((Vs i).card : ℝ) / (Real.log ((Vs i).card : ℝ)) ^ 10) := by ring
    linarith only [hcomb_r, hpart1, hpart2, hpart3, hq_nn, hsum4, h5eq]
  -- Check conditions for lem_newbit!
  have hVs_sub_K : ∀ i ∈ I, Vs i ⊆ S \ U := fun i _ =>
    (ball_subset_S G _ _ _).trans (by intro v hv; simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢; exact ⟨hv.1, fun h => hv.2 (Or.inl (Or.inl h))⟩)
  have hVs_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Vs i) (Vs j) := by
    intro i hi j hj hij
    have h1 := ball_mono_radius G (S \ (U ∪ Bs i ∪ Cs i)) (As i) (by have := (hℓ_spec i hi).2.1; omega : ℓ_of i - 1 ≤ ℓ₀)
    have h2 := ball_mono_radius G (S \ (U ∪ Bs j ∪ Cs j)) (As j) (by have := (hℓ_spec j hj).2.1; omega : ℓ_of j - 1 ≤ ℓ₀)
    exact (hballs_disj i hi j hj hij).mono h1 h2
  have hVs_card : ∀ i ∈ I, ε₂ * d ≤ ((Vs i).card : ℝ) ∧
      ((Vs i).card : ℝ) ≤ Real.exp ((Real.log (Real.log n)) ^ 2) := by
    intro i hi
    have hℓ_le := (hℓ_spec i hi).2.1
    have hVi_upper : ((Vs i).card : ℝ) ≤ Real.exp ((Real.log (Real.log n)) ^ 2) := by
      have h1 : (Vs i).card ≤ (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀).card :=
        Finset.card_le_card (ball_mono_radius G _ _ (by omega))
      exact ((Nat.cast_le.mpr h1).trans (hcontra i hi).le).trans hn_logk_D
    refine ⟨?_, hVi_upper⟩
    by_cases hbig : ε₂ * d ≤ ((As i).card : ℝ)
    · exact hbig.trans (hVi_ge_Ai i hi)
    · push Not at hbig
      -- Since ℓ_of i ≥ 2, ball^1(A_i) ⊆ Vs i! Pick a ∈ As i; its neighbors in S outside U ∪ B_i ∪ (N(A_i) ∩ C_i) lie in ball^1(A_i)!
      have hA_ne : (As i).Nonempty := by
        rw [← Finset.card_pos]
        have : (0 : ℝ) < ((As i).card : ℝ) := lt_of_lt_of_le (Real.exp_pos 20)
          ((le_max_right _ _).trans ((le_max_right _ _).trans (hA_big i hi)))
        exact Nat.cast_pos.mp this
      obtain ⟨a, ha⟩ := hA_ne
      have haS : a ∈ S := (Finset.mem_sdiff.mp ((hsub i hi).1 ha)).1
      have ha_in : a ∈ S \ (U ∪ Bs i ∪ Cs i) := by
        rw [Finset.mem_sdiff]; refine ⟨haS, ?_⟩
        simp only [Finset.mem_union]
        rintro ((hU | hB) | hC)
        · exact (Finset.mem_sdiff.mp ((hsub i hi).1 ha)).2 hU
        · exact Finset.disjoint_left.mp (hdisj i hi) (Finset.mem_union_left _ hB) ha
        · exact Finset.disjoint_left.mp (hdisj i hi) (Finset.mem_union_right _ hC) ha
      have ha_ball0 : a ∈ ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 0 :=
        Finset.mem_inter.mpr ⟨ha, ha_in⟩
      have ha_ball_l0 : a ∈ ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ :=
        ball_mono_radius G _ _ (Nat.zero_le _) ha_ball0
      have hdeg_aU : ((nbrIn G U a).card : ℝ) ≤ (1 - 2 * ε₂) * d := hdegU i hi a ha_ball_l0
      have hC1 := hC_lim i hi 1 le_rfl
      have hsub_eq : (S \ (U ∪ Bs i)) \ Cs i = S \ (U ∪ Bs i ∪ Cs i) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [hsub_eq] at hC1
      -- Every neighbor of a in S lies in nbrIn G U a ∪ Bs i ∪ (nbrSet G (S \ (U ∪ Bs i)) (ball 0) ∩ Cs i) ∪ ball 1!
      have hcov : nbrIn G S a ⊆
          nbrIn G U a ∪ Bs i ∪ (nbrSet G (S \ (U ∪ Bs i)) (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 0) ∩ Cs i) ∪
          ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 1 := by
        intro v hv
        rw [mem_nbrIn] at hv
        simp only [Finset.mem_union, Finset.mem_inter]
        by_cases hvU : v ∈ U
        · left; left; left; exact mem_nbrIn.mpr ⟨hvU, hv.2⟩
        · by_cases hvB : v ∈ Bs i
          · left; left; right; exact hvB
          · by_cases hvC : v ∈ Cs i
            · left; right
              refine ⟨?_, hvC⟩
              rw [mem_nbrSet]
              refine ⟨?_, ?_, a, ha_ball0, hv.2⟩
              · simp only [Finset.mem_sdiff, Finset.mem_union]; exact ⟨hv.1, by tauto⟩
              · intro hv0
                exact (Finset.mem_sdiff.mp (ball_subset_S G _ _ 0 hv0)).2 (Finset.mem_union_right _ hvC)
            · right
              rw [ball_succ, Finset.mem_union]
              by_cases hv0 : v ∈ ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 0
              · left; exact hv0
              · right
                rw [mem_nbrSet]
                refine ⟨?_, hv0, a, ha_ball0, hv.2⟩
                simp only [Finset.mem_sdiff, Finset.mem_union]; exact ⟨hv.1, by tauto⟩
      have hball1_sub : ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 1 ⊆ Vs i :=
        ball_mono_radius G _ _ (by have := hℓ_ge2 i hi; omega)
      have hcard_cov : degIn G S a ≤ (nbrIn G U a).card + (Bs i).card + 4 + (Vs i).card := by
        have hC1' : (nbrSet G (S \ (U ∪ Bs i)) (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 0) ∩ Cs i).card ≤ 4 := by
          simpa using hC1
        have h1 := Finset.card_le_card hcov
        have h2 := Finset.card_le_card hball1_sub
        have h3 := Finset.card_union_le (nbrIn G U a ∪ Bs i ∪ (nbrSet G (S \ (U ∪ Bs i)) (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 0) ∩ Cs i))
          (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 1)
        have h4 := Finset.card_union_le (nbrIn G U a ∪ Bs i) (nbrSet G (S \ (U ∪ Bs i)) (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) 0) ∩ Cs i)
        have h5 := Finset.card_union_le (nbrIn G U a) (Bs i)
        dsimp [degIn]; omega
      have hcard_r : (degIn G S a : ℝ) ≤ ((nbrIn G U a).card : ℝ) + ((Bs i).card : ℝ) + 4 + ((Vs i).card : ℝ) := by
        exact_mod_cast hcard_cov
      have hBi_small : ((Bs i).card : ℝ) + 4 ≤ ε₂ * d := by
        have hAi_d₀ : d₀ ≤ ((As i).card : ℝ) := (le_max_left _ _).trans (hA_big i hi)
        have hBi1 := hB_le i hi
        have hAi_log : (Real.log ((As i).card : ℝ)) ^ 10 ≥ 100 := (hd₀_prop _ hAi_d₀).2.2.2.2.1
        have hB4 := (hd₀_prop ((As i).card : ℝ) hAi_d₀).2.2.2.2.2.1
        -- |B_i| + 4 ≤ ε₂ * |A_i| < ε₂ * (ε₂ * d) ≤ ε₂ * d!
        have : ε₂ * ((As i).card : ℝ) ≤ ε₂ * d := by nlinarith
        linarith
      linarith [hmindeg a haS]
  have hVs_U : ∀ i ∈ I, ∀ v ∈ Vs i, ((nbrIn G U v).card : ℝ) ≤ d := by
    intro i hi v hv
    have hv_l0 : v ∈ ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ :=
      ball_mono_radius G _ _ (by have := (hℓ_spec i hi).2.1; omega) hv
    have := hdegU i hi v hv_l0
    nlinarith
  have hlt_n8 := hnewbit G S U I Vs d hd_d1 hd_le hexp hUS hU_card hVs_sub_K hVs_disj hVs_card hclaim hVs_U
  -- On the other hand, |⋃_{i ∈ I} V_i| = ∑ |V_i| ≥ |I| ≥ n^(1/8), contradiction!
  have hunion_ge : (I.card : ℝ) ≤ ((I.biUnion Vs).card : ℝ) := by
    rw [Finset.card_biUnion hVs_disj, Nat.cast_sum]
    have hge1 : ∀ i ∈ I, (1 : ℝ) ≤ ((Vs i).card : ℝ) := fun i hi => by
      have hAi_100 : (100 : ℝ) ≤ ((As i).card : ℝ) :=
        (le_max_left 100 (Real.exp 20)).trans ((le_max_right d₀ _).trans (hA_big i hi))
      linarith only [hAi_100, hVi_ge_Ai i hi]
    calc (I.card : ℝ) = ∑ _i ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ I, ((Vs i).card : ℝ) := Finset.sum_le_sum hge1
  linarith

/-- Proposition 3.10 of Liu–Montgomery (2023) (`prop-trimming`):
Any `(D, m)`-expansion `F` of `v` contains a `(D', m)`-expansion `F' ⊆ F` of `v`
for every `1 ≤ D' ≤ D`. -/
theorem prop_trimming (G : SimpleGraph V) (S F : Finset V) (v : V) {D D' m : ℕ}
    (hexp : IsExpansion G S F v D m) (hD'1 : 1 ≤ D') (hD'le : D' ≤ D) :
    ∃ F' ⊆ F, IsExpansion G S F' v D' m := by
  classical
  -- Induction on diff = D - D'
  generalize hdiff : D - D' = diff
  induction diff generalizing F D with
  | zero =>
    have hEq : D = D' := by omega
    subst hEq
    exact ⟨F, Subset.rfl, hexp⟩
  | succ diff ih =>
    have hD_ge2 : 2 ≤ D := by omega
    rcases hexp with ⟨hFS, hvF, hFcard, hFball⟩
    -- Define distance in F from v as minimal r ≤ m with u ∈ ball G F {v} r
    have hex_r : ∀ u ∈ F, ∃ r, u ∈ ball G F {v} r := fun u hu => ⟨m, hFball hu⟩
    let dist (u : V) : ℕ := if hu : u ∈ F then Nat.find (hex_r u hu) else 0
    have hF_ne : F.Nonempty := ⟨v, hvF⟩
    obtain ⟨w, hwF, hw_max⟩ := Finset.exists_max_image F dist hF_ne
    have hdist_v : dist v = 0 := by
      dsimp [dist]; rw [dif_pos hvF]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (by simp [ball_zero, hvF]))
    have hw_ne_v : w ≠ v := by
      intro hwv
      -- Then every u ∈ F has dist u = 0, so u ∈ ball G F {v} 0 = {v}, contradicting F.card ≥ 2!
      have hsub : F ⊆ {v} := by
        intro u hu
        have hdu : dist u = 0 := Nat.eq_zero_of_le_zero (by rw [← hdist_v, ← hwv]; exact hw_max u hu)
        have hu0 : u ∈ ball G F {v} 0 := by
          have := Nat.find_spec (hex_r u hu)
          have hfind : Nat.find (hex_r u hu) = 0 := by simpa [dist, hu] using hdu
          rwa [hfind] at this
        simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton] at hu0
        exact Finset.mem_singleton.mpr hu0.1
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton, hFcard] at this
      omega
    -- F' = F.erase w is a (D - 1, m)-expansion of v!
    let F' := F.erase w
    have hF'_sub : F' ⊆ F := Finset.erase_subset w F
    have hF'_exp : IsExpansion G S F' v (D - 1) m := by
      refine ⟨hF'_sub.trans hFS, Finset.mem_erase.mpr ⟨hw_ne_v.symm, hvF⟩,
        by rw [Finset.card_erase_of_mem hwF, hFcard], ?_⟩
      intro u huF'
      have huF : u ∈ F := Finset.mem_of_mem_erase huF'
      have hu_ne_w : u ≠ w := Finset.ne_of_mem_erase huF'
      have hdu_spec : u ∈ ball G F {v} (dist u) := by
        dsimp [dist]; rw [dif_pos huF]; exact Nat.find_spec (hex_r u huF)
      have hdu_le_m : dist u ≤ m := by
        dsimp [dist]; rw [dif_pos huF]; exact Nat.find_min' _ (hFball huF)
      have hdu_le_dw : dist u ≤ dist w := hw_max u huF
      obtain ⟨x, hx, p, hp, hplen, hpsup⟩ := (mem_ball_iff_exists_path G F {v} (dist u) u).mp hdu_spec
      have hxv : x = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      subst x
      -- w cannot lie on p! If w ∈ p.support, since w ≠ u, p.takeUntil w has length < p.length ≤ dist u ≤ dist w!
      have hw_not_p : w ∉ p.support := by
        intro hwp
        let q := p.takeUntil w hwp
        have hq_lt : q.length < p.length := by
          have h1 := SimpleGraph.Walk.take_spec p hwp
          have h2 : q.length + (p.dropUntil w hwp).length = p.length := by
            rw [← SimpleGraph.Walk.length_append, h1]
          have hpos : 0 < (p.dropUntil w hwp).length := by
            cases hd : p.dropUntil w hwp with
            | nil => exact absurd rfl hu_ne_w.symm
            | cons _ _ => simp
          omega
        have hw_ball : w ∈ ball G F {v} q.length := by
          rw [mem_ball_iff_exists_path]
          exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvF⟩, q,
            hp.takeUntil hwp, le_rfl,
            fun z hz => hpsup z (SimpleGraph.Walk.support_takeUntil_subset_support p hwp hz)⟩
        have hdw_le : dist w ≤ q.length := by
          dsimp [dist]; rw [dif_pos hwF]; exact Nat.find_min' _ hw_ball
        omega
      rw [mem_ball_iff_exists_path]
      refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, Finset.mem_erase.mpr ⟨hw_ne_v.symm, hvF⟩⟩,
        p, hp, hplen.trans hdu_le_m, fun z hz => ?_⟩
      exact Finset.mem_erase.mpr ⟨fun hzw => hw_not_p (hzw ▸ hz), hpsup z hz⟩
    obtain ⟨F'', hF''_sub, hF''_exp⟩ := ih F' hF'_exp (by omega) (by omega)
    exact ⟨F'', hF''_sub.trans hF'_sub, hF''_exp⟩

end LemNewbitOtherAndTrimming

end Jsp0083



