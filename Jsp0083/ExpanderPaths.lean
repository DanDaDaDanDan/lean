import Jsp0083.RobustAdjuster

/-!
# JSP-000083: Paths of Exact Lengths in Sublinear Expanders (Theorem 2.7)
(Liu–Montgomery 2023, Lemmas 4.4, 4.5 & Theorem 2.7 `mainthm`)

Proves unconditionally:
- `lem_adj_to_adj_path` (Lemma 4.4): chaining simple adjusters from `lem_robust_adj` into a
  `(D, m, r)`-adjuster in `G[S \ U]` for any `1 ≤ r ≤ 30 * m`.
- `lem_finalconnect` (Lemma 4.5): connecting two disjoint `(D, m)`-expansions in `G[S \ U]`
  by a path of ANY prescribed length `ℓ ∈ [(log n)^7, n / (log n)^12]` matching the bipartition parity.
- `liu_montgomery_expander_paths` (Theorem 2.7 `mainthm`): in any `TK_{⌊d/2⌋}^{(2)}`-free
  bipartite `(1/1220, ε₂ * d)`-expander `G[S]` with `δ(G[S]) ≥ d ≥ d₀`, every distinct pair
  `x, y ∈ S` is joined by a path of EVERY length `ℓ ∈ [(log |S|)^7, |S| / (log |S|)^12]`
  matching the bipartition parity.
-/

open Finset Function Filter

namespace Jsp0083

section ExpanderPathsSection

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1600000 in
/-- Lemma 4.4 of Liu–Montgomery (2023) (`lem-adj-to-adj-path`):
With `ε₁ = 1 / 1220`, for every `0 < ε₂ < 1 / 5` and `k ≥ 10`, there exists `d₀` such that
every `TK_{⌊d/2⌋}^{(2)}`-free bipartite `(ε₁, ε₂ * d)`-expander `G[S]` with `δ(G[S]) ≥ d ≥ d₀`,
`m = ⌊(1000 / ε₁) * (log n)^3⌋`, `(log n)^10 ≤ D ≤ (log n)^k`, `1 ≤ r ≤ 30 * m`, and
`U ⊆ S` with `|U| ≤ D / (2 * (log n)^3)` contains a `(D, m, r)`-adjuster in `G[S \ U]`. -/
theorem lem_adj_to_adj_path (ε₂ : ℝ) (k : ℕ) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 5) (hk : 10 ≤ k) :
    let ε₁ : ℝ := 1 / 1220
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S U : Finset V) (d : ℝ) (D r : ℕ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsBipartiteOn G S →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d ≤ (degIn G S v : ℝ)) →
      ¬ HasKSubdivision G S (Nat.floor (d / 2)) →
      U ⊆ S →
      (Real.log (S.card : ℝ)) ^ 10 ≤ (D : ℝ) →
      (D : ℝ) ≤ (Real.log (S.card : ℝ)) ^ k →
      (U.card : ℝ) ≤ (D : ℝ) / (2 * (Real.log (S.card : ℝ)) ^ 3) →
      let m : ℕ := Nat.floor (1000 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)
      1 ≤ r → r ≤ 30 * m →
      Nonempty (IsAdjuster G (S \ U) D m r) := by
  classical
  intro ε₁
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; norm_num
  have hε₁_lt : ε₁ < 1 := by dsimp [ε₁]; norm_num
  have hε₂_lt1 : ε₂ < 1 := by linarith only [hε₂_lt]
  obtain ⟨d_rob, _, hrob⟩ := lem_robust_adj (V := V) ε₂ k hε₂ hε₂_lt (by omega)
  obtain ⟨d_conn, _, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt1
  have hev : ∀ᶠ x : ℝ in atTop,
      max d_rob d_conn ≤ x ∧
      1000 / ε₁ + 1000 ≤ Real.log x ∧
      310 * (1000 / ε₁ * (Real.log x) ^ 3) ^ 2 ≤ (Real.log x) ^ 7 / 2 := by
    have h1 : ∀ᶠ x : ℝ in atTop, 310 * (1000 / ε₁ * (Real.log x) ^ 3) ^ 2 ≤ (Real.log x) ^ 7 / 2 := by
      filter_upwards [eventually_log_ge (620 * (1000 / ε₁) ^ 2 + 10)] with x hl
      have hl_pos : 0 < Real.log x := by
        have : 0 ≤ 620 * (1000 / ε₁) ^ 2 := by positivity
        linarith only [hl, this]
      have h7 : (Real.log x) ^ 7 = Real.log x * (Real.log x) ^ 6 := by ring
      have heq : 310 * (1000 / ε₁ * (Real.log x) ^ 3) ^ 2 = 310 * (1000 / ε₁) ^ 2 * (Real.log x) ^ 6 := by ring
      have hmul := mul_le_mul_of_nonneg_right (by linarith only [hl] : 620 * (1000 / ε₁) ^ 2 ≤ Real.log x)
        (pow_nonneg hl_pos.le 6)
      rw [h7, heq]; linarith only [hmul]
    filter_upwards [eventually_ge_atTop (max d_rob d_conn),
      eventually_log_ge (1000 / ε₁ + 1000), h1] with x a b c
    exact ⟨a, b, c⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S U d D r hd_ge hd_le hbip hexp hmindeg hnotk2 hUS hD_lo hD_hi hU_le m hr1 hr_le
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_rc, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, hn_log, hn_m2⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  have hd_rob : d_rob ≤ d := (le_max_left _ _).trans hd_rc
  have hd_conn : d_conn ≤ d := (le_max_right _ _).trans hd_rc
  set n : ℝ := (S.card : ℝ)
  have hd_pos : 0 < d := by linarith only [hd_ge, le_max_right d₀ 100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have : 0 < 1000 / ε₁ := by positivity
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge1000]
  have hD_ge1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (Real.log n) ^ 10 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    exact_mod_cast (this.trans hD_lo)
  set m_rob : ℕ := Nat.floor (240 / ε₁ * (Real.log n) ^ 3)
  have h2mrob_le_half : 2 * m_rob ≤ m / 2 := by
    have hfl1 : (m_rob : ℝ) ≤ 240 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
    have hfl2 : 1000 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h40 : (40 : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := by
      have ha : (40 : ℝ) ≤ 40 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
      nlinarith only [ha, hb]
    have h4 : (4 * m_rob + 2 : ℝ) ≤ (m : ℝ) := by
      have heq : 4 * (240 / ε₁ * (Real.log n) ^ 3) + 40 / ε₁ * (Real.log n) ^ 3 = 1000 / ε₁ * (Real.log n) ^ 3 := by ring
      linarith only [hfl1, hfl2, h40, heq]
    have h4n : 4 * m_rob + 2 ≤ m := by exact_mod_cast h4
    omega
  have hm_ge100 : 100 ≤ m := by
    have hfl : 1000 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have ha : (1000 : ℝ) ≤ 1000 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    have : (100 : ℝ) ≤ (m : ℝ) := by nlinarith only [hfl, ha, hb]
    exact_mod_cast this
  have hconn_len_half : 40 / ε₁ * (Real.log n) ^ 3 ≤ (m / 2 : ℕ) := by
    have hfl : 1000 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 80 / ε₁ * (Real.log n) ^ 3 + 4 ≤ (m : ℝ) := by
      have ha : (920 : ℝ) ≤ 920 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
      have heq : 80 / ε₁ * (Real.log n) ^ 3 + 920 / ε₁ * (Real.log n) ^ 3 = 1000 / ε₁ * (Real.log n) ^ 3 := by ring
      nlinarith only [hfl, ha, hb, heq]
    have h2 : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
    linarith only [h1, h2]
  have h310m2 : 310 * (m : ℝ) ^ 2 ≤ (D : ℝ) / (2 * (Real.log n) ^ 3) := by
    have hfl : (m : ℝ) ≤ 1000 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hfl 2
    have h1 : 310 * (m : ℝ) ^ 2 ≤ (Real.log n) ^ 7 / 2 := by linarith only [hsq, hn_m2]
    have h2 : (Real.log n) ^ 7 / 2 = (Real.log n) ^ 10 / (2 * (Real.log n) ^ 3) := by
      field_simp [hlogn_pos.ne']
    have h3 := div_le_div_of_nonneg_right hD_lo (by positivity : (0 : ℝ) ≤ 2 * (Real.log n) ^ 3)
    linarith only [h1, h2, h3]
  have hU_le_D : (U.card : ℝ) ≤ (D : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 * (Real.log n) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
      linarith only [this]
    have h2 : (D : ℝ) / (2 * (Real.log n) ^ 3) ≤ (D : ℝ) := div_le_self (Nat.cast_nonneg D) h1
    exact hU_le.trans h2
  -- Induction on r (1 ≤ r ≤ 30 * m)!
  induction r with
  | zero => omega
  | succ r' ih =>
    by_cases hr0 : r' = 0
    · subst hr0
      have hU_10D : (U.card : ℝ) ≤ 10 * (D : ℝ) := by linarith only [hU_le_D, Nat.cast_nonneg (α := ℝ) D]
      obtain ⟨adj₁⟩ := hrob G S U d D hd_rob hd_le hbip hexp hmindeg hnotk2 hUS hD_ge1 hD_hi hU_10D
      exact ⟨isAdjuster_mono adj₁ Subset.rfl (h2mrob_le_half.trans (Nat.div_le_self m 2))⟩
    · have hr'_ge1 : 1 ≤ r' := by omega
      obtain ⟨adj₁⟩ := ih hr'_ge1 (by omega)
      -- Pick a second adjuster adj₂ disjoint from U' := U ∪ adj₁.A ∪ adj₁.F₁ ∪ adj₁.F₂!
      set U' : Finset V := U ∪ adj₁.A ∪ adj₁.F₁ ∪ adj₁.F₂
      have hU'_sub : U' ⊆ S := Finset.union_subset
        (Finset.union_subset (Finset.union_subset hUS (adj₁.hA_sub.trans Finset.sdiff_subset))
          (adj₁.hF₁_sub.trans Finset.sdiff_subset))
        (adj₁.hF₂_sub.trans Finset.sdiff_subset)
      have hU'_10D : (U'.card : ℝ) ≤ 10 * (D : ℝ) := by
        have h1 : U'.card ≤ U.card + adj₁.A.card + adj₁.F₁.card + adj₁.F₂.card := by
          have a := Finset.card_union_le (U ∪ adj₁.A ∪ adj₁.F₁) adj₁.F₂
          have b := Finset.card_union_le (U ∪ adj₁.A) adj₁.F₁
          have c := Finset.card_union_le U adj₁.A
          dsimp [U']; omega
        rw [adj₁.hexp₁.2.2.1, adj₁.hexp₂.2.2.1] at h1
        have hA1 : adj₁.A.card ≤ 300 * m ^ 2 := by
          have := adj₁.hA_card
          have h30 : r' ≤ 30 * m := by omega
          nlinarith only [this, h30]
        have h1r : (U'.card : ℝ) ≤ (U.card : ℝ) + 300 * (m : ℝ) ^ 2 + (D : ℝ) + (D : ℝ) := by
          exact_mod_cast (show U'.card ≤ U.card + 300 * m ^ 2 + D + D by omega)
        have h300_D : 300 * (m : ℝ) ^ 2 ≤ (D : ℝ) := by
          have h1' : (1 : ℝ) ≤ 2 * (Real.log n) ^ 3 := by
            have : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
            linarith only [this]
          have h2' : (D : ℝ) / (2 * (Real.log n) ^ 3) ≤ (D : ℝ) := div_le_self (Nat.cast_nonneg D) h1'
          have hnn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
          linarith only [h310m2, h2', hnn]
        linarith only [h1r, hU_le_D, h300_D, Nat.cast_nonneg (α := ℝ) D]
      obtain ⟨adj₂_raw⟩ := hrob G S U' d D hd_rob hd_le hbip hexp hmindeg hnotk2 hU'_sub hD_ge1 hD_hi hU'_10D
      let adj₂ : IsAdjuster G (S \ U') D (m / 2) 1 := isAdjuster_mono adj₂_raw Subset.rfl h2mrob_le_half
      -- Connect adj₁.F₁ ∪ adj₁.F₂ to adj₂.F₁ ∪ adj₂.F₂ avoiding W := U ∪ adj₁.A ∪ adj₂.A!
      set W : Finset V := U ∪ adj₁.A ∪ adj₂.A
      have hW_sub : W ⊆ S \ ((adj₁.F₁ ∪ adj₁.F₂) ∪ (adj₂.F₁ ∪ adj₂.F₂)) := by
        intro w hw
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [W, Finset.mem_union] at hw
          rcases hw with (hU | hA1) | hA2
          · exact hUS hU
          · exact (Finset.mem_sdiff.mp (adj₁.hA_sub hA1)).1
          · exact (Finset.mem_sdiff.mp (adj₂.hA_sub hA2)).1
        · simp only [W, Finset.mem_union] at hw ⊢
          rintro ((h1 | h2) | (h3 | h4))
          · rcases hw with (hU | hA1) | hA2
            · exact (Finset.mem_sdiff.mp (adj₁.hF₁_sub h1)).2 hU
            · exact Finset.disjoint_left.mp adj₁.hdisj₁A h1 hA1
            · exact (Finset.mem_sdiff.mp (adj₂.hA_sub hA2)).2 (by simp [U', h1])
          · rcases hw with (hU | hA1) | hA2
            · exact (Finset.mem_sdiff.mp (adj₁.hF₂_sub h2)).2 hU
            · exact Finset.disjoint_left.mp adj₁.hdisj₂A h2 hA1
            · exact (Finset.mem_sdiff.mp (adj₂.hA_sub hA2)).2 (by simp [U', h2])
          · rcases hw with (hU | hA1) | hA2
            · exact (Finset.mem_sdiff.mp (adj₂.hF₁_sub h3)).2 (by simp [U', hU])
            · exact (Finset.mem_sdiff.mp (adj₂.hF₁_sub h3)).2 (by simp [U', hA1])
            · exact Finset.disjoint_left.mp adj₂.hdisj₁A h3 hA2
          · rcases hw with (hU | hA1) | hA2
            · exact (Finset.mem_sdiff.mp (adj₂.hF₂_sub h4)).2 (by simp [U', hU])
            · exact (Finset.mem_sdiff.mp (adj₂.hF₂_sub h4)).2 (by simp [U', hA1])
            · exact Finset.disjoint_left.mp adj₂.hdisj₂A h4 hA2
      have hW_conn : (W.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * (D : ℝ) := by
        have h1 : W.card ≤ U.card + adj₁.A.card + adj₂.A.card := by
          have a := Finset.card_union_le (U ∪ adj₁.A) adj₂.A
          have b := Finset.card_union_le U adj₁.A
          dsimp [W]; omega
        have hA1 : adj₁.A.card ≤ 300 * m ^ 2 := by
          have := adj₁.hA_card
          have h30 : r' ≤ 30 * m := by omega
          nlinarith only [this, h30]
        have hA2 : adj₂.A.card ≤ 10 * m ^ 2 := by
          have := adj₂.hA_card
          have hdiv : m / 2 ≤ m := Nat.div_le_self m 2
          nlinarith only [this, hdiv, hm_ge100]
        have h1r : (W.card : ℝ) ≤ (U.card : ℝ) + 310 * (m : ℝ) ^ 2 := by
          exact_mod_cast (show W.card ≤ U.card + 310 * m ^ 2 by omega)
        have hW_le : (W.card : ℝ) ≤ (D : ℝ) / (Real.log n) ^ 3 := by
          have hsum : (D : ℝ) / (2 * (Real.log n) ^ 3) + (D : ℝ) / (2 * (Real.log n) ^ 3) =
              (D : ℝ) / (Real.log n) ^ 3 := by ring
          linarith only [h1r, hU_le, h310m2, hsum]
        have hmul := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp hW_le
        linarith only [hmul, Nat.cast_nonneg (α := ℝ) D]
      have hF12_card : (D : ℝ) ≤ ((adj₁.F₁ ∪ adj₁.F₂).card : ℝ) := by
        have : D ≤ (adj₁.F₁ ∪ adj₁.F₂).card :=
          adj₁.hexp₁.2.2.1.symm.le.trans (Finset.card_le_card Finset.subset_union_left)
        exact_mod_cast this
      have hF34_card : (D : ℝ) ≤ ((adj₂.F₁ ∪ adj₂.F₂).card : ℝ) := by
        have : D ≤ (adj₂.F₁ ∪ adj₂.F₂).card :=
          adj₂.hexp₁.2.2.1.symm.le.trans (Finset.card_le_card Finset.subset_union_left)
        exact_mod_cast this
      obtain ⟨u₀, hu₀, v₀, hv₀, P_raw, hPraw_p, hPraw_len, hPraw_sup⟩ :=
        hconn G S (adj₁.F₁ ∪ adj₁.F₂) (adj₂.F₁ ∪ adj₂.F₂) W d (D : ℝ) hd_conn hd_le (by exact_mod_cast hD_ge1)
          hexp (fun v hv => by linarith only [hmindeg v hv])
          (Finset.union_subset (adj₁.hF₁_sub.trans Finset.sdiff_subset) (adj₁.hF₂_sub.trans Finset.sdiff_subset))
          (Finset.union_subset (adj₂.hF₁_sub.trans Finset.sdiff_subset) (adj₂.hF₂_sub.trans Finset.sdiff_subset))
          hW_sub hF12_card hF34_card hW_conn
      obtain ⟨u₁, hu₁, v₁, hv₁, P, hPp, hPlen, hPsup, hP_A, hP_B⟩ :=
        exists_minimal_path_between (S := S \ W) (A := adj₁.F₁ ∪ adj₁.F₂) (B := adj₂.F₁ ∪ adj₂.F₂)
          hu₀ hv₀ P_raw hPraw_p hPraw_sup
      have hP_len_half : P.length ≤ m / 2 := by
        exact_mod_cast ((Nat.cast_le.mpr hPlen).trans (hPraw_len.trans hconn_len_half))
      -- Orient adj₁ and adj₂ so u₁ ∈ adj₁'.F₁ and v₁ ∈ adj₂'.F₁!
      let adj₁' : IsAdjuster G (S \ U) D m r' := if u₁ ∈ adj₁.F₁ then adj₁ else isAdjuster_swap adj₁
      let adj₂' : IsAdjuster G (S \ U') D (m / 2) 1 := if v₁ ∈ adj₂.F₁ then adj₂ else isAdjuster_swap adj₂
      have hu₁_F1 : u₁ ∈ adj₁'.F₁ := by
        dsimp [adj₁']; split_ifs with h
        · exact h
        · exact (Finset.mem_union.mp hu₁).resolve_left h
      have hv₁_F1 : v₁ ∈ adj₂'.F₁ := by
        dsimp [adj₂']; split_ifs with h
        · exact h
        · exact (Finset.mem_union.mp hv₁).resolve_left h
      have hA1'_eq : adj₁'.A = adj₁.A := by dsimp [adj₁']; split_ifs <;> rfl
      have hA2'_eq : adj₂'.A = adj₂.A := by dsimp [adj₂']; split_ifs <;> rfl
      have hF12'_eq : adj₁'.F₁ ∪ adj₁'.F₂ = adj₁.F₁ ∪ adj₁.F₂ := by dsimp [adj₁']; split_ifs; rfl; exact Finset.union_comm _ _
      have hF34'_eq : adj₂'.F₁ ∪ adj₂'.F₂ = adj₂.F₁ ∪ adj₂.F₂ := by dsimp [adj₂']; split_ifs; rfl; exact Finset.union_comm _ _
      have hU'_sub_SU : S \ U' ⊆ S \ U := fun w hw =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, fun hU => (Finset.mem_sdiff.mp hw).2 (by simp [U', hU])⟩
      obtain ⟨Q, hQp, hQlen, hQsub⟩ :=
        extend_path_in_expansions adj₁'.hexp₁ (isExpansion_mono adj₂'.hexp₁ hU'_sub_SU le_rfl) hu₁_F1 hv₁_F1 P
      have hQlen_2m : Q.length ≤ 2 * m := by omega
      have hQ_sub_SU : ∀ w ∈ Q.support, w ∈ S \ U := fun w hw => by
        rcases hQsub w hw with h1 | h2 | h3
        · exact adj₁'.hF₁_sub h1
        · have hw' := Finset.mem_sdiff.mp (hPsup w h2)
          exact Finset.mem_sdiff.mpr ⟨hw'.1, fun hU => hw'.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
        · have hw' := Finset.mem_sdiff.mp (adj₂'.hF₁_sub h3)
          exact Finset.mem_sdiff.mpr ⟨hw'.1, fun hU => hw'.2 (by simp [U', hU])⟩
      have hQ_disj_F12 : Disjoint Q.support.toFinset adj₁'.F₂ := by
        rw [Finset.disjoint_left]; intro w hwQ hwF
        rcases hQsub w (List.mem_toFinset.mp hwQ) with h1 | h2 | h3
        · exact Finset.disjoint_left.mp adj₁'.hdisj₁₂ h1 hwF
        · have hwu := hP_A w h2 (by rw [← hF12'_eq]; exact Finset.mem_union_right _ hwF)
          exact Finset.disjoint_left.mp adj₁'.hdisj₁₂ hu₁_F1 (hwu ▸ hwF)
        · have hw' := Finset.mem_sdiff.mp (adj₂'.hF₁_sub h3)
          have hwF12 : w ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_right _ hwF
          rcases Finset.mem_union.mp hwF12 with ha | hb
          · exact hw'.2 (by simp [U', ha])
          · exact hw'.2 (by simp [U', hb])
      have hQ_disj_F22 : Disjoint Q.support.toFinset adj₂'.F₂ := by
        rw [Finset.disjoint_left]; intro w hwQ hwF
        rcases hQsub w (List.mem_toFinset.mp hwQ) with h1 | h2 | h3
        · have hw' := Finset.mem_sdiff.mp (adj₂'.hF₂_sub hwF)
          have hwF12 : w ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_left _ h1
          rcases Finset.mem_union.mp hwF12 with ha | hb
          · exact hw'.2 (by simp [U', ha])
          · exact hw'.2 (by simp [U', hb])
        · have hwv := hP_B w h2 (by rw [← hF34'_eq]; exact Finset.mem_union_right _ hwF)
          exact Finset.disjoint_left.mp adj₂'.hdisj₁₂ hv₁_F1 (hwv ▸ hwF)
        · exact Finset.disjoint_left.mp adj₂'.hdisj₁₂ h3 hwF
      have hQ_disj_A1 : Disjoint Q.support.toFinset adj₁'.A := by
        rw [Finset.disjoint_left]; intro w hwQ hwA
        rcases hQsub w (List.mem_toFinset.mp hwQ) with h1 | h2 | h3
        · exact Finset.disjoint_left.mp adj₁'.hdisj₁A h1 hwA
        · exact (Finset.mem_sdiff.mp (hPsup w h2)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hA1'_eq ▸ hwA)))
        · exact (Finset.mem_sdiff.mp (adj₂'.hF₁_sub h3)).2 (by simp [U', hA1'_eq ▸ hwA])
      have hQ_disj_A2 : Disjoint Q.support.toFinset adj₂'.A := by
        rw [Finset.disjoint_left]; intro w hwQ hwA
        rcases hQsub w (List.mem_toFinset.mp hwQ) with h1 | h2 | h3
        · have hw' := Finset.mem_sdiff.mp (adj₂'.hA_sub hwA)
          have hwF12 : w ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_left _ h1
          rcases Finset.mem_union.mp hwF12 with ha | hb
          · exact hw'.2 (by simp [U', ha])
          · exact hw'.2 (by simp [U', hb])
        · exact (Finset.mem_sdiff.mp (hPsup w h2)).2 (Finset.mem_union_right _ (hA2'_eq ▸ hwA))
        · exact Finset.disjoint_left.mp adj₂'.hdisj₁A h3 hwA
      -- Assemble the (D, m, r' + 1)-adjuster (adj₁'.v₂, adj₁'.F₂, adj₂'.v₂, adj₂'.F₂, adj₁'.A ∪ adj₂'.A ∪ Q)!
      set A_new : Finset V := adj₁'.A ∪ adj₂'.A ∪ Q.support.toFinset
      have hF22_exp : IsExpansion G (S \ U) adj₂'.F₂ adj₂'.v₂ D m :=
        isExpansion_mono adj₂'.hexp₂ hU'_sub_SU (by omega)
      have hA_new_sub : A_new ⊆ S \ U := Finset.union_subset
        (Finset.union_subset adj₁'.hA_sub (adj₂'.hA_sub.trans hU'_sub_SU))
        (fun w hw => hQ_sub_SU w (List.mem_toFinset.mp hw))
      have hA_new_card : A_new.card ≤ 10 * m * (r' + 1) := by
        have hQc : Q.support.toFinset.card ≤ 2 * m + 1 := by
          have := List.toFinset_card_le Q.support; rw [SimpleGraph.Walk.length_support] at this; omega
        have hA2c : adj₂'.A.card ≤ 5 * m := by have := adj₂'.hA_card; omega
        have hA1c : adj₁'.A.card ≤ 10 * m * r' := adj₁'.hA_card
        have a := Finset.card_union_le (adj₁'.A ∪ adj₂'.A) Q.support.toFinset
        have b := Finset.card_union_le adj₁'.A adj₂'.A
        dsimp [A_new]; nlinarith only [a, b, hQc, hA2c, hA1c, hm_ge100]
      have hF12_disj_F22 : Disjoint adj₁'.F₂ adj₂'.F₂ := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hw' := Finset.mem_sdiff.mp (adj₂'.hF₂_sub hw2)
        have hwF12 : w ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_right _ hw1
        rcases Finset.mem_union.mp hwF12 with ha | hb
        · exact hw'.2 (by simp [U', ha])
        · exact hw'.2 (by simp [U', hb])
      have hF12_disj_Anew : Disjoint adj₁'.F₂ A_new := by
        rw [Finset.disjoint_left]; intro w hwF hwA
        simp only [A_new, Finset.mem_union] at hwA
        rcases hwA with (hA1 | hA2) | hQ
        · exact Finset.disjoint_left.mp adj₁'.hdisj₂A hwF hA1
        · have hw' := Finset.mem_sdiff.mp (adj₂'.hA_sub hA2)
          have hwF12 : w ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_right _ hwF
          rcases Finset.mem_union.mp hwF12 with ha | hb
          · exact hw'.2 (by simp [U', ha])
          · exact hw'.2 (by simp [U', hb])
        · exact Finset.disjoint_left.mp hQ_disj_F12 hQ hwF
      have hF22_disj_Anew : Disjoint adj₂'.F₂ A_new := by
        rw [Finset.disjoint_left]; intro w hwF hwA
        simp only [A_new, Finset.mem_union] at hwA
        rcases hwA with (hA1 | hA2) | hQ
        · exact (Finset.mem_sdiff.mp (adj₂'.hF₂_sub hwF)).2 (by simp [U', hA1'_eq ▸ hA1])
        · exact Finset.disjoint_left.mp adj₂'.hdisj₂A hwF hA2
        · exact Finset.disjoint_left.mp hQ_disj_F22 hQ hwF
      exact ⟨{
        v₁ := adj₁'.v₂, F₁ := adj₁'.F₂, v₂ := adj₂'.v₂, F₂ := adj₂'.F₂, A := A_new
        hF₁_sub := adj₁'.hF₂_sub, hF₂_sub := hF22_exp.1, hA_sub := hA_new_sub
        hdisj₁₂ := hF12_disj_F22, hdisj₁A := hF12_disj_Anew, hdisj₂A := hF22_disj_Anew
        hexp₁ := adj₁'.hexp₂, hexp₂ := hF22_exp, hA_card := hA_new_card
        baseLen := adj₁'.baseLen + Q.length + adj₂'.baseLen
        hpaths := by
          intro i hi
          let i₁ : ℕ := min i r'
          let i₂ : ℕ := i - i₁
          have hi₁ : i₁ ≤ r' := Nat.min_le_right i r'
          have hi₂ : i₂ ≤ 1 := by dsimp [i₁, i₂]; omega
          have hi_sum : i₁ + i₂ = i := by dsimp [i₁, i₂]; omega
          obtain ⟨P₁_raw, hP1p, hP1len, hP1sup⟩ := adj₁'.hpaths i₁ hi₁
          obtain ⟨P₂, hP2p, hP2len, hP2sup⟩ := adj₂'.hpaths i₂ hi₂
          let P₁ := P₁_raw.reverse
          have hQP2 : (Q.append P₂).IsPath := by
            apply isPath_append_of_inter_eq_mid Q P₂ hQp hP2p
            intro w hwQ hwP2
            have hw2 := hP2sup w hwP2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw2
            rcases hw2 with hwA2 | (rfl | rfl)
            · exact absurd hwA2 (Finset.disjoint_left.mp hQ_disj_A2 (List.mem_toFinset.mpr hwQ))
            · rfl
            · exact absurd adj₂'.hexp₂.2.1 (Finset.disjoint_left.mp hQ_disj_F22 (List.mem_toFinset.mpr hwQ))
          have hP1QP2 : (P₁.append (Q.append P₂)).IsPath := by
            apply isPath_append_of_inter_eq_mid P₁ (Q.append P₂) hP1p.reverse hQP2
            intro w hwP1 hwQP2
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwP1
            have hw1 := hP1sup w hwP1
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw1
            rw [SimpleGraph.Walk.mem_support_append_iff] at hwQP2
            rcases hwQP2 with hwQ | hwP2
            · rcases hw1 with hwA1 | (rfl | rfl)
              · exact absurd hwA1 (Finset.disjoint_left.mp hQ_disj_A1 (List.mem_toFinset.mpr hwQ))
              · rfl
              · exact absurd adj₁'.hexp₂.2.1 (Finset.disjoint_left.mp hQ_disj_F12 (List.mem_toFinset.mpr hwQ))
            · exfalso
              have hw1_U' : w ∈ U' := by
                rcases hw1 with hwA1 | (rfl | rfl)
                · simp [U', hA1'_eq ▸ hwA1]
                · have hF : adj₁'.v₁ ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_left _ adj₁'.hexp₁.2.1
                  rcases Finset.mem_union.mp hF with ha | hb
                  · simp [U', ha]
                  · simp [U', hb]
                · have hF : adj₁'.v₂ ∈ adj₁.F₁ ∪ adj₁.F₂ := by rw [← hF12'_eq]; exact Finset.mem_union_right _ adj₁'.hexp₂.2.1
                  rcases Finset.mem_union.mp hF with ha | hb
                  · simp [U', ha]
                  · simp [U', hb]
              have hw2 := hP2sup w hwP2
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw2
              rcases hw2 with hwA2 | (rfl | rfl)
              · exact (Finset.mem_sdiff.mp (adj₂'.hA_sub hwA2)).2 hw1_U'
              · exact (Finset.mem_sdiff.mp (adj₂'.hF₁_sub adj₂'.hexp₁.2.1)).2 hw1_U'
              · exact (Finset.mem_sdiff.mp (adj₂'.hF₂_sub adj₂'.hexp₂.2.1)).2 hw1_U'
          refine ⟨P₁.append (Q.append P₂), hP1QP2, ?_, ?_⟩
          · simp only [P₁, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hP1len, hP2len]
            omega
          · intro w hw
            rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw
            simp only [A_new, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
            rcases hw with hw1 | (hwQ | hw2)
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
              have h1 := hP1sup w hw1
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with hA1 | (rfl | rfl)
              · exact Or.inl (Or.inl (Or.inl hA1))
              · exact Or.inl (Or.inr (SimpleGraph.Walk.start_mem_support Q))
              · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr hwQ)
            · have h2 := hP2sup w hw2
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with hA2 | (rfl | rfl)
              · exact Or.inl (Or.inl (Or.inr hA2))
              · exact Or.inl (Or.inr (SimpleGraph.Walk.end_mem_support Q))
              · exact Or.inr (Or.inr rfl)
      }⟩

set_option maxHeartbeats 1600000 in
/-- Lemma 4.5 of Liu–Montgomery (2023) (`lem-finalconnect`):
Connecting two disjoint `(D, m)`-expansions `F₁, F₂ ⊆ S \ U` by a path of exact prescribed length
`ℓ ∈ [(log n)^7, n / (log n)^12]` matching the bipartition parity. -/
theorem lem_finalconnect (ε₂ : ℝ) (k : ℕ) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 5) (hk : 10 ≤ k) :
    let ε₁ : ℝ := 1 / 1220
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S U F₁ F₂ : Finset V) (col : V → Bool)
      (d : ℝ) (D ℓ : ℕ) (v₁ v₂ : V),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d ≤ (degIn G S v : ℝ)) →
      ¬ HasKSubdivision G S (Nat.floor (d / 2)) →
      U ⊆ S →
      (Real.log (S.card : ℝ)) ^ 10 ≤ (D : ℝ) →
      (D : ℝ) ≤ (Real.log (S.card : ℝ)) ^ k →
      (U.card : ℝ) ≤ (D : ℝ) / (4 * (Real.log (S.card : ℝ)) ^ 3) →
      let m : ℕ := Nat.floor (1000 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)
      IsExpansion G (S \ U) F₁ v₁ D m →
      IsExpansion G (S \ U) F₂ v₂ D m →
      Disjoint F₁ F₂ →
      (Real.log (S.card : ℝ)) ^ 7 ≤ (ℓ : ℝ) →
      (ℓ : ℝ) ≤ (S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 12 →
      ((col v₁ = col v₂) ↔ Even ℓ) →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = ℓ ∧ ∀ w ∈ p.support, w ∈ S \ U := by
  classical
  intro ε₁
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; norm_num
  have hε₁_lt : ε₁ < 1 := by dsimp [ε₁]; norm_num
  have hε₂_lt1 : ε₂ < 1 := by linarith only [hε₂_lt]
  obtain ⟨d_adj, _, hadj_lem⟩ := lem_adj_to_adj_path (V := V) ε₂ (k + 4) hε₂ hε₂_lt (by omega)
  obtain ⟨d_lc4, _, hlc4⟩ := longconnect4 (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt1
  have hev : ∀ᶠ x : ℝ in atTop,
      max d_adj d_lc4 ≤ x ∧
      1000 / ε₁ + 1000 ≤ Real.log x ∧
      300 * (1000 / ε₁ * (Real.log x) ^ 3) ^ 2 + 100 * (1000 / ε₁ * (Real.log x) ^ 3) + 10 ≤ (Real.log x) ^ 7 / 2 ∧
      (Real.log x) ^ k ≤ x / (Real.log x) ^ 10 := by
    have h1 : ∀ᶠ x : ℝ in atTop,
        300 * (1000 / ε₁ * (Real.log x) ^ 3) ^ 2 + 100 * (1000 / ε₁ * (Real.log x) ^ 3) + 10 ≤ (Real.log x) ^ 7 / 2 := by
      filter_upwards [eventually_log_ge (800 * (1000 / ε₁) ^ 2 + 200 * (1000 / ε₁) + 20)] with x hl
      have hl_ge2 : (2 : ℝ) ≤ Real.log x := by
        have : 0 ≤ 800 * (1000 / ε₁) ^ 2 + 200 * (1000 / ε₁) := by positivity
        linarith only [hl, this]
      have h36 : (Real.log x) ^ 3 ≤ (Real.log x) ^ 6 := pow_le_pow_right₀ (by linarith only [hl_ge2]) (by omega)
      have h16 : (1 : ℝ) ≤ (Real.log x) ^ 6 := one_le_pow₀ (by linarith only [hl_ge2])
      have h7 : (Real.log x) ^ 7 = Real.log x * (Real.log x) ^ 6 := by ring
      have hmul := mul_le_mul_of_nonneg_right hl (pow_nonneg (by linarith only [hl_ge2]) 6)
      have hsq : (1000 / ε₁ * (Real.log x) ^ 3) ^ 2 = (1000 / ε₁) ^ 2 * (Real.log x) ^ 6 := by ring
      rw [h7, hsq]
      have hnn1 : 0 ≤ 1000 / ε₁ := by positivity
      have hnn2 : 0 ≤ (1000 / ε₁) ^ 2 * (Real.log x) ^ 6 := by positivity
      nlinarith only [hmul, h36, h16, hnn1, hnn2]
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ x / (Real.log x) ^ 10 := by
      filter_upwards [eventually_mul_log_pow_le_rpow (k + 10) (a := 1) zero_lt_one 1, eventually_log_ge 2] with x hx hl
      rw [Real.rpow_one, one_mul, pow_add] at hx
      rw [le_div_iff₀ (pow_pos (by linarith only [hl]) 10)]
      exact hx
    filter_upwards [eventually_ge_atTop (max d_adj d_lc4),
      eventually_log_ge (1000 / ε₁ + 1000), h1, h2] with x a b c d'
    exact ⟨a, b, c, d'⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S U F₁ F₂ col d D ℓ v₁ v₂ hd_ge hd_le hcol hexp hmindeg hnotk2 hUS hD_lo hD_hi hU_le m
    hF₁ hF₂ hdisj12 hℓ_lo hℓ_hi hpar
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_al, _, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, hn_log, hn_m2, hn_Dk⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  have hd_adj : d_adj ≤ d := (le_max_left _ _).trans hd_al
  have hd_lc4 : d_lc4 ≤ d := (le_max_right _ _).trans hd_al
  set n : ℝ := (S.card : ℝ)
  have hd_pos : 0 < d := by linarith only [hd_ge, le_max_right d₀ 100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have : 0 < 1000 / ε₁ := by positivity
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge1000]
  have hD_ge1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (Real.log n) ^ 10 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    exact_mod_cast (this.trans hD_lo)
  have hm_ge100 : 100 ≤ m := by
    have hfl : 1000 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have ha : (1000 : ℝ) ≤ 1000 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    have : (100 : ℝ) ≤ (m : ℝ) := by nlinarith only [hfl, ha, hb]
    exact_mod_cast this
  -- Step 1: Build a (D_adj, m, 22 * m)-adjuster in S \ (U ∪ F₁ ∪ F₂), then trim F₃, F₄ to size D!
  set U_big : Finset V := U ∪ F₁ ∪ F₂
  have hUbig_sub : U_big ⊆ S := Finset.union_subset
    (Finset.union_subset hUS (hF₁.1.trans Finset.sdiff_subset)) (hF₂.1.trans Finset.sdiff_subset)
  set mulC : ℕ := Nat.ceil (10 * (Real.log n) ^ 3)
  set D_adj : ℕ := D * mulC
  have hmulC_ge : 10 * (Real.log n) ^ 3 ≤ (mulC : ℝ) := Nat.le_ceil _
  have hmulC_le : (mulC : ℝ) ≤ (Real.log n) ^ 4 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * (Real.log n) ^ 3)
    have h4 : (Real.log n) ^ 4 = Real.log n * (Real.log n) ^ 3 := by ring
    have h1 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    rw [h4]; nlinarith only [hlt, hlogn_ge1000, h1]
  have hmulC_ge1 : 1 ≤ mulC := by
    have h1 : (1 : ℝ) ≤ 10 * (Real.log n) ^ 3 := by
      have : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
      linarith only [this]
    exact_mod_cast (h1.trans hmulC_ge)
  have hD_le_Dadj : D ≤ D_adj := Nat.le_mul_of_pos_right D (by omega)
  have hDadj_lo : (Real.log n) ^ 10 ≤ (D_adj : ℝ) := hD_lo.trans (by exact_mod_cast hD_le_Dadj)
  have hDadj_hi : (D_adj : ℝ) ≤ (Real.log n) ^ (k + 4) := by
    dsimp [D_adj]; push_cast; rw [pow_add]
    exact mul_le_mul hD_hi hmulC_le (Nat.cast_nonneg _) (pow_nonneg hlogn_pos.le k)
  have hUbig_le : (U_big.card : ℝ) ≤ (D_adj : ℝ) / (2 * (Real.log n) ^ 3) := by
    have h1 : U_big.card ≤ U.card + F₁.card + F₂.card := by
      have a := Finset.card_union_le (U ∪ F₁) F₂
      have b := Finset.card_union_le U F₁
      dsimp [U_big]; omega
    rw [hF₁.2.2.1, hF₂.2.2.1] at h1
    have h1r : (U_big.card : ℝ) ≤ (U.card : ℝ) + 2 * (D : ℝ) := by
      exact_mod_cast (show U_big.card ≤ U.card + 2 * D by omega)
    have hU_le_D : (U.card : ℝ) ≤ (D : ℝ) := by
      have h1' : (1 : ℝ) ≤ 4 * (Real.log n) ^ 3 := by
        have : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
        linarith only [this]
      exact hU_le.trans (div_le_self (Nat.cast_nonneg D) h1')
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hmulC_ge (Nat.cast_nonneg D)
    dsimp [D_adj]; push_cast
    nlinarith only [h1r, hU_le_D, hmul, pow_pos hlogn_pos 3, Nat.cast_nonneg (α := ℝ) D]
  obtain ⟨adj_big⟩ :=
    hadj_lem G S U_big d D_adj (22 * m) hd_adj hd_le ⟨col, hcol⟩ hexp hmindeg hnotk2
      hUbig_sub hDadj_lo hDadj_hi hUbig_le (by omega) (show 22 * m ≤ 30 * m by omega)
  obtain ⟨F₃, hF3_sub, hF3_exp⟩ := prop_trimming G (S \ U_big) adj_big.F₁ adj_big.v₁ adj_big.hexp₁ hD_ge1 hD_le_Dadj
  obtain ⟨F₄, hF4_sub, hF4_exp⟩ := prop_trimming G (S \ U_big) adj_big.F₂ adj_big.v₂ adj_big.hexp₂ hD_ge1 hD_le_Dadj
  -- Bound adj_big.baseLen ≤ adj_big.A.card + 1 ≤ 220 * m^2 + 1!
  have hbase_le : adj_big.baseLen ≤ adj_big.A.card + 1 := by
    obtain ⟨p0, hp0_path, hp0_len, hp0_sup⟩ := adj_big.hpaths 0 (Nat.zero_le _)
    have hnd : p0.support.Nodup := hp0_path.support_nodup
    have h1 : p0.length + 1 = p0.support.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support]
    have h2 : p0.support.toFinset ⊆ adj_big.A ∪ {adj_big.v₁, adj_big.v₂} := fun w hw =>
      hp0_sup w (List.mem_toFinset.mp hw)
    have h3 : (adj_big.A ∪ {adj_big.v₁, adj_big.v₂}).card ≤ adj_big.A.card + 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_two) _)
    have h4 := Finset.card_le_card h2
    omega
  have hA_card_220 : adj_big.A.card ≤ 220 * m ^ 2 := by
    have := adj_big.hA_card; nlinarith only [this]
  have hℓ_big : 22 * m + adj_big.baseLen ≤ ℓ := by
    have h1 : ((22 * m + adj_big.baseLen : ℕ) : ℝ) ≤ 300 * (m : ℝ) ^ 2 + 100 * (m : ℝ) + 10 := by
      have : 22 * m + adj_big.baseLen ≤ 300 * m ^ 2 + 100 * m + 10 := by omega
      exact_mod_cast this
    have hfl : (m : ℝ) ≤ 1000 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hfl 2
    have h2 : ((22 * m + adj_big.baseLen : ℕ) : ℝ) ≤ (Real.log n) ^ 7 / 2 := by
      linarith only [h1, hfl, hsq, hn_m2]
    have h3 : (Real.log n) ^ 7 / 2 ≤ (ℓ : ℝ) := by linarith only [hℓ_lo, pow_nonneg hlogn_pos.le 7]
    exact_mod_cast (h2.trans h3)
  -- Step 2: Apply longconnect4 to A_forb := U ∪ adj_big.A and ![F₁, F₂, F₃, F₄] with target ℓbar!
  set ℓbar : ℕ := ℓ - 22 * m - adj_big.baseLen
  set A_forb : Finset V := U ∪ adj_big.A
  have hAforb_sub : A_forb ⊆ S := Finset.union_subset hUS (adj_big.hA_sub.trans Finset.sdiff_subset)
  have hAforb_card : (A_forb.card : ℝ) ≤ (D : ℝ) / (Real.log n) ^ 3 := by
    have h1 : A_forb.card ≤ U.card + adj_big.A.card := Finset.card_union_le _ _
    have h1r : (A_forb.card : ℝ) ≤ (U.card : ℝ) + 220 * (m : ℝ) ^ 2 := by
      exact_mod_cast (show A_forb.card ≤ U.card + 220 * m ^ 2 by omega)
    have hfl : (m : ℝ) ≤ 1000 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hfl 2
    have hm_nn : 0 ≤ 1000 / ε₁ * (Real.log n) ^ 3 := by positivity
    have h220 : 220 * (m : ℝ) ^ 2 ≤ (Real.log n) ^ 7 / 2 := by
      linarith only [hsq, hn_m2, hm_nn, sq_nonneg (m : ℝ)]
    have h2 : (Real.log n) ^ 7 / 2 = (Real.log n) ^ 10 / (2 * (Real.log n) ^ 3) := by
      field_simp [hlogn_pos.ne']
    have h3 := div_le_div_of_nonneg_right hD_lo (by positivity : (0 : ℝ) ≤ 2 * (Real.log n) ^ 3)
    have hsum : (D : ℝ) / (4 * (Real.log n) ^ 3) + (D : ℝ) / (2 * (Real.log n) ^ 3) ≤ (D : ℝ) / (Real.log n) ^ 3 := by
      have : 0 ≤ (D : ℝ) / (4 * (Real.log n) ^ 3) := by positivity
      linarith only [this, show (D : ℝ) / (4 * (Real.log n) ^ 3) + (D : ℝ) / (2 * (Real.log n) ^ 3) +
        (D : ℝ) / (4 * (Real.log n) ^ 3) = (D : ℝ) / (Real.log n) ^ 3 by ring]
    linarith only [h1r, hU_le, h220, h2, h3, hsum]
  let v_vec : Fin 4 → V := ![v₁, v₂, adj_big.v₁, adj_big.v₂]
  let F_vec : Fin 4 → Finset V := ![F₁, F₂, F₃, F₄]
  have hF_vec_exp : ∀ i : Fin 4, IsExpansion G (S \ A_forb) (F_vec i) (v_vec i) D m := by
    intro i; fin_cases i <;> dsimp [F_vec, v_vec]
    · refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hF₁.1 hw)).1, fun hwA => ?_⟩, hF₁.2.1, hF₁.2.2.1, hF₁.2.2.2⟩
      rcases Finset.mem_union.mp hwA with hU | hA
      · exact (Finset.mem_sdiff.mp (hF₁.1 hw)).2 hU
      · exact (Finset.mem_sdiff.mp (adj_big.hA_sub hA)).2 (by simp [U_big, hw])
    · refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hF₂.1 hw)).1, fun hwA => ?_⟩, hF₂.2.1, hF₂.2.2.1, hF₂.2.2.2⟩
      rcases Finset.mem_union.mp hwA with hU | hA
      · exact (Finset.mem_sdiff.mp (hF₂.1 hw)).2 hU
      · exact (Finset.mem_sdiff.mp (adj_big.hA_sub hA)).2 (by simp [U_big, hw])
    · refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hF3_exp.1 hw)).1, fun hwA => ?_⟩, hF3_exp.2.1, hF3_exp.2.2.1, hF3_exp.2.2.2⟩
      rcases Finset.mem_union.mp hwA with hU | hA
      · exact (Finset.mem_sdiff.mp (hF3_exp.1 hw)).2 (by simp [U_big, hU])
      · exact Finset.disjoint_left.mp adj_big.hdisj₁A (hF3_sub hw) hA
    · refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hF4_exp.1 hw)).1, fun hwA => ?_⟩, hF4_exp.2.1, hF4_exp.2.2.1, hF4_exp.2.2.2⟩
      rcases Finset.mem_union.mp hwA with hU | hA
      · exact (Finset.mem_sdiff.mp (hF4_exp.1 hw)).2 (by simp [U_big, hU])
      · exact Finset.disjoint_left.mp adj_big.hdisj₂A (hF4_sub hw) hA
  have hF_vec_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (F_vec i) (F_vec j) := by
    intro i j hij
    have h13 : Disjoint F₁ F₃ := by rw [Finset.disjoint_right]; intro w hw3 hw1; exact (Finset.mem_sdiff.mp (hF3_exp.1 hw3)).2 (by simp [U_big, hw1])
    have h14 : Disjoint F₁ F₄ := by rw [Finset.disjoint_right]; intro w hw4 hw1; exact (Finset.mem_sdiff.mp (hF4_exp.1 hw4)).2 (by simp [U_big, hw1])
    have h23 : Disjoint F₂ F₃ := by rw [Finset.disjoint_right]; intro w hw3 hw2; exact (Finset.mem_sdiff.mp (hF3_exp.1 hw3)).2 (by simp [U_big, hw2])
    have h24 : Disjoint F₂ F₄ := by rw [Finset.disjoint_right]; intro w hw4 hw2; exact (Finset.mem_sdiff.mp (hF4_exp.1 hw4)).2 (by simp [U_big, hw2])
    have h34 : Disjoint F₃ F₄ := adj_big.hdisj₁₂.mono hF3_sub hF4_sub
    fin_cases i <;> fin_cases j <;> dsimp [F_vec]
    all_goals first
      | exact absurd rfl hij
      | exact hdisj12 | exact hdisj12.symm
      | exact h13 | exact h13.symm | exact h14 | exact h14.symm
      | exact h23 | exact h23.symm | exact h24 | exact h24.symm
      | exact h34 | exact h34.symm
  have hm_lo : 100 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
    have hfl : 1000 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have ha : (900 : ℝ) ≤ 900 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    have heq : 100 / ε₁ * (Real.log n) ^ 3 + 900 / ε₁ * (Real.log n) ^ 3 = 1000 / ε₁ * (Real.log n) ^ 3 := by ring
    nlinarith only [hfl, ha, hb, heq]
  have hm_hi : (m : ℝ) ≤ 1000 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
  have hℓbar_le : (ℓbar : ℝ) ≤ n / (Real.log n) ^ 12 :=
    (Nat.cast_le.mpr (by dsimp [ℓbar]; omega : ℓbar ≤ ℓ)).trans hℓ_hi
  have hlc4_res := hlc4 G S A_forb d D m ℓbar v_vec F_vec hd_lc4 hd_le hexp hmindeg hAforb_sub
    hD_lo (hD_hi.trans hn_Dk) hm_lo hm_hi hℓbar_le hAforb_card hF_vec_exp hF_vec_disj
  -- Helper: finish once we have an oriented adjuster adj_o with P : v₁ → adj_o.v₁ and Q : v₂ → adj_o.v₂!
  have hfinish : ∀ (adj_o : IsAdjuster G (S \ U_big) D_adj m (22 * m))
      (P : G.Walk v₁ adj_o.v₁) (Q : G.Walk v₂ adj_o.v₂),
      adj_o.A = adj_big.A → adj_o.baseLen = adj_big.baseLen →
      P.IsPath → Q.IsPath → Disjoint P.support.toFinset Q.support.toFinset →
      (∀ w ∈ P.support, w ∈ S \ A_forb) → (∀ w ∈ Q.support, w ∈ S \ A_forb) →
      ℓbar ≤ P.length + Q.length → P.length + Q.length ≤ ℓbar + 22 * m →
      ∃ p : G.Walk v₁ v₂, p.IsPath ∧ p.length = ℓ ∧ ∀ w ∈ p.support, w ∈ S \ U := by
    intro adj_o P Q hAo_eq hbase_eq hPp hQp hPQ_disj hPsup hQsup hlo hhi
    have hdiff_le : ℓ - (P.length + Q.length + adj_o.baseLen) ≤ 22 * m := by dsimp [ℓbar] at hlo hhi; omega
    have hsum_le : P.length + Q.length + adj_o.baseLen ≤ ℓ := by dsimp [ℓbar] at hlo hhi; omega
    -- Parity via walk_parity_of_bipartite:
    obtain ⟨R0, _, hR0len, hR0sup⟩ := adj_o.hpaths 0 (Nat.zero_le _)
    have hR0_S : ∀ w ∈ R0.support, w ∈ S := fun w hw => by
      have hw' := hR0sup w hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with hA | (rfl | rfl)
      · exact (Finset.mem_sdiff.mp (adj_o.hA_sub hA)).1
      · exact (Finset.mem_sdiff.mp (adj_o.hF₁_sub adj_o.hexp₁.2.1)).1
      · exact (Finset.mem_sdiff.mp (adj_o.hF₂_sub adj_o.hexp₂.2.1)).1
    have hpP := walk_parity_of_bipartite hcol P (fun w hw => (Finset.mem_sdiff.mp (hPsup w hw)).1)
    have hpR := walk_parity_of_bipartite hcol R0 hR0_S
    have hpQ := walk_parity_of_bipartite hcol Q.reverse (fun w hw => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw; exact (Finset.mem_sdiff.mp (hQsup w hw)).1)
    rw [SimpleGraph.Walk.length_reverse] at hpQ
    rw [hR0len, Nat.mul_zero, add_zero] at hpR
    have heven_tot : Even (P.length + adj_o.baseLen + Q.length) ↔ Even ℓ := by
      rw [← hpar, Nat.even_add, Nat.even_add, ← hpP, ← hpR, ← hpQ]
      cases col v₁ <;> cases col v₂ <;> cases col adj_o.v₁ <;> cases col adj_o.v₂ <;> decide
    have heven_diff : Even (ℓ - (P.length + Q.length + adj_o.baseLen)) := by
      rcases (Nat.even_or_odd (P.length + Q.length + adj_o.baseLen)) with ⟨a, ha⟩ | ⟨a, ha⟩
      · have he1 : Even (P.length + adj_o.baseLen + Q.length) := ⟨a, by omega⟩
        rcases heven_tot.mp he1 with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      · have ho1 : ¬ Even (P.length + adj_o.baseLen + Q.length) := by
          rintro ⟨c, hc⟩; omega
        have ho2 : ¬ Even ℓ := fun h => ho1 (heven_tot.mpr h)
        rcases Nat.even_or_odd ℓ with h | ⟨b, hb⟩
        · exact absurd h ho2
        · exact ⟨b - a, by omega⟩
    rcases heven_diff with ⟨i, hi_eq⟩
    have hi_le : i ≤ 22 * m := by omega
    obtain ⟨R, hRp, hRlen, hRsup⟩ := adj_o.hpaths i hi_le
    have hRQ : (R.append Q.reverse).IsPath := by
      apply isPath_append_of_inter_eq_mid R Q.reverse hRp hQp.reverse
      intro w hwR hwQr
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQr
      have hw' := hRsup w hwR
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with hA | (rfl | rfl)
      · exact absurd (Finset.mem_union_right _ (hAo_eq ▸ hA)) (Finset.mem_sdiff.mp (hQsup w hwQr)).2
      · exact absurd (List.mem_toFinset.mpr hwQr) (Finset.disjoint_left.mp hPQ_disj
          (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support P)))
      · rfl
    have hPRQ : (P.append (R.append Q.reverse)).IsPath := by
      apply isPath_append_of_inter_eq_mid P (R.append Q.reverse) hPp hRQ
      intro w hwP hwRQ
      rw [SimpleGraph.Walk.mem_support_append_iff] at hwRQ
      rcases hwRQ with hwR | hwQr
      · have hw' := hRsup w hwR
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with hA | (rfl | rfl)
        · exact absurd (Finset.mem_union_right _ (hAo_eq ▸ hA)) (Finset.mem_sdiff.mp (hPsup w hwP)).2
        · rfl
        · exact absurd (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support Q))
            (Finset.disjoint_left.mp hPQ_disj (List.mem_toFinset.mpr hwP))
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQr
        exact absurd (List.mem_toFinset.mpr hwQr) (Finset.disjoint_left.mp hPQ_disj (List.mem_toFinset.mpr hwP))
    refine ⟨P.append (R.append Q.reverse), hPRQ, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hRlen]; omega
    · intro w hw
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hwP | (hwR | hwQr)
      · have hw' := Finset.mem_sdiff.mp (hPsup w hwP)
        exact Finset.mem_sdiff.mpr ⟨hw'.1, fun hU => hw'.2 (Finset.mem_union_left _ hU)⟩
      · have hw' := hRsup w hwR
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with hA | (rfl | rfl)
        · have h1 := Finset.mem_sdiff.mp (adj_o.hA_sub hA)
          exact Finset.mem_sdiff.mpr ⟨h1.1, fun hU => h1.2 (by simp [U_big, hU])⟩
        · have h1 := Finset.mem_sdiff.mp (adj_o.hF₁_sub adj_o.hexp₁.2.1)
          exact Finset.mem_sdiff.mpr ⟨h1.1, fun hU => h1.2 (by simp [U_big, hU])⟩
        · have h1 := Finset.mem_sdiff.mp (adj_o.hF₂_sub adj_o.hexp₂.2.1)
          exact Finset.mem_sdiff.mpr ⟨h1.1, fun hU => h1.2 (by simp [U_big, hU])⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQr
        have hw' := Finset.mem_sdiff.mp (hQsup w hwQr)
        exact Finset.mem_sdiff.mpr ⟨hw'.1, fun hU => hw'.2 (Finset.mem_union_left _ hU)⟩
  rcases hlc4_res with ⟨P, Q, hPp, hQp, hPQ, hPsup, hQsup, hlo, hhi⟩ | ⟨P, Q, hPp, hQp, hPQ, hPsup, hQsup, hlo, hhi⟩
  · exact hfinish adj_big P Q rfl rfl hPp hQp hPQ hPsup hQsup hlo hhi
  · exact hfinish (isAdjuster_swap adj_big) P Q rfl rfl hPp hQp hPQ hPsup hQsup hlo hhi

set_option maxHeartbeats 800000 in
/-- Theorem 2.7 of Liu–Montgomery (2023) (`mainthm`):
With `ε₁ = 1 / 1220`, for every `0 < ε₂ < 1 / 5`, there exists `d₀` such that for every
`n ≥ d ≥ d₀`, every `TK_{⌊d/2⌋}^{(2)}`-free `n`-vertex bipartite `(ε₁, ε₂ * d)`-expander
`G[S]` (with proper 2-coloring `col`) having `δ(G[S]) ≥ d`, every pair of distinct vertices
`x, y ∈ S`, and every `ℓ ∈ [⌈(log n)^7⌉, ⌊n / (log n)^12⌋]` with `(col x = col y) ↔ Even ℓ`,
there exists an `x, y`-path in `G[S]` of exact length `ℓ`. -/
theorem liu_montgomery_expander_paths (ε₂ : ℝ) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 5) :
    let ε₁ : ℝ := 1 / 1220
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S : Finset V) (col : V → Bool)
      (d : ℝ) (x y : V) (ℓ : ℕ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d ≤ (degIn G S v : ℝ)) →
      ¬ HasKSubdivision G S (Nat.floor (d / 2)) →
      x ∈ S → y ∈ S → x ≠ y →
      (Real.log (S.card : ℝ)) ^ 7 ≤ (ℓ : ℝ) →
      (ℓ : ℝ) ≤ (S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 12 →
      ((col x = col y) ↔ Even ℓ) →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = ℓ ∧ ∀ w ∈ p.support, w ∈ S := by
  classical
  intro ε₁
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; norm_num
  have hε₁_lt : ε₁ < 1 := by dsimp [ε₁]; norm_num
  have hε₂_lt1 : ε₂ < 1 := by linarith only [hε₂_lt]
  obtain ⟨d_exp, _, hexp_lem⟩ := lem_expansion (V := V) ε₁ ε₂ 2 3 hε₁ hε₁_lt hε₂ hε₂_lt1 (by omega) (by omega)
  obtain ⟨d_fc, _, hfc⟩ := lem_finalconnect (V := V) ε₂ 15 hε₂ hε₂_lt (by omega)
  have hev : ∀ᶠ z : ℝ in atTop,
      max d_exp d_fc ≤ z ∧
      1000 / ε₁ + 1000 ≤ Real.log z := by
    filter_upwards [eventually_ge_atTop (max d_exp d_fc), eventually_log_ge (1000 / ε₁ + 1000)] with z a b
    exact ⟨a, b⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S col d x y ℓ hd_ge hd_le hcol hexp hmindeg hnotk2 hxS hyS hxy hℓ_lo hℓ_hi hpar
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_ef, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, hn_log⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  have hd_exp : d_exp ≤ d := (le_max_left _ _).trans hd_ef
  have hd_fc : d_fc ≤ d := (le_max_right _ _).trans hd_ef
  set n : ℝ := (S.card : ℝ)
  have hd_100 : (100 : ℝ) ≤ d := (le_max_right d₀ 100).trans hd_ge
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have : 0 < 1000 / ε₁ := by positivity
    linarith only [hn_log, this]
  -- Pick an arbitrary shortest cycle in S (exists since δ(G[S]) ≥ d ≥ 100 ≥ 3)!
  have hS_ne : S.Nonempty := ⟨x, hxS⟩
  have hdeg3 : ∀ v ∈ S, 3 ≤ degIn G S v := fun v hv => by
    have : (3 : ℝ) ≤ (degIn G S v : ℝ) := by linarith only [hmindeg v hv, hd_100]
    exact_mod_cast this
  obtain ⟨v₀, _, c, hmin_c, _⟩ := exists_shortest_cycle_of_minDeg hS_ne (t := 3) le_rfl hdeg3
  set D : ℕ := Nat.ceil ((Real.log n) ^ 10)
  have hD_lo : (Real.log n) ^ 10 ≤ (D : ℝ) := Nat.le_ceil _
  have hD_hi : (D : ℝ) ≤ (Real.log n) ^ (5 * 3) := by
    have hlog_nn : (0 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
    have hlt := Nat.ceil_lt_add_one (pow_nonneg hlog_nn 10)
    have h1 : (1 : ℝ) ≤ (Real.log n) ^ 10 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    have h2 : (Real.log n) ^ 10 * 2 ≤ (Real.log n) ^ (5 * 3) := by
      have h15 : (Real.log n) ^ (5 * 3) = (Real.log n) ^ 10 * (Real.log n) ^ 5 := by ring
      have h5 : (2 : ℝ) ≤ (Real.log n) ^ 5 := by
        calc (2 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
          _ = (Real.log n) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log n) ^ 5 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
      rw [h15]; exact mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith only [hlt, h1, h2]
  have hD_ge1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (Real.log n) ^ 10 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    exact_mod_cast (this.trans hD_lo)
  let x_vec : Fin 2 → V := ![x, y]
  have hx_inj : Function.Injective x_vec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [x_vec] at hij
    · rfl
    · exact absurd hij hxy
    · exact absurd hij.symm hxy
    · rfl
  have hx_inS : ∀ i : Fin 2, x_vec i ∈ S := fun i => by fin_cases i <;> simp [x_vec, hxS, hyS]
  obtain ⟨F, hF_exp, hF_disjCX, hF_disj⟩ :=
    hexp_lem G S d v₀ c x_vec (fun _ _ => D) hd_exp hd_le hexp (fun v hv => by linarith only [hmindeg v hv])
      hmin_c hx_inj hx_inS (fun _ _ => ⟨hD_ge1, hD_hi⟩)
  set m : ℕ := Nat.floor (1000 / ε₁ * (Real.log n) ^ 3)
  have hrad_le : 5 * Nat.floor (40 / ε₁ * (Real.log n) ^ 3) ≤ m := by
    dsimp [m]
    apply Nat.le_floor
    have hfl : (Nat.floor (40 / ε₁ * (Real.log n) ^ 3) : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 :=
      Nat.floor_le (by positivity)
    push_cast
    have hnn : 0 ≤ 40 / ε₁ * (Real.log n) ^ 3 := by positivity
    linarith only [hfl, hnn]
  have hS_eq : S = S \ ∅ := by simp
  have hF0 : IsExpansion G (S \ ∅) (F 0 0) x D m := by
    rw [← hS_eq]; exact isExpansion_mono (hF_exp 0 0) Subset.rfl hrad_le
  have hF1 : IsExpansion G (S \ ∅) (F 1 0) y D m := by
    rw [← hS_eq]; exact isExpansion_mono (hF_exp 1 0) Subset.rfl hrad_le
  have hdisj01 : Disjoint (F 0 0) (F 1 0) := by
    rw [Finset.disjoint_left]; intro w hw0 hw1
    by_cases hwx : w = x
    · subst hwx
      exact Finset.disjoint_left.mp (hF_disjCX 1 0)
        (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr hxy⟩)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
    · by_cases hwy : w = y
      · subst hwy
        exact Finset.disjoint_left.mp (hF_disjCX 0 0)
          (Finset.mem_sdiff.mpr ⟨hw0, Finset.mem_singleton.not.mpr hwx⟩)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))
      · exact Finset.disjoint_left.mp (hF_disj 0 0 1 0 (by decide))
          (Finset.mem_sdiff.mpr ⟨hw0, Finset.mem_singleton.not.mpr hwx⟩)
          (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr hwy⟩)
  obtain ⟨p, hpp, hplen, hpsup⟩ :=
    hfc G S ∅ (F 0 0) (F 1 0) col d D ℓ x y hd_fc hd_le hcol hexp hmindeg hnotk2
      (Finset.empty_subset _) hD_lo hD_hi (by simp; positivity) hF0 hF1 hdisj01 hℓ_lo hℓ_hi hpar
  exact ⟨p, hpp, hplen, fun w hw => (Finset.mem_sdiff.mp (hpsup w hw)).1⟩

end ExpanderPathsSection

end Jsp0083
