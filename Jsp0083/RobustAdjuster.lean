import Jsp0083.TwinPath

/-!
# JSP-000083: Finding Simple Adjusters Robustly (Lemma 4.3)
(Liu–Montgomery 2023, Lemma 4.3)

Proves unconditionally:
- `lem_robust_adj`: with `ε₁ = 1 / 1220`, for every `0 < ε₂ < 1 / 5` and `k ≥ 1`, there exists
  `d₀` such that every `TK_{⌊d/2⌋}^{(2)}`-free bipartite `(ε₁, ε₂ * d)`-expander `G[S]` with
  `δ(G[S]) ≥ d ≥ d₀`, `m = ⌊(240 / ε₁) * (log |S|)^3⌋`, `1 ≤ D ≤ (log |S|)^k`, and
  `U ⊆ S` with `|U| ≤ 10 * D` contains a `(D, 2 * m, 1)`-adjuster in `G[S \ U]`.
-/

open Finset Function Filter

namespace Jsp0083

section RobustAdjusterHelpers

variable {V : Type*} [DecidableEq V]

/-- Deleting a subset `R` of size `≤ 1` from an `(ε₁, ε₂ * d)`-expander `G[H]` leaves a
`((5 / 6) * ε₁, ε₂ * d)`-expander `G[H \ R]` once `d` is large enough that
`6 ≤ (ε₁ * ε₂ * d) / (2 * (Real.log (15 / 2))^2)`. -/
lemma expander_sdiff_card_le_one {G : SimpleGraph V} {H R : Finset V} {ε₁ ε₂ d : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hd : 0 < d)
    (h6 : 6 ≤ (ε₁ * ε₂ * d) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2))
    (hexp : IsSublinearExpander G H ε₁ (ε₂ * d))
    (hR_card : R.card ≤ 1) :
    IsSublinearExpander G (H \ R) ((5 / 6 : ℝ) * ε₁) (ε₂ * d) := by
  intro X hX_sub hX_lo hX_hi
  have hX_H : X ⊆ H := hX_sub.trans Finset.sdiff_subset
  have hX_hi_H : (X.card : ℝ) ≤ (H.card : ℝ) / 2 := by
    have hle : ((H \ R).card : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    linarith only [hX_hi, hle]
  have hNH := hexp X hX_H hX_lo hX_hi_H
  have hsub : nbrSet G H X ⊆ nbrSet G (H \ R) X ∪ R := by
    intro v hv
    rw [Finset.mem_union]
    by_cases hvR : v ∈ R
    · exact Or.inr hvR
    · left
      rw [mem_nbrSet] at hv ⊢
      exact ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvR⟩, hv.2⟩
  have hcard_le : (nbrSet G H X).card ≤ (nbrSet G (H \ R) X).card + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (nbrSet G (H \ R) X) R
    omega
  have hcard_r : ((nbrSet G H X).card : ℝ) ≤ ((nbrSet G (H \ R) X).card : ℝ) + 1 := by
    exact_mod_cast hcard_le
  have ht_pos : 0 < ε₂ * d := mul_pos hε₂ hd
  have hrho_scale : rho (X.card : ℝ) ((5 / 6 : ℝ) * ε₁) (ε₂ * d) =
      (5 / 6 : ℝ) * rho (X.card : ℝ) ε₁ (ε₂ * d) := by
    dsimp [rho]; split_ifs <;> ring
  have hmono := mul_rho_mono hε₁ ht_pos le_rfl hX_lo
  have hbase : (ε₂ * d / 2) * rho (ε₂ * d / 2) ε₁ (ε₂ * d) =
      (ε₁ * ε₂ * d) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2) := by
    dsimp [rho]
    rw [if_neg (by linarith only [ht_pos])]
    have harg : 15 * (ε₂ * d / 2) / (ε₂ * d) = 15 / 2 := by field_simp [ht_pos.ne']
    rw [harg]; ring
  rw [hrho_scale]
  linarith only [hNH, hcard_r, hmono, hbase, h6]

/-- Removing a subset `W' ⊆ S'` of vertices of degree `≤ Δ` inside `S` removes at most
`|W'| * Δ` edges from `G[S \ U]`. -/
lemma edgesIn_sdiff_le_add_mul_maxDeg {G : SimpleGraph V} {S U W' : Finset V} {Δ : ℕ}
    (_hW'_sub : W' ⊆ S) (hmax : ∀ v ∈ W', degIn G S v ≤ Δ) :
    edgesIn G (S \ U) ≤ edgesIn G ((S \ U) \ W') + W'.card * Δ := by
  classical
  have hsum : ∑ v ∈ S \ U, degIn G (S \ U) v ≤
      (∑ v ∈ (S \ U) \ W', degIn G ((S \ U) \ W') v) + 2 * (W'.card * Δ) := by
    have hsplit : ∑ v ∈ S \ U, degIn G (S \ U) v =
        (∑ v ∈ (S \ U) \ W', degIn G (S \ U) v) + (∑ v ∈ (S \ U) ∩ W', degIn G (S \ U) v) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    rw [hsplit]
    have h1 : ∑ v ∈ (S \ U) \ W', degIn G (S \ U) v ≤
        (∑ v ∈ (S \ U) \ W', degIn G ((S \ U) \ W') v) +
        (∑ v ∈ (S \ U) \ W', (nbrIn G ((S \ U) ∩ W') v).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hcov : nbrIn G (S \ U) v ⊆ nbrIn G ((S \ U) \ W') v ∪ nbrIn G ((S \ U) ∩ W') v := by
        intro w hw
        rw [mem_nbrIn] at hw
        rw [Finset.mem_union, mem_nbrIn, mem_nbrIn]
        by_cases hwW : w ∈ W'
        · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hw.1, hwW⟩, hw.2⟩
        · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwW⟩, hw.2⟩
      exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hcross : ∑ v ∈ (S \ U) \ W', (nbrIn G ((S \ U) ∩ W') v).card ≤
        ∑ w ∈ (S \ U) ∩ W', degIn G (S \ U) w := by
      have hrew1 : ∑ v ∈ (S \ U) \ W', (nbrIn G ((S \ U) ∩ W') v).card =
          ∑ v ∈ (S \ U) \ W', ∑ w ∈ (S \ U) ∩ W', if G.Adj v w then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp [nbrIn]; rw [Finset.card_filter]
      rw [hrew1, Finset.sum_comm]
      refine Finset.sum_le_sum fun w _ => ?_
      have hrew2 : degIn G (S \ U) w = ∑ v ∈ S \ U, if G.Adj w v then 1 else 0 := by
        dsimp [degIn, nbrIn]; rw [Finset.card_filter]
      rw [hrew2]
      calc ∑ v ∈ (S \ U) \ W', (if G.Adj v w then 1 else 0)
          = ∑ v ∈ (S \ U) \ W', (if G.Adj w v then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by
              by_cases h : G.Adj v w
              · simp [h, h.symm]
              · simp [h, show ¬ G.Adj w v from fun h' => h h'.symm]
        _ ≤ ∑ v ∈ S \ U, (if G.Adj w v then 1 else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.zero_le _
    have hW_deg : ∑ w ∈ (S \ U) ∩ W', degIn G (S \ U) w ≤ W'.card * Δ := by
      calc ∑ w ∈ (S \ U) ∩ W', degIn G (S \ U) w
          ≤ ∑ w ∈ (S \ U) ∩ W', Δ := Finset.sum_le_sum fun w hw =>
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
              (hmax w (Finset.mem_inter.mp hw).2)
        _ = ((S \ U) ∩ W').card * Δ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ W'.card * Δ := Nat.mul_le_mul_right Δ (Finset.card_le_card Finset.inter_subset_right)
    omega
  have h2a := twice_edgesIn G (S \ U)
  have h2b := twice_edgesIn G ((S \ U) \ W')
  omega

/-- Shortest path minimization gives 4-limited contact: if `P` is a path of minimum length from
`F₁ ∪ F₂` to `T` in `G[S']` with start in `F₁`, and `C ⊆ P.support.toFinset`, then `F₂` has
4-limited contact with `C` in any subgraph `G[S'']` with `S'' ⊆ S'`. -/
lemma hasLimitedContact_four_of_shortest_path {G : SimpleGraph V} {S' S'' F₁ F₂ T C : Finset V}
    {u_start u_end : V} (P : G.Walk u_start u_end)
    (hS'' : S'' ⊆ S')
    (_hF2_sub : F₂ ⊆ S'')
    (hC_sub : C ⊆ P.support.toFinset)
    (hP_min : ∀ a ∈ F₁ ∪ F₂, ∀ b ∈ T, ∀ q : G.Walk a b,
      q.IsPath → (∀ w ∈ q.support, w ∈ S') → P.length ≤ q.length)
    (hu_end : u_end ∈ T)
    (hP_sup : ∀ w ∈ P.support, w ∈ S') :
    HasLimitedContact G S'' F₂ C 4 := by
  intro ℓ hℓ
  have hcard : (nbrSet G S'' (ball G (S'' \ C) F₂ (ℓ - 1)) ∩ C).card ≤ ℓ + 1 := by
    have hsub : nbrSet G S'' (ball G (S'' \ C) F₂ (ℓ - 1)) ∩ C ⊆
        nbrSet G S'' (ball G (S'' \ C) F₂ (ℓ - 1)) ∩ P.support.toFinset :=
      Finset.inter_subset_inter_left hC_sub
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_support_le_of_takeUntil_le P (nbrSet G S'' (ball G (S'' \ C) F₂ (ℓ - 1))) ℓ
    intro z hzP hzNbr
    rw [mem_nbrSet] at hzNbr
    rcases hzNbr with ⟨hzS'', _, u, hu_ball, hadj_uz⟩
    obtain ⟨a, ha, Q, _, hQlen, hQsup⟩ :=
      (mem_ball_iff_exists_path G (S'' \ C) F₂ (ℓ - 1) u).mp hu_ball
    have haF2 : a ∈ F₂ := (Finset.mem_inter.mp ha).1
    let Q_cand : G.Walk a u_end := ((Q.concat hadj_uz).append (P.dropUntil z hzP)).bypass
    have hQcand_sup : ∀ w ∈ Q_cand.support, w ∈ S' := fun w hw => by
      have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
      rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
      rcases hw' with h1 | h2
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at h1
        rcases h1 with hQ | rfl
        · exact hS'' (Finset.mem_sdiff.mp (hQsup w hQ)).1
        · exact hS'' hzS''
      · exact hP_sup w (SimpleGraph.Walk.support_dropUntil_subset_support P hzP h2)
    have hmin_le := hP_min a (Finset.mem_union_right _ haF2) u_end hu_end Q_cand
      (SimpleGraph.Walk.bypass_isPath _) hQcand_sup
    have hspec := SimpleGraph.Walk.take_spec P hzP
    have hsum : (P.takeUntil z hzP).length + (P.dropUntil z hzP).length = P.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hQcand_len : Q_cand.length ≤ Q.length + 1 + (P.dropUntil z hzP).length := by
      calc Q_cand.length ≤ ((Q.concat hadj_uz).append (P.dropUntil z hzP)).length :=
            SimpleGraph.Walk.length_bypass_le_length _
        _ = Q.length + 1 + (P.dropUntil z hzP).length := by simp
    omega
  omega

/-- Extending a `(1, m)`-expansion `F_base` with a path `P : v → x` and a disjoint set `N` of
neighbors of `x` yields an expansion of `v` of size `≥ |N|` and radius `P.length + 1`,
which can then be trimmed via `prop_trimming` to exact size `D`. -/
lemma isExpansion_path_plus_star {G : SimpleGraph V} {S N : Finset V} {v x : V}
    (P : G.Walk v x) (hP : P.IsPath) (hP_sup : ∀ w ∈ P.support, w ∈ S)
    (hN_sub : N ⊆ nbrIn G S x) :
    IsExpansion G S (P.support.toFinset ∪ N) v (P.support.toFinset ∪ N).card (P.length + 1) := by
  classical
  have hstar : IsExpansion G S (insert x N) x (insert x N).card 1 := by
    refine ⟨Finset.insert_subset (hP_sup x (SimpleGraph.Walk.end_mem_support P))
      (hN_sub.trans (Finset.filter_subset _ _)), Finset.mem_insert_self _ _, rfl, ?_⟩
    intro w hw
    rw [ball_succ, Finset.mem_union]
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwN
    · exact Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩)
    · right
      have hadj := (mem_nbrIn.mp (hN_sub hwN)).2
      refine mem_nbrSet.mpr ⟨Finset.mem_insert_of_mem hwN, ?_, x,
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩, hadj⟩
      simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
      rintro ⟨h, _⟩; exact hadj.ne' h
  have hpu := isExpansion_path_union P hP hP_sup hstar
  have heq : P.support.toFinset ∪ insert x N = P.support.toFinset ∪ N := by
    ext w; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (SimpleGraph.Walk.end_mem_support P)
      · exact Or.inr h
    · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
  rwa [heq] at hpu

/-- Cast the size and radius parameters of an adjuster without wrapping its vertex/set fields. -/
def isAdjuster_cast {G : SimpleGraph V} {S : Finset V} {D D' m m' k : ℕ}
    (hD : D = D') (hm : m = m') (adj : IsAdjuster G S D m k) : IsAdjuster G S D' m' k where
  v₁ := adj.v₁
  F₁ := adj.F₁
  v₂ := adj.v₂
  F₂ := adj.F₂
  A := adj.A
  hF₁_sub := adj.hF₁_sub
  hF₂_sub := adj.hF₂_sub
  hA_sub := adj.hA_sub
  hdisj₁₂ := adj.hdisj₁₂
  hdisj₁A := adj.hdisj₁A
  hdisj₂A := adj.hdisj₂A
  hexp₁ := hD ▸ hm ▸ adj.hexp₁
  hexp₂ := hD ▸ hm ▸ adj.hexp₂
  hA_card := hm ▸ adj.hA_card
  baseLen := adj.baseLen
  hpaths := adj.hpaths

/-- Swapping the two ends `(v₁, F₁)` and `(v₂, F₂)` of an adjuster preserves `IsAdjuster`. -/
def isAdjuster_swap {G : SimpleGraph V} {S : Finset V} {D m k : ℕ}
    (adj : IsAdjuster G S D m k) : IsAdjuster G S D m k where
  v₁ := adj.v₂
  F₁ := adj.F₂
  v₂ := adj.v₁
  F₂ := adj.F₁
  A := adj.A
  hF₁_sub := adj.hF₂_sub
  hF₂_sub := adj.hF₁_sub
  hA_sub := adj.hA_sub
  hdisj₁₂ := adj.hdisj₁₂.symm
  hdisj₁A := adj.hdisj₂A
  hdisj₂A := adj.hdisj₁A
  hexp₁ := adj.hexp₂
  hexp₂ := adj.hexp₁
  hA_card := adj.hA_card
  baseLen := adj.baseLen
  hpaths := fun i hi => by
    obtain ⟨p, hp, hlen, hsup⟩ := adj.hpaths i hi
    refine ⟨p.reverse, hp.reverse, by simp [hlen], fun w hw => ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    have hw' := hsup w hw
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
    tauto

/-- Monotonicity of `x ↦ x / (Real.log x)^10` on `[exp 20, ∞)`. -/
lemma div_log_pow_ten_mono {x y : ℝ} (hx : Real.exp 20 ≤ x) (hxy : x ≤ y) :
    x / (Real.log x) ^ 10 ≤ y / (Real.log y) ^ 10 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hlx : 20 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hly : 20 ≤ Real.log y := hlx.trans (Real.log_le_log hx_pos hxy)
  have hs_nn : 0 ≤ Real.log (y / x) := Real.log_nonneg ((one_le_div hx_pos).mpr hxy)
  set s' := Real.log (y / x)
  have hlogy : Real.log y = Real.log x + s' := by
    dsimp [s']; rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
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
  rw [Real.exp_log (div_pos hy_pos hx_pos)] at h10
  have hpow : (Real.log y / Real.log x) ^ 10 ≤ y / x :=
    (pow_le_pow_left₀ (by positivity) hratio 10).trans h10
  rw [div_pow, div_le_div_iff₀ (by positivity) hx_pos] at hpow
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end RobustAdjusterHelpers

section LemRobustAdj

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 6400000 in
/-- Lemma 4.3 of Liu–Montgomery (2023) (`lem-robust-adj`):
With `ε₁ = 1 / 1220`, for every `0 < ε₂ < 1 / 5` and `k ≥ 1`, there exists `d₀` such that for all
`n ≥ d ≥ d₀`, every `TK_{⌊d/2⌋}^{(2)}`-free `n`-vertex bipartite `(ε₁, ε₂ * d)`-expander `G[S]`
with `δ(G[S]) ≥ d`, `m = ⌊(240 / ε₁) * (log n)^3⌋`, `1 ≤ D ≤ (log n)^k`, and `U ⊆ S` with
`|U| ≤ 10 * D`, contains a `(D, 2 * m, 1)`-adjuster in `G[S \ U]`. -/
theorem lem_robust_adj (ε₂ : ℝ) (k : ℕ) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 5) (hk : 1 ≤ k) :
    let ε₁ : ℝ := 1 / 1220
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S U : Finset V) (d : ℝ) (D : ℕ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsBipartiteOn G S →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d ≤ (degIn G S v : ℝ)) →
      ¬ HasKSubdivision G S (Nat.floor (d / 2)) →
      U ⊆ S →
      1 ≤ D → (D : ℝ) ≤ (Real.log (S.card : ℝ)) ^ k →
      (U.card : ℝ) ≤ 10 * (D : ℝ) →
      let m : ℕ := Nat.floor (240 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)
      Nonempty (IsAdjuster G (S \ U) D (2 * m) 1) := by
  classical
  intro ε₁
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; norm_num
  have hε₁_lt : ε₁ < 1 := by dsimp [ε₁]; norm_num
  have hε₁_le : ε₁ ≤ 1 / (20 * (61 : ℝ)) := by dsimp [ε₁]; norm_num
  have hε₂_lt1 : ε₂ < 1 := by linarith only [hε₂_lt]
  have hε₂_lt_half : ε₂ < 1 / 2 := by linarith only [hε₂_lt]
  set ε₁' : ℝ := (5 / 6 : ℝ) * ε₁
  have hε₁' : 0 < ε₁' := by positivity
  have hε₁'_lt : ε₁' < 1 := by dsimp [ε₁', ε₁]; norm_num
  set k_nb : ℕ := max (k + 8) 10
  have hk_nb : 1 ≤ k_nb := by omega
  obtain ⟨d_twin1, _, htwin1⟩ := lem_twin_path (V := V) ε₁' ε₂ 10 hε₁' hε₁'_lt hε₂ hε₂_lt (by omega)
  obtain ⟨d_twin2, _, htwin2⟩ := lem_twin_path (V := V) ε₁ ε₂ 1 hε₁ hε₁_lt hε₂ hε₂_lt (by omega)
  obtain ⟨d_nb, _, hnb⟩ := lem_newbit_other (V := V) ε₁ ε₂ k_nb hε₁ hε₁_lt hε₂ hε₂_lt
  obtain ⟨d_egg, _, hegg⟩ := cl_egg (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt1
  obtain ⟨d_conn, _, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt1
  -- Choose M₀ large enough that M₀^2 ≥ max d_nb (exp 20) and ∀ x ≥ M₀, 20 * x + 2 ≤ x^2 / (log (x^2))^10!
  have hev_M0 : ∀ᶠ x : ℝ in atTop,
      max d_nb (Real.exp 20) ≤ x ^ 2 ∧
      20 * x + 2 ≤ x ^ 2 / (Real.log (x ^ 2)) ^ 10 ∧
      100 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 20 * x + 2 ≤ x ^ 2 / (Real.log (x ^ 2)) ^ 10 := by
      have hpow := eventually_mul_log_pow_le_rpow 10 (a := 1) zero_lt_one (22 * (2 : ℝ) ^ 10)
      filter_upwards [hpow, eventually_ge_atTop (10 : ℝ)] with x hx hx10
      have hx_pos : 0 < x := by linarith only [hx10]
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx10])
      have hlog2 : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      rw [hlog2, mul_pow, le_div_iff₀ (by positivity)]
      rw [Real.rpow_one] at hx
      have h20 : 20 * x + 2 ≤ 22 * x := by linarith only [hx10]
      have hmul := mul_le_mul_of_nonneg_left hx hx_pos.le
      have heq1 : (22 * x) * (2 ^ 10 * (Real.log x) ^ 10) = x * (22 * (2 : ℝ) ^ 10 * (Real.log x) ^ 10) := by ring
      have heq2 : x * x = x ^ 2 := by ring
      have hmul2 := mul_le_mul_of_nonneg_right h20 (by positivity : 0 ≤ (2 : ℝ) ^ 10 * (Real.log x) ^ 10)
      linarith only [hmul, heq1, heq2, hmul2]
    filter_upwards [eventually_ge_atTop (Real.sqrt (max d_nb (Real.exp 20)) + 1), h1,
      eventually_ge_atTop (100 : ℝ)] with x hx1 hx2 hx3
    refine ⟨?_, hx2, hx3⟩
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith only [hx1] : Real.sqrt (max d_nb (Real.exp 20)) ≤ x) 2
    rwa [Real.sq_sqrt (le_trans (Real.exp_pos 20).le (le_max_right _ _))] at hsq
  rw [eventually_atTop] at hev_M0
  obtain ⟨M₀_r, hM0_prop⟩ := hev_M0
  set M₀ : ℕ := Nat.ceil (max M₀_r 100)
  have hM0_ge_r : M₀_r ≤ (M₀ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hM0_ge100 : (100 : ℝ) ≤ (M₀ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  -- Now choose d₀ via Filter.Eventually!
  have hev : ∀ᶠ x : ℝ in atTop,
      64 * max (max d_twin1 d_twin2) 100 ≤ x ∧
      max d_nb (max d_egg d_conn) ≤ x ∧
      6 ≤ (ε₁ * ε₂ * (x / 64)) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2) ∧
      (M₀ : ℝ) + 1 ≤ 240 / ε₁ * (Real.log (x / 64)) ^ 3 ∧
      1000 / ε₁ + 1000 ≤ Real.log (x / 64) ∧
      10 * (Real.log x) ^ k + 100 * (Real.log x) ^ (2 * k) ≤ x / 2 ∧
      200 * (Real.log x) ^ (2 * k) + x ^ (1 / 4 : ℝ) * (3 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 + 10) ≤ x ^ (1 / 3 : ℝ) ∧
      Real.exp ((10 * (k + 5 : ℝ)) * (Real.log (Real.log x)) ^ 21) ≤ x ^ (1 / 6 : ℝ) ∧
      x ^ (1 / 2 : ℝ) * (Real.log x) ^ (k + 5) ≤ x ∧
      10 * (Real.log x) ^ k ≤ Real.exp ((Real.log (Real.log x)) ^ 2) ∧
      10 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 * (Real.log x) ^ k ≤ (Real.log x) ^ k_nb ∧
      10 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 * (Real.log x) ^ k ≤ x / 25 ∧
      (Real.log (Real.log x)) ^ 20 ≤ (Real.log x) ^ 3 / 100 ∧
      x ^ (1 / 8 : ℝ) + 1 ≤ x ^ (1 / 4 : ℝ) / 4 ∧
      (240 / ε₁ * (Real.log (x / 64)) ^ 3) ^ 2 ≤ (Real.log (x / 64)) ^ 50 := by
    have ha1 : ∀ᶠ x : ℝ in atTop, 6 ≤ (ε₁ * ε₂ * (x / 64)) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2) := by
      filter_upwards [eventually_ge_atTop (64 * 12 * (Real.log (15 / 2 : ℝ)) ^ 2 / (ε₁ * ε₂))] with x hx
      have hpos : 0 < 2 * (Real.log (15 / 2 : ℝ)) ^ 2 := by have := two_lt_log_fifteen_halves; positivity
      rw [le_div_iff₀ hpos]
      have hmul := (div_le_iff₀ (mul_pos hε₁ hε₂)).mp hx
      linarith only [hmul]
    have ha2 : ∀ᶠ x : ℝ in atTop,
        (M₀ : ℝ) + 1 ≤ 240 / ε₁ * (Real.log (x / 64)) ^ 3 ∧
        1000 / ε₁ + 1000 ≤ Real.log (x / 64) ∧
        (240 / ε₁ * (Real.log (x / 64)) ^ 3) ^ 2 ≤ (Real.log (x / 64)) ^ 50 := by
      have hdiv_top : Tendsto (fun x : ℝ => x / 64) atTop atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
      filter_upwards [hdiv_top.eventually (eventually_log_ge (max ((M₀ : ℝ) + 2) (1000 / ε₁ + 1000)))] with x hl
      have hl_M0 : (M₀ : ℝ) + 2 ≤ Real.log (x / 64) := (le_max_left _ _).trans hl
      have hl_1000 : 1000 / ε₁ + 1000 ≤ Real.log (x / 64) := (le_max_right _ _).trans hl
      have hl_ge2 : (2 : ℝ) ≤ Real.log (x / 64) := by
        have : 0 < 1000 / ε₁ := by positivity
        linarith only [hl_1000, this]
      refine ⟨?_, hl_1000, ?_⟩
      · have h1 : Real.log (x / 64) ≤ (Real.log (x / 64)) ^ 3 := by
          calc Real.log (x / 64) = (Real.log (x / 64)) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log (x / 64)) ^ 3 := pow_le_pow_right₀ (by linarith only [hl_ge2]) (by omega)
        have h240 : (1 : ℝ) ≤ 240 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
        have hnn : 0 ≤ (Real.log (x / 64)) ^ 3 := by positivity
        nlinarith only [hl_M0, h1, h240, hnn]
      · have h240 : 240 / ε₁ ≤ Real.log (x / 64) := by
          have : 240 / ε₁ ≤ 1000 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
          linarith only [hl_1000, this]
        have h1 : 240 / ε₁ * (Real.log (x / 64)) ^ 3 ≤ (Real.log (x / 64)) ^ 4 := by
          have heq : (Real.log (x / 64)) ^ 4 = Real.log (x / 64) * (Real.log (x / 64)) ^ 3 := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right h240 (by positivity)
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have h8 : ((Real.log (x / 64)) ^ 4) ^ 2 = (Real.log (x / 64)) ^ 8 := by ring
        have h50 : (Real.log (x / 64)) ^ 8 ≤ (Real.log (x / 64)) ^ 50 :=
          pow_le_pow_right₀ (by linarith only [hl_ge2]) (by omega)
        linarith only [h2, h8, h50]
    have ha3 : ∀ᶠ x : ℝ in atTop,
        10 * (Real.log x) ^ k + 100 * (Real.log x) ^ (2 * k) ≤ x / 2 ∧
        200 * (Real.log x) ^ (2 * k) + x ^ (1 / 4 : ℝ) * (3 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 + 10) ≤ x ^ (1 / 3 : ℝ) ∧
        x ^ (1 / 2 : ℝ) * (Real.log x) ^ (k + 5) ≤ x := by
      have h1 := eventually_mul_log_pow_le_rpow (2 * k) (a := 1) zero_lt_one 250
      have h2 := eventually_mul_log_pow_le_rpow (2 * k) (a := 1 / 3) (by norm_num) 400
      have h3 := eventually_mul_log_pow_le_rpow 6 (a := 1 / 12) (by norm_num) (2 * (3 * (240 / ε₁) ^ 2 + 10))
      have h4 := eventually_mul_log_pow_le_rpow (k + 5) (a := 1 / 2) (by norm_num) 1
      filter_upwards [h1, h2, h3, h4, eventually_log_ge 2, eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3 hx4 hl hx_ge1
      have hx_pos : 0 < x := by linarith only [hx_ge1]
      have hpow_k : (Real.log x) ^ k ≤ (Real.log x) ^ (2 * k) :=
        pow_le_pow_right₀ (by linarith only [hl]) (by omega)
      have h1_6 : (1 : ℝ) ≤ (Real.log x) ^ 6 := one_le_pow₀ (by linarith only [hl])
      have hnn2k : 0 ≤ (Real.log x) ^ (2 * k) := pow_nonneg (by linarith only [hl]) (2 * k)
      rw [Real.rpow_one] at hx1
      refine ⟨by linarith only [hx1, hpow_k, hnn2k], ?_, ?_⟩
      · have hpart1 : 200 * (Real.log x) ^ (2 * k) ≤ x ^ (1 / 3 : ℝ) / 2 := by linarith only [hx2]
        have hpart2 : 3 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 + 10 ≤ x ^ (1 / 12 : ℝ) / 2 := by
          have heq : 3 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 = 3 * (240 / ε₁) ^ 2 * (Real.log x) ^ 6 := by ring
          linarith only [hx3, heq, h1_6]
        have hmul := mul_le_mul_of_nonneg_left hpart2 (Real.rpow_nonneg hx_pos.le (1 / 4 : ℝ))
        have hadd : x ^ (1 / 4 : ℝ) * (x ^ (1 / 12 : ℝ) / 2) = x ^ (1 / 3 : ℝ) / 2 := by
          rw [mul_div_assoc', ← Real.rpow_add hx_pos]; norm_num
        linarith only [hpart1, hmul, hadd]
      · have hx4' : (Real.log x) ^ (k + 5) ≤ x ^ (1 / 2 : ℝ) := by rw [one_mul] at hx4; exact hx4
        have hmul := mul_le_mul_of_nonneg_left hx4' (Real.rpow_nonneg hx_pos.le (1 / 2 : ℝ))
        rw [← Real.rpow_add hx_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
        exact hmul
    have ha4 : ∀ᶠ x : ℝ in atTop,
        Real.exp ((10 * (k + 5 : ℝ)) * (Real.log (Real.log x)) ^ 21) ≤ x ^ (1 / 6 : ℝ) ∧
        10 * (Real.log x) ^ k ≤ Real.exp ((Real.log (Real.log x)) ^ 2) ∧
        (Real.log (Real.log x)) ^ 20 ≤ (Real.log x) ^ 3 / 100 := by
      have h1 := eventually_exp_log_log_pow_le_rpow 22 (a := 1 / 6) (by norm_num) 1
      have h2 := eventually_mul_log_pow_le_rpow 20 (a := 3) (by norm_num) 100
      filter_upwards [h1, Real.tendsto_log_atTop.eventually h2, eventually_log_ge 2,
        eventually_log_log_ge (max (10 * (k + 5 : ℝ)) (k + 10 : ℝ))] with x hx1 hx2 hl2 hll
      have hll_big : 10 * (k + 5 : ℝ) ≤ Real.log (Real.log x) := (le_max_left _ _).trans hll
      have hll_k : (k : ℝ) + 10 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hll
      have hll_pos : 0 < Real.log (Real.log x) := by linarith only [hll_k, Nat.cast_nonneg (α := ℝ) k]
      have hlogx_pos : 0 < Real.log x := by linarith only [hl2]
      refine ⟨?_, ?_, ?_⟩
      · have hpow : (10 * (k + 5 : ℝ)) * (Real.log (Real.log x)) ^ 21 ≤ (Real.log (Real.log x)) ^ 22 := by
          have heq : (Real.log (Real.log x)) ^ 22 = Real.log (Real.log x) * (Real.log (Real.log x)) ^ 21 := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hll_big (pow_nonneg hll_pos.le 21)
        exact (Real.exp_le_exp.mpr hpow).trans (by simpa using hx1)
      · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (pow_pos hlogx_pos k).ne',
          Real.log_pow]
        have hlog10 : Real.log 10 ≤ 4 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4' : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) h1' 4
          norm_num at h4'; linarith only [h4']
        nlinarith only [hll_k, hlog10, hll_pos]
      · rw [Real.rpow_ofNat] at hx2; linarith only [hx2]
    have ha5 : ∀ᶠ x : ℝ in atTop,
        10 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 * (Real.log x) ^ k ≤ (Real.log x) ^ k_nb ∧
        10 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 * (Real.log x) ^ k ≤ x / 25 ∧
        x ^ (1 / 8 : ℝ) + 1 ≤ x ^ (1 / 4 : ℝ) / 4 := by
      have h1 := eventually_mul_log_pow_le_rpow (k + 6) (a := 1) zero_lt_one (250 * (240 / ε₁) ^ 2)
      filter_upwards [h1, eventually_log_ge (10 * (240 / ε₁) ^ 2 + 2),
        eventually_ge_atTop ((8 : ℝ) ^ 8)] with x hx1 hl hx8
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx8
      have hl_ge2 : (2 : ℝ) ≤ Real.log x := by
        have : 0 ≤ 10 * (240 / ε₁) ^ 2 := by positivity
        linarith only [hl, this]
      have heq : 10 * (240 / ε₁ * (Real.log x) ^ 3) ^ 2 * (Real.log x) ^ k =
          10 * (240 / ε₁) ^ 2 * (Real.log x) ^ (k + 6) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [heq]
        have h1' : 10 * (240 / ε₁) ^ 2 * (Real.log x) ^ (k + 6) ≤ (Real.log x) ^ (k + 7) := by
          have hpow7 : (Real.log x) ^ (k + 7) = Real.log x * (Real.log x) ^ (k + 6) := by
            rw [show k + 7 = (k + 6) + 1 by omega, pow_succ']
          rw [hpow7]
          exact mul_le_mul_of_nonneg_right
            (by linarith only [hl] : 10 * (240 / ε₁) ^ 2 ≤ Real.log x)
            (pow_nonneg (by linarith only [hl_ge2]) (k + 6))
        have h2' : (Real.log x) ^ (k + 7) ≤ (Real.log x) ^ k_nb :=
          pow_le_pow_right₀ (by linarith only [hl_ge2]) (by dsimp [k_nb]; omega)
        exact h1'.trans h2'
      · rw [heq]; rw [Real.rpow_one] at hx1; linarith only [hx1]
      · have h8_le : (8 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hx8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.rpow_natCast (8 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at h
          norm_num at h; exact h
        have hsq : x ^ (1 / 4 : ℝ) = (x ^ (1 / 8 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        rw [hsq]; nlinarith only [h8_le]
    filter_upwards [eventually_ge_atTop (64 * max (max d_twin1 d_twin2) 100),
      eventually_ge_atTop (max d_nb (max d_egg d_conn)),
      ha1, ha2, ha3, ha4, ha5] with x a b c d' e f g
    exact ⟨a, b, c, d'.1, d'.2.1, e.1, e.2.1, f.1, e.2.2, f.2.1, g.1, g.2.1, f.2.2, g.2.2, d'.2.2⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S U d D hd_ge hd_le hbip hexp hmindeg hnotk2 hUS hD1 hD_le hU_le m
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_twin, hd_nb_egg_conn, hd_6, hd_M0, hd_log64, _, _, _, _, _, _, _, _, _, hd_50⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, _, _, _, hn_log64, hn_U_edges, hn_W13, hn_exp16, hn_W'Δ, hn_U_nb, hn_Z_nb, hn_Z_25, hn_l0_m, hn_18_14, _⟩ :=
    hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_100 : (100 : ℝ) ≤ d := (le_max_right d₀ 100).trans hd_ge
  have hd_pos : 0 < d := by linarith only [hd_100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hd_twin1 : d_twin1 ≤ d / 64 := by
    have := le_max_left d_twin1 d_twin2
    have := le_max_left (max d_twin1 d_twin2) 100
    linarith only [hd_twin, ‹d_twin1 ≤ max d_twin1 d_twin2›, ‹max d_twin1 d_twin2 ≤ max (max d_twin1 d_twin2) 100›]
  have hd_twin2 : d_twin2 ≤ d / 64 := by
    have := le_max_right d_twin1 d_twin2
    have := le_max_left (max d_twin1 d_twin2) 100
    linarith only [hd_twin, ‹d_twin2 ≤ max d_twin1 d_twin2›, ‹max d_twin1 d_twin2 ≤ max (max d_twin1 d_twin2) 100›]
  have hd_6400 : (100 : ℝ) ≤ d / 64 := by
    have := le_max_right (max d_twin1 d_twin2) 100
    linarith only [hd_twin, this]
  have hd_nb : d_nb ≤ d := (le_max_left _ _).trans hd_nb_egg_conn
  have hd_egg : d_egg ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd_nb_egg_conn
  have hd_conn : d_conn ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd_nb_egg_conn
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have h1 : Real.log (n / 64) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith only [hn_pos])
    have h2 : 0 < 1000 / ε₁ := by positivity
    linarith only [hn_log64, h1, h2]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge1000]
  have hlln_pos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith only [hlogn_ge1000])
  -- Suppose for contradiction that G[S \ U] contains no (D, 2 * m, 1)-adjuster!
  by_contra hno_adj
  -- Basic parameters:
  set Δ : ℕ := 200 * m * D
  set L : Finset V := S.filter (fun v => Δ ≤ degIn G S v)
  set S' : Finset V := S \ L
  set ℓ₀ : ℕ := Nat.floor ((Real.log (Real.log n)) ^ 20)
  set U₀ : Finset V := (S \ U).filter (fun v => d / 2 ≤ ((nbrIn G U v).card : ℝ))
  set U₁ : Finset V := U ∪ U₀
  have hmax_S' : ∀ v ∈ S', degIn G S v ≤ Δ := fun v hv => by
    by_contra hgt; push Not at hgt
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hgt.le⟩)
  have hmax_S'_in : ∀ v ∈ S', degIn G S' v ≤ Δ := fun v hv =>
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hmax_S' v hv)
  -- Bounds on m and ℓ₀:
  have hm_le : (m : ℝ) ≤ 240 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
  have hm_ge_log3 : (Real.log n) ^ 3 ≤ (m : ℝ) := by
    have hfl : 240 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h240 : (240 : ℝ) ≤ 240 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h1 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    nlinarith only [hfl, h240, h1]
  have hm_ge_200 : 200 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
    have hfl : 240 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h40 : (40 : ℝ) ≤ 40 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h1 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    have heq : 200 / ε₁ * (Real.log n) ^ 3 + 40 / ε₁ * (Real.log n) ^ 3 = 240 / ε₁ * (Real.log n) ^ 3 := by ring
    nlinarith only [hfl, h40, h1, heq]
  have hm_ge100 : 100 ≤ m := by
    have h1 : (100 : ℝ) ≤ (Real.log n) ^ 3 := by
      calc (100 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
        _ = (Real.log n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
    exact_mod_cast (h1.trans hm_ge_log3)
  have hℓ₀_le_m100 : (ℓ₀ : ℝ) ≤ (m : ℝ) / 100 := by
    have hfl : (ℓ₀ : ℝ) ≤ (Real.log (Real.log n)) ^ 20 := Nat.floor_le (pow_nonneg hlln_pos.le 20)
    linarith only [hfl, hn_l0_m, hm_ge_log3]
  have hℓ₀_le_nat : 10 * ℓ₀ ≤ m / 10 := by
    have h10 : 10 * (10 * ℓ₀) ≤ m := by
      exact_mod_cast (by push_cast; linarith only [hℓ₀_le_m100] : ((10 * (10 * ℓ₀) : ℕ) : ℝ) ≤ (m : ℝ))
    omega
  have hΔ1_le_log : ((Δ + 1 : ℕ) : ℝ) ≤ (Real.log n) ^ (k + 5) := by
    have h1 : Real.log (n / 64) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith only [hn_pos])
    have hlog_eps : 1000 / ε₁ ≤ Real.log n := by linarith only [hn_log64, h1]
    have h48 : 200 * (240 / ε₁) + 1 ≤ (Real.log n) ^ 2 := by
      have h1' : (49 : ℝ) * (1000 / ε₁) ≤ Real.log n * Real.log n :=
        mul_le_mul (by linarith only [hlogn_ge1000]) hlog_eps (by positivity) hlogn_pos.le
      have h2' : (1 : ℝ) ≤ 1000 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have hsq : Real.log n * Real.log n = (Real.log n) ^ 2 := by ring
      linarith only [h1', h2', hsq]
    have hΔ_r : (Δ : ℝ) ≤ 200 * (240 / ε₁) * (Real.log n) ^ (k + 3) := by
      have h1' : (m : ℝ) * (D : ℝ) ≤ (240 / ε₁ * (Real.log n) ^ 3) * (Real.log n) ^ k :=
        mul_le_mul hm_le hD_le (Nat.cast_nonneg D) (by positivity)
      have heq1 : ((Δ : ℕ) : ℝ) = 200 * ((m : ℝ) * (D : ℝ)) := by dsimp [Δ]; push_cast; ring
      have heq2 : 200 * ((240 / ε₁ * (Real.log n) ^ 3) * (Real.log n) ^ k) =
          200 * (240 / ε₁) * (Real.log n) ^ (k + 3) := by rw [pow_add]; ring
      linarith only [h1', heq1, heq2]
    have h1_le_pow : (1 : ℝ) ≤ (Real.log n) ^ (k + 3) := one_le_pow₀ (by linarith only [hlogn_ge1000])
    have hmul := mul_le_mul_of_nonneg_right h48 (pow_nonneg hlogn_pos.le (k + 3))
    have heq : (Real.log n) ^ 2 * (Real.log n) ^ (k + 3) = (Real.log n) ^ (k + 5) := by
      rw [← pow_add]; congr 1; omega
    push_cast
    linarith only [hΔ_r, h1_le_pow, hmul, heq]
  -- Step 1: Bound |U₀| < 100 * D^2 using prop_1subdivision, deduce edgesIn G (S \ U) ≥ n * d / 8!
  have hU₀_lt : U₀.card < 100 * D ^ 2 := by
    by_contra hge; push Not at hge
    have hU₀_sub : U₀ ⊆ S := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hdisj : Disjoint U₀ U := disjoint_sdiff_self_left.mono_left (Finset.filter_subset _ _)
    have hU₀_ne : U₀.Nonempty := Finset.card_pos.mp (by nlinarith only [hge, hD1])
    have hU_sq : U.card ^ 2 ≤ U₀.card := by
      have h1 : (U.card : ℝ) ^ 2 ≤ (10 * (D : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le 2
      have h2 : (U.card : ℝ) ^ 2 ≤ ((100 * D ^ 2 : ℕ) : ℝ) := by push_cast; linarith only [h1]
      have h3 : U.card ^ 2 ≤ 100 * D ^ 2 := by exact_mod_cast h2
      exact h3.trans hge
    have hdeg_U₀ : ∀ u ∈ U₀, Nat.floor (d / 2) ≤ (nbrIn G U u).card := fun u hu => by
      have h1 : (Nat.floor (d / 2) : ℝ) ≤ d / 2 := Nat.floor_le (by positivity)
      have h2 := (Finset.mem_filter.mp hu).2
      exact_mod_cast (h1.trans h2)
    exact hnotk2 (prop_1subdivision G S U₀ U (Nat.floor (d / 2)) hU₀_sub hUS hdisj hU₀_ne hU_sq hdeg_U₀)
  have hU₁_card : (U₁.card : ℝ) ≤ 200 * (D : ℝ) ^ 2 := by
    have h1 : U₁.card ≤ U.card + U₀.card := Finset.card_union_le U U₀
    have h1r : (U₁.card : ℝ) ≤ (U.card : ℝ) + (U₀.card : ℝ) := by exact_mod_cast h1
    have hU0r : (U₀.card : ℝ) ≤ 100 * (D : ℝ) ^ 2 := by exact_mod_cast hU₀_lt.le
    have hD_sq : (D : ℝ) ≤ (D : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      nlinarith only [this]
    linarith only [h1r, hU_le, hU0r, hD_sq]
  have hedges_SU : n * d / 8 ≤ (edgesIn G (S \ U) : ℝ) := by
    have hsum_ge : ∑ v ∈ (S \ U) \ U₀, (d / 2) ≤ ∑ v ∈ S \ U, (degIn G (S \ U) v : ℝ) := by
      have hsub : (S \ U) \ U₀ ⊆ S \ U := Finset.sdiff_subset
      calc ∑ v ∈ (S \ U) \ U₀, (d / 2)
          ≤ ∑ v ∈ (S \ U) \ U₀, (degIn G (S \ U) v : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvSU : v ∈ S \ U := (Finset.mem_sdiff.mp hv).1
            have hvS : v ∈ S := (Finset.mem_sdiff.mp hvSU).1
            have hv_notU0 : v ∉ U₀ := (Finset.mem_sdiff.mp hv).2
            have hlt : ((nbrIn G U v).card : ℝ) < d / 2 := by
              by_contra hge; push Not at hge
              exact hv_notU0 (Finset.mem_filter.mpr ⟨hvSU, hge⟩)
            have hcov : nbrIn G S v ⊆ nbrIn G (S \ U) v ∪ nbrIn G U v := by
              intro w hw; rw [mem_nbrIn] at hw; rw [Finset.mem_union, mem_nbrIn, mem_nbrIn]
              by_cases hwU : w ∈ U
              · exact Or.inr ⟨hwU, hw.2⟩
              · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwU⟩, hw.2⟩
            have hc : degIn G S v ≤ degIn G (S \ U) v + (nbrIn G U v).card :=
              (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
            have hcr : (degIn G S v : ℝ) ≤ (degIn G (S \ U) v : ℝ) + ((nbrIn G U v).card : ℝ) := by exact_mod_cast hc
            linarith only [hcr, hmindeg v hvS, hlt]
        _ ≤ ∑ v ∈ S \ U, (degIn G (S \ U) v : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
    have h2e : (2 : ℝ) * (edgesIn G (S \ U) : ℝ) = ∑ v ∈ S \ U, (degIn G (S \ U) v : ℝ) := by
      exact_mod_cast twice_edgesIn G (S \ U)
    have hrem : n / 2 ≤ (((S \ U) \ U₀).card : ℝ) := by
      have h1 : S.card ≤ ((S \ U) \ U₀).card + U.card + U₀.card := by
        have hcov : S ⊆ ((S \ U) \ U₀) ∪ U ∪ U₀ := by
          intro v hv; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        have a := Finset.card_le_card hcov
        have b := Finset.card_union_le (((S \ U) \ U₀) ∪ U) U₀
        have c := Finset.card_union_le ((S \ U) \ U₀) U
        omega
      have h1r : n ≤ (((S \ U) \ U₀).card : ℝ) + (U.card : ℝ) + (U₀.card : ℝ) := by dsimp [n]; exact_mod_cast h1
      have hU0r : (U₀.card : ℝ) ≤ 100 * (Real.log n) ^ (2 * k) := by
        have h2 : (D : ℝ) ^ 2 ≤ (Real.log n) ^ (2 * k) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
          rw [← pow_mul, mul_comm k 2] at this; exact this
        have h0 : (U₀.card : ℝ) ≤ 100 * (D : ℝ) ^ 2 := by exact_mod_cast hU₀_lt.le
        linarith only [h0, h2]
      have hUr : (U.card : ℝ) ≤ 10 * (Real.log n) ^ k := by linarith only [hU_le, hD_le]
      linarith only [h1r, hUr, hU0r, hn_U_edges]
    have hmul := mul_le_mul_of_nonneg_right hrem (by positivity : (0 : ℝ) ≤ d / 2)
    linarith only [hsum_ge, h2e, hmul]
  -- Step 2: Maximal collection of adjusters in G[S \ U] indexed by Fin s!
  let ValidColl (s : ℕ) : Prop :=
    ∃ (mA : Fin s → ℕ) (adj : ∀ i : Fin s, IsAdjuster G (S \ U) (mA i ^ 2) (mA i) 1),
      (∀ i : Fin s, M₀ ≤ mA i ∧ mA i ≤ m) ∧
      (∀ i : Fin s, (adj i).F₁ ∪ (adj i).F₂ ⊆ S') ∧
      (∀ i : Fin s, Disjoint (ball G S' ((adj i).F₁ ∪ (adj i).F₂) (10 * ℓ₀)) (U₁ \ L)) ∧
      (∀ i j : Fin s, i ≠ j →
        Disjoint (ball G S' ((adj i).F₁ ∪ (adj i).F₂) (5 * ℓ₀))
                 (ball G S' ((adj j).F₁ ∪ (adj j).F₂) (5 * ℓ₀)))
  have hValid0 : ValidColl 0 :=
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hValid_le_S : ∀ s, ValidColl s → s ≤ S.card := by
    intro s ⟨mA, adj, _, hsub, _, hdisj⟩
    let f : Fin s → V := fun i => (adj i).v₁
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hi : (adj i).v₁ ∈ ball G S' ((adj i).F₁ ∪ (adj i).F₂) (5 * ℓ₀) :=
        ball_mono_radius G S' _ (Nat.zero_le _)
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (adj i).hexp₁.2.1,
            hsub i (Finset.mem_union_left _ (adj i).hexp₁.2.1)⟩)
      have hj : (adj j).v₁ ∈ ball G S' ((adj j).F₁ ∪ (adj j).F₂) (5 * ℓ₀) :=
        ball_mono_radius G S' _ (Nat.zero_le _)
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (adj j).hexp₁.2.1,
            hsub j (Finset.mem_union_left _ (adj j).hexp₁.2.1)⟩)
      dsimp [f] at hij
      exact Finset.disjoint_left.mp (hdisj i j hne) hi (hij ▸ hj)
    have himg : Finset.univ.image f ⊆ S := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (Finset.mem_sdiff.mp (hsub i (Finset.mem_union_left _ (adj i).hexp₁.2.1))).1
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  let validSet := (Finset.range (S.card + 1)).filter ValidColl
  have hvs_ne : validSet.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hValid0⟩⟩
  obtain ⟨s_max, hs_mem, hs_max⟩ := Finset.exists_max_image validSet id hvs_ne
  obtain ⟨mA, adj, hmA_bnd, hadj_S', hadj_U1, hadj_disj⟩ := (Finset.mem_filter.mp hs_mem).2
  -- Claim ping: n^(1/4) ≤ s_max!
  have hping : n ^ (1 / 4 : ℝ) ≤ (s_max : ℝ) := by
    by_contra hlt; push Not at hlt
    set W : Finset V := (U₁ ∪ Finset.univ.biUnion (fun i : Fin s_max => (adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A)) \ L
    set W' : Finset V := ball G S' W (10 * ℓ₀)
    have hW_sub_S' : W ⊆ S' := by
      intro v hv
      rw [Finset.mem_sdiff] at hv ⊢
      refine ⟨?_, hv.2⟩
      rcases Finset.mem_union.mp hv.1 with hU1 | hbi
      · rcases Finset.mem_union.mp hU1 with hU | hU0
        · exact hUS hU
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hU0).1).1
      · rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hi⟩
        rcases Finset.mem_union.mp hi with h12 | hA
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_sdiff.mp ((adj i).hF₁_sub h1)).1
          · exact (Finset.mem_sdiff.mp ((adj i).hF₂_sub h2)).1
        · exact (Finset.mem_sdiff.mp ((adj i).hA_sub hA)).1
    have hW_card : (W.card : ℝ) ≤ n ^ (1 / 3 : ℝ) := by
      have hterm : ∀ i : Fin s_max, ((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A).card ≤ 2 * m ^ 2 + 10 * m := by
        intro i
        have h1 := Finset.card_union_le ((adj i).F₁ ∪ (adj i).F₂) (adj i).A
        have h2 := Finset.card_union_le (adj i).F₁ (adj i).F₂
        have hF1 : (adj i).F₁.card = mA i ^ 2 := (adj i).hexp₁.2.2.1
        have hF2 : (adj i).F₂.card = mA i ^ 2 := (adj i).hexp₂.2.2.1
        have hA : (adj i).A.card ≤ 10 * mA i * 1 := (adj i).hA_card
        have hmA_m : mA i ≤ m := (hmA_bnd i).2
        have hsq : mA i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmA_m 2
        omega
      have hbi : (Finset.univ.biUnion (fun i : Fin s_max => (adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A)).card ≤
          s_max * (2 * m ^ 2 + 10 * m) := by
        calc _ ≤ ∑ i : Fin s_max, ((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin s_max, (2 * m ^ 2 + 10 * m) := Finset.sum_le_sum fun i _ => hterm i
          _ = s_max * (2 * m ^ 2 + 10 * m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : W.card ≤ U₁.card + s_max * (2 * m ^ 2 + 10 * m) :=
        (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _))
      have h1r : (W.card : ℝ) ≤ (U₁.card : ℝ) + (s_max : ℝ) * (2 * (m : ℝ) ^ 2 + 10 * (m : ℝ)) := by exact_mod_cast h1
      have hU1_log : (U₁.card : ℝ) ≤ 200 * (Real.log n) ^ (2 * k) := by
        have h2 : (D : ℝ) ^ 2 ≤ (Real.log n) ^ (2 * k) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
          rw [← pow_mul, mul_comm k 2] at this; exact this
        linarith only [hU₁_card, h2]
      have h3m2 : 2 * (m : ℝ) ^ 2 + 10 * (m : ℝ) ≤ 3 * (240 / ε₁ * (Real.log n) ^ 3) ^ 2 + 10 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
        have h10 : 10 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 10 ≤ m by omega)
          nlinarith only [this]
        linarith only [hsq, h10]
      have hprod : (s_max : ℝ) * (2 * (m : ℝ) ^ 2 + 10 * (m : ℝ)) ≤
          n ^ (1 / 4 : ℝ) * (3 * (240 / ε₁ * (Real.log n) ^ 3) ^ 2 + 10) :=
        mul_le_mul hlt.le h3m2 (by positivity) (Real.rpow_nonneg hn_pos.le _)
      linarith only [h1r, hU1_log, hprod, hn_W13]
    have hW'_card : (W'.card : ℝ) ≤ n ^ (1 / 2 : ℝ) := by
      have h1 : W'.card ≤ W.card * (Δ + 1) ^ (10 * ℓ₀) := card_ball_le_pow_maxDeg hmax_S'_in (10 * ℓ₀)
      have h1r : (W'.card : ℝ) ≤ (W.card : ℝ) * (((Δ + 1 : ℕ) : ℝ) ^ (10 * ℓ₀)) := by exact_mod_cast h1
      have hpow_le : (((Δ + 1 : ℕ) : ℝ) ^ (10 * ℓ₀)) ≤ n ^ (1 / 6 : ℝ) := by
        have hlogΔ : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ ((k + 5 : ℕ) : ℝ) * Real.log (Real.log n) := by
          have := Real.log_le_log (by positivity) hΔ1_le_log
          rwa [Real.log_pow] at this
        have h10l0 : ((10 * ℓ₀ : ℕ) : ℝ) ≤ 10 * (Real.log (Real.log n)) ^ 20 := by
          have hfl : (ℓ₀ : ℝ) ≤ (Real.log (Real.log n)) ^ 20 := Nat.floor_le (pow_nonneg hlln_pos.le 20)
          push_cast; linarith only [hfl]
        have hexp_le : (((Δ + 1 : ℕ) : ℝ) ^ (10 * ℓ₀)) ≤
            Real.exp ((10 * (k + 5 : ℝ)) * (Real.log (Real.log n)) ^ 21) := by
          rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
          have hmul := mul_le_mul h10l0 hlogΔ
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Δ + 1 by omega))) (by positivity)
          have heq : (10 * (Real.log (Real.log n)) ^ 20) * (((k + 5 : ℕ) : ℝ) * Real.log (Real.log n)) =
              (10 * (k + 5 : ℝ)) * (Real.log (Real.log n)) ^ 21 := by push_cast; ring
          linarith only [hmul, heq]
        exact hexp_le.trans hn_exp16
      have hprod := mul_le_mul hW_card hpow_le (by positivity) (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num] at hprod
      exact h1r.trans hprod
    -- Remove W' from S \ U: still ≥ n * d / 16 edges, hence average degree ≥ d / 8 = 8 * (d / 64)!
    set S_rem : Finset V := (S \ U) \ W'
    have hW'_sub_S' : W' ⊆ S' := ball_subset_S G S' W (10 * ℓ₀)
    have hW'_sub_S : W' ⊆ S := hW'_sub_S'.trans Finset.sdiff_subset
    have hedges_rem : n * d / 16 ≤ (edgesIn G S_rem : ℝ) := by
      have h1 := edgesIn_sdiff_le_add_mul_maxDeg (U := U) hW'_sub_S (fun v hv => hmax_S' v (hW'_sub_S' hv))
      have h1r : (edgesIn G (S \ U) : ℝ) ≤ (edgesIn G S_rem : ℝ) + (W'.card : ℝ) * (Δ : ℝ) := by
        exact_mod_cast h1
      have hW'Δ : (W'.card : ℝ) * (Δ : ℝ) ≤ n * d / 16 := by
        have hΔ_le : (Δ : ℝ) ≤ (Real.log n) ^ (k + 5) := by
          have : (Δ : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ Δ)
          exact this.trans hΔ1_le_log
        have hmul := mul_le_mul hW'_card hΔ_le (Nat.cast_nonneg Δ) (Real.rpow_nonneg hn_pos.le _)
        have hnd : n ≤ n * d / 16 := by nlinarith only [hn_pos, hd_100]
        linarith only [hmul, hn_W'Δ, hnd]
      linarith only [hedges_SU, h1r, hW'Δ]
    have hSrem_ne : S_rem.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : edgesIn G S_rem = 0 := by rw [hempty]; simp [edgesIn]
      rw [h0] at hedges_rem; push_cast at hedges_rem
      nlinarith only [hedges_rem, hn_pos, hd_pos]
    set dbar : ℝ := d / 64
    have hdbar_pos : 0 < dbar := by dsimp [dbar]; positivity
    have havg_rem : 8 * dbar ≤ avgDegIn G S_rem := by
      rw [avgDegIn_eq_two_edges_div G S_rem hSrem_ne]
      have hSrem_le : (S_rem.card : ℝ) ≤ n :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset))
      have hSrem_pos : (0 : ℝ) < (S_rem.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSrem_ne)
      rw [le_div_iff₀ hSrem_pos]
      have h1 : 8 * dbar * (S_rem.card : ℝ) ≤ 8 * dbar * n :=
        mul_le_mul_of_nonneg_left hSrem_le (by positivity)
      have h2 : 8 * dbar * n = n * d / 8 := by dsimp [dbar]; ring
      linarith only [h1, h2, hedges_rem]
    -- Apply exists_sublinear_expander_subgraph to G[S_rem]!
    have havg_pos : 0 < avgDegIn G S_rem := lt_of_lt_of_le (by positivity) havg_rem
    set ε₂_sub : ℝ := ε₂ * dbar / avgDegIn G S_rem
    have hε₂_sub_pos : 0 < ε₂_sub := by positivity
    have hε₂_sub_lt : ε₂_sub < 1 / 2 := by
      dsimp [ε₂_sub]; rw [div_lt_iff₀ havg_pos]; nlinarith only [havg_rem, hε₂_lt_half, hdbar_pos]
    obtain ⟨H, hH_sub, hH_ne, hexp_H_raw, hH_avg, hH_min⟩ :=
      exists_sublinear_expander_subgraph G S_rem (C := 61) (by norm_num) hε₁ hε₁_le hε₂_sub_pos hε₂_sub_lt havg_pos
    have hparam : ε₂_sub * avgDegIn G S_rem = ε₂ * dbar := div_mul_cancel₀ _ havg_pos.ne'
    rw [hparam] at hexp_H_raw
    have hH_mindeg : ∀ v ∈ H, dbar ≤ (degIn G H v : ℝ) := fun v hv => by
      have h1 : (1 / 2 : ℝ) ≤ 1 - 61 * ε₁ := by dsimp [ε₁]; norm_num
      have h2 : 4 * dbar ≤ avgDegIn G H := by
        have h1_nn : (0 : ℝ) ≤ 1 - 61 * ε₁ := by dsimp [ε₁]; norm_num
        have hm := mul_le_mul h1 havg_rem (by positivity) h1_nn
        calc 4 * dbar = (1 / 2 : ℝ) * (8 * dbar) := by ring
          _ ≤ (1 - 61 * ε₁) * avgDegIn G S_rem := hm
          _ ≤ avgDegIn G H := hH_avg
      linarith only [hH_min v hv, h2]
    have hH_sub_SU : H ⊆ S \ U := hH_sub.trans Finset.sdiff_subset
    have hH_sub_S : H ⊆ S := hH_sub_SU.trans Finset.sdiff_subset
    have hH_bip : IsBipartiteOn G H := isBipartiteOn_mono hbip hH_sub_S
    have hH_disj_W' : Disjoint H W' := disjoint_sdiff_self_left.mono_left hH_sub
    -- Find a shortest cycle c in H!
    have hH_deg3 : ∀ v ∈ H, 3 ≤ degIn G H v := fun v hv => by
      have := hH_mindeg v hv
      have h3 : (3 : ℝ) ≤ (degIn G H v : ℝ) := by linarith only [this, hd_6400]
      exact_mod_cast h3
    obtain ⟨v₀_H, _, c_H, hmin_cH, _⟩ := exists_shortest_cycle_of_minDeg hH_ne (t := 3) le_rfl hH_deg3
    set C_H : Finset V := c_H.support.toFinset
    have hCH_card : (C_H.card : ℝ) ≤ 2 * Real.log (H.card : ℝ) := by
      have hsub : C_H ⊆ (Finset.range c_H.length).image c_H.getVert := by
        intro w hw
        obtain ⟨idx, hidx, rfl⟩ := (mem_cycle_support_iff hmin_cH.1).mp (List.mem_toFinset.mp hw)
        exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩
      have h1 : C_H.card ≤ c_H.length := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      exact (Nat.cast_le.mpr h1).trans (shortest_cycle_length_le_two_log hd_6400
        (fun v hv => by linarith only [hH_mindeg v hv]) hmin_cH)
    have hH_card_ge : dbar ≤ (H.card : ℝ) := by
      obtain ⟨v, hv⟩ := hH_ne
      have h1 : degIn G H v ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
      exact (hH_mindeg v hv).trans (by exact_mod_cast h1)
    have hH_card_le : (H.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hH_sub_S)
    -- Split into Case I: |((H \ C_H) ∩ L)| ≤ 1 vs Case II: |((H \ C_H) ∩ L)| ≥ 2!
    by_cases hcase1 : ((H \ C_H) ∩ L).card ≤ 1
    · -- Case I: Delete R := (H \ C_H) ∩ L (size ≤ 1) from H!
      set R : Finset V := (H \ C_H) ∩ L
      set H' : Finset V := H \ R
      have hH'_sub_H : H' ⊆ H := Finset.sdiff_subset
      have hH'_exp : IsSublinearExpander G H' ε₁' (ε₂ * dbar) :=
        expander_sdiff_card_le_one hε₁ hε₂ hdbar_pos hd_6 hexp_H_raw hcase1
      have hH'_bip : IsBipartiteOn G H' := isBipartiteOn_mono hH_bip hH'_sub_H
      have hH'_mindeg : ∀ v ∈ H', dbar - 1 ≤ (degIn G H' v : ℝ) := fun v hv => by
        have hvH : v ∈ H := (Finset.mem_sdiff.mp hv).1
        have hcov : nbrIn G H v ⊆ nbrIn G H' v ∪ R := by
          intro w hw; rw [mem_nbrIn] at hw; rw [Finset.mem_union, mem_nbrIn]
          by_cases hwR : w ∈ R
          · exact Or.inr hwR
          · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwR⟩, hw.2⟩
        have hc : degIn G H v ≤ degIn G H' v + 1 := by
          have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          dsimp [degIn]; omega
        have hcr : (degIn G H v : ℝ) ≤ (degIn G H' v : ℝ) + 1 := by exact_mod_cast hc
        linarith only [hcr, hH_mindeg v hvH]
      have hCH_sub_H' : ∀ w ∈ c_H.support, w ∈ H' := fun w hw =>
        Finset.mem_sdiff.mpr ⟨hmin_cH.2.1 w hw, fun hR => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hR).1).2 (List.mem_toFinset.mpr hw)⟩
      have hmin_cH' : IsShortestCycleIn G H' v₀_H c_H :=
        ⟨hmin_cH.1, hCH_sub_H', fun u c' hc' hsup' => hmin_cH.2.2 u c' hc' (fun w hw => hH'_sub_H (hsup' w hw))⟩
      have hH'_card_ge : dbar ≤ (H'.card : ℝ) := by
        have hv0 : v₀_H ∈ H' := hCH_sub_H' v₀_H (SimpleGraph.Walk.start_mem_support c_H)
        have h1 : degIn G H' v₀_H + 1 ≤ H'.card := by
          have hsub : insert v₀_H (nbrIn G H' v₀_H) ⊆ H' :=
            Finset.insert_subset hv0 (Finset.filter_subset _ _)
          have hnot : v₀_H ∉ nbrIn G H' v₀_H := fun h => G.ne_of_adj (mem_nbrIn.mp h).2 rfl
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at this
          dsimp [degIn]; omega
        have h1r : (degIn G H' v₀_H : ℝ) + 1 ≤ (H'.card : ℝ) := by exact_mod_cast h1
        linarith only [h1r, hH'_mindeg v₀_H hv0]
      have hH'_card_le : (H'.card : ℝ) ≤ n := (Nat.cast_le.mpr (Finset.card_le_card hH'_sub_H)).trans hH_card_le
      have hlogH'_ge : Real.log dbar ≤ Real.log (H'.card : ℝ) := Real.log_le_log hdbar_pos hH'_card_ge
      have hlogH'_le : Real.log (H'.card : ℝ) ≤ Real.log n := Real.log_le_log (lt_of_lt_of_le hdbar_pos hH'_card_ge) hH'_card_le
      have hlogH'_pos : 0 < Real.log (H'.card : ℝ) := by
        have : 0 < 1000 / ε₁ := by positivity
        linarith only [hd_log64, hlogH'_ge, this]
      -- Pick two distinct vertices x₁, x₂ ∈ H' \ C_H!
      have hH'sdiff_ge2 : 2 ≤ (H' \ C_H).card := by
        have h1 : H'.card ≤ (H' \ C_H).card + C_H.card := by
          have := Finset.card_sdiff_add_card_inter H' C_H
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H') (s₂ := C_H))
          omega
        have h1r : (H'.card : ℝ) ≤ ((H' \ C_H).card : ℝ) + (C_H.card : ℝ) := by exact_mod_cast h1
        have h2log : 2 * Real.log (H.card : ℝ) ≤ (H'.card : ℝ) / 2 := by
          have hlog_le : Real.log (H.card : ℝ) ≤ (H.card : ℝ) / 16 + 3 := by
            have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le hdbar_pos hH_card_ge
            have := Real.log_le_sub_one_of_pos (show 0 < (H.card : ℝ) / 16 by positivity)
            rw [Real.log_div hH_pos.ne' (by norm_num)] at this
            have hlog16 : Real.log 16 ≤ 4 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have h1' : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have h4' : (2 : ℝ) ^ 4 ≤ Real.exp 4 := by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
                exact pow_le_pow_left₀ (by norm_num) h1' 4
              norm_num at h4'; linarith only [h4']
            linarith only [this, hlog16]
          have hH'_H : (H.card : ℝ) ≤ (H'.card : ℝ) + 1 := by
            have : H.card ≤ H'.card + 1 := by
              have := Finset.card_sdiff_add_card_inter H R
              have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H) (s₂ := R))
              dsimp [H']; omega
            exact_mod_cast this
          linarith only [hlog_le, hH'_H, hH'_card_ge, hd_6400]
        have h2r : (2 : ℝ) ≤ ((H' \ C_H).card : ℝ) := by linarith only [h1r, hCH_card, h2log, hH'_card_ge, hd_6400]
        exact_mod_cast h2r
      obtain ⟨P2, hP2_sub, hP2_card⟩ := Finset.exists_subset_card_eq hH'sdiff_ge2
      obtain ⟨x₁, x₂, hx₁₂, hP2_eq⟩ := Finset.card_eq_two.mp hP2_card
      have hx₁_mem : x₁ ∈ H' \ C_H := hP2_sub (hP2_eq ▸ Finset.mem_insert_self x₁ {x₂})
      have hx₂_mem : x₂ ∈ H' \ C_H := hP2_sub (hP2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
      set mH' : ℕ := Nat.floor (200 / ε₁' * (Real.log (H'.card : ℝ)) ^ 3)
      have h200_eq : 200 / ε₁' = 240 / ε₁ := by dsimp [ε₁']; field_simp [hε₁.ne']; norm_num
      have hmH'_M0 : M₀ ≤ mH' := by
        have h1 : (M₀ : ℝ) ≤ 240 / ε₁ * (Real.log (H'.card : ℝ)) ^ 3 := by
          have hpow := pow_le_pow_left₀ (by linarith only [hd_log64, show 0 < 1000 / ε₁ by positivity]) hlogH'_ge 3
          have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 240 / ε₁)
          linarith only [hd_M0, hmul]
        rw [← h200_eq] at h1
        exact Nat.le_floor h1
      have hmH'_le_m : mH' ≤ m := by
        dsimp [mH', m]; rw [h200_eq]
        exact Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogH'_pos.le hlogH'_le 3) (by positivity))
      have hmH'2_le : ((mH' ^ 2 : ℕ) : ℝ) ≤ (Real.log (H'.card : ℝ)) ^ (5 * 10) := by
        have hfl : (mH' : ℝ) ≤ 240 / ε₁ * (Real.log (H'.card : ℝ)) ^ 3 := by
          dsimp [mH']; rw [h200_eq]; exact Nat.floor_le (by positivity)
        have h240 : 240 / ε₁ ≤ Real.log (H'.card : ℝ) := by
          have h1 : 240 / ε₁ ≤ 1000 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
          linarith only [hd_log64, hlogH'_ge, h1]
        have hlog4 : (mH' : ℝ) ≤ (Real.log (H'.card : ℝ)) ^ 4 := by
          have hmul := mul_le_mul_of_nonneg_right h240 (pow_nonneg hlogH'_pos.le 3)
          have heq : Real.log (H'.card : ℝ) * (Real.log (H'.card : ℝ)) ^ 3 = (Real.log (H'.card : ℝ)) ^ 4 := by ring
          linarith only [hfl, hmul, heq]
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg mH') hlog4 2
        have h8 : ((Real.log (H'.card : ℝ)) ^ 4) ^ 2 = (Real.log (H'.card : ℝ)) ^ 8 := by ring
        have h50 : (Real.log (H'.card : ℝ)) ^ 8 ≤ (Real.log (H'.card : ℝ)) ^ (5 * 10) :=
          pow_le_pow_right₀ (by linarith only [hd_log64, hlogH'_ge, show 0 < 1000 / ε₁ by positivity]) (by omega)
        push_cast; exact hsq.trans (h8.le.trans h50)
      have hmH'2_ge1 : 1 ≤ mH' ^ 2 := by
        have hM0_1 : 1 ≤ M₀ := by exact_mod_cast (by linarith only [hM0_ge100] : (1 : ℝ) ≤ (M₀ : ℝ))
        nlinarith only [hmH'_M0, hM0_1]
      obtain ⟨adj_new, _, _, hCH_sub_A⟩ :=
        htwin1 G H' dbar v₀_H c_H x₁ x₂ (mH' ^ 2) hd_twin1 hH'_card_ge hH'_bip hH'_exp hH'_mindeg hmin_cH'
          (Finset.mem_sdiff.mp hx₁_mem).1 (Finset.mem_sdiff.mp hx₂_mem).1 hx₁₂
          (Finset.mem_sdiff.mp hx₁_mem).2 (Finset.mem_sdiff.mp hx₂_mem).2 hmH'2_ge1 hmH'2_le
      -- Lift adj_new into S \ U and show it extends ValidColl s_max to s_max + 1!
      let adj_lift : IsAdjuster G (S \ U) (mH' ^ 2) mH' 1 :=
        isAdjuster_mono adj_new (hH'_sub_H.trans hH_sub_SU) le_rfl
      have hF12_sub_S' : adj_lift.F₁ ∪ adj_lift.F₂ ⊆ S' := by
        intro v hv
        have hvH' : v ∈ H' := by
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact adj_new.hF₁_sub h1
          · exact adj_new.hF₂_sub h2
        have hv_notA : v ∉ adj_new.A := by
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact Finset.disjoint_left.mp adj_new.hdisj₁A h1
          · exact Finset.disjoint_left.mp adj_new.hdisj₂A h2
        have hv_notCH : v ∉ C_H := fun hC => hv_notA (hCH_sub_A hC)
        have hv_notL : v ∉ L := fun hL =>
          (Finset.mem_sdiff.mp hvH').2 (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvH').1, hv_notCH⟩, hL⟩)
        exact Finset.mem_sdiff.mpr ⟨hH_sub_S (hH'_sub_H hvH'), hv_notL⟩
      have hF12_disj_W' : Disjoint (adj_lift.F₁ ∪ adj_lift.F₂) W' :=
        hH_disj_W'.mono_left (Finset.union_subset (adj_new.hF₁_sub.trans hH'_sub_H) (adj_new.hF₂_sub.trans hH'_sub_H))
      have hnew_U1 : Disjoint (ball G S' (adj_lift.F₁ ∪ adj_lift.F₂) (10 * ℓ₀)) (U₁ \ L) := by
        rw [Finset.disjoint_left]
        intro z hz1 hzU1
        obtain ⟨a, ha, p, hp, hplen, hpsup⟩ := (mem_ball_iff_exists_path G S' (adj_lift.F₁ ∪ adj_lift.F₂) (10 * ℓ₀) z).mp hz1
        have hzW : z ∈ W := Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hzU1).1, (Finset.mem_sdiff.mp hzU1).2⟩
        have haW' : a ∈ W' := by
          rw [mem_ball_iff_exists_path]
          exact ⟨z, Finset.mem_inter.mpr ⟨hzW, hW_sub_S' hzW⟩, p.reverse, hp.reverse, by simp [hplen],
            fun y hy => hpsup y (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy)⟩
        exact Finset.disjoint_left.mp hF12_disj_W' (Finset.mem_inter.mp ha).1 haW'
      have hnew_disj : ∀ i : Fin s_max,
          Disjoint (ball G S' (adj_lift.F₁ ∪ adj_lift.F₂) (5 * ℓ₀))
                   (ball G S' ((adj i).F₁ ∪ (adj i).F₂) (5 * ℓ₀)) := by
        intro i
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨a1, ha1, p1, _, hlen1, hsup1⟩ := (mem_ball_iff_exists_path G S' _ (5 * ℓ₀) z).mp hz1
        obtain ⟨a2, ha2, p2, _, hlen2, hsup2⟩ := (mem_ball_iff_exists_path G S' _ (5 * ℓ₀) z).mp hz2
        have ha2_W : a2 ∈ W := by
          have ha2_S' : a2 ∈ S' := (Finset.mem_inter.mp ha2).2
          have ha2_F : a2 ∈ (adj i).F₁ ∪ (adj i).F₂ := (Finset.mem_inter.mp ha2).1
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ ha2_F⟩),
             (Finset.mem_sdiff.mp ha2_S').2⟩
        let q := (p2.append p1.reverse).bypass
        have ha1_W' : a1 ∈ W' := by
          rw [mem_ball_iff_exists_path]
          refine ⟨a2, Finset.mem_inter.mpr ⟨ha2_W, hW_sub_S' ha2_W⟩, q, SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
          · calc q.length ≤ (p2.append p1.reverse).length := SimpleGraph.Walk.length_bypass_le_length _
              _ = p2.length + p1.length := by simp
              _ ≤ 5 * ℓ₀ + 5 * ℓ₀ := Nat.add_le_add hlen2 hlen1
              _ = 10 * ℓ₀ := by omega
          · intro y hy
            have hy' := SimpleGraph.Walk.support_bypass_subset_support _ hy
            rw [SimpleGraph.Walk.mem_support_append_iff] at hy'
            rcases hy' with h1 | h2
            · exact hsup2 y h1
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact hsup1 y h2
        exact Finset.disjoint_left.mp hF12_disj_W' (Finset.mem_inter.mp ha1).1 ha1_W'
      -- Build ValidColl (s_max + 1)!
      let mA' : Fin (s_max + 1) → ℕ := Fin.snoc mA mH'
      let adj' : ∀ i : Fin (s_max + 1), IsAdjuster G (S \ U) (mA' i ^ 2) (mA' i) 1 := fun i =>
        Fin.lastCases
          (isAdjuster_cast (by simp [mA']) (by simp [mA']) adj_lift)
          (fun j => isAdjuster_cast (by simp [mA']) (by simp [mA']) (adj j))
          i
      have hValid_succ : ValidColl (s_max + 1) := by
        refine ⟨mA', adj', ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [mA', Fin.snoc_last]; exact ⟨hmH'_M0, hmH'_le_m⟩
          · intro j; simp only [mA', Fin.snoc_castSucc]; exact hmA_bnd j
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [adj', Fin.lastCases_last, isAdjuster_cast]; exact hF12_sub_S'
          · intro j; simp only [adj', Fin.lastCases_castSucc, isAdjuster_cast]; exact hadj_S' j
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [adj', Fin.lastCases_last, isAdjuster_cast]; exact hnew_U1
          · intro j; simp only [adj', Fin.lastCases_castSucc, isAdjuster_cast]; exact hadj_U1 j
        · intro i₁ i₂
          refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
          · intro hne; exact absurd rfl hne
          · intro j₂ _; simp only [adj', Fin.lastCases_last, Fin.lastCases_castSucc, isAdjuster_cast]; exact hnew_disj j₂
          · intro j₁ _; simp only [adj', Fin.lastCases_last, Fin.lastCases_castSucc, isAdjuster_cast]; exact (hnew_disj j₁).symm
          · intro j₂ j₁ hne; simp only [adj', Fin.lastCases_castSucc, isAdjuster_cast]; exact hadj_disj j₁ j₂ (fun h => hne (by rw [h]))
      have hs1_le : s_max + 1 ≤ S.card := hValid_le_S (s_max + 1) hValid_succ
      have hmem_vs : s_max + 1 ∈ validSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hValid_succ⟩
      have hle := hs_max (s_max + 1) hmem_vs
      simp only [id] at hle; omega
    · -- Case II: 2 ≤ |((H \ C_H) ∩ L)|! Pick x₁, x₂ ∈ (H \ C_H) ∩ L and build a (D, 2*m, 1)-adjuster directly!
      push Not at hcase1
      obtain ⟨P2, hP2_sub, hP2_card⟩ := Finset.exists_subset_card_eq hcase1
      obtain ⟨x₁, x₂, hx₁₂, hP2_eq⟩ := Finset.card_eq_two.mp hP2_card
      have hx₁_mem : x₁ ∈ (H \ C_H) ∩ L := hP2_sub (hP2_eq ▸ Finset.mem_insert_self x₁ {x₂})
      have hx₂_mem : x₂ ∈ (H \ C_H) ∩ L := hP2_sub (hP2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
      have h1_le_log5 : (1 : ℝ) ≤ (Real.log (H.card : ℝ)) ^ (5 * 1) :=
        one_le_pow₀ (by
          have : Real.log dbar ≤ Real.log (H.card : ℝ) := Real.log_le_log hdbar_pos hH_card_ge
          have : 0 < 1000 / ε₁ := by positivity
          linarith only [hd_log64, this, ‹Real.log dbar ≤ Real.log (H.card : ℝ)›])
      obtain ⟨adj_1, hv1_eq, hv2_eq, _⟩ :=
        htwin2 G H dbar v₀_H c_H x₁ x₂ 1 hd_twin2 hH_card_ge hH_bip hexp_H_raw
          (fun v hv => by linarith only [hH_mindeg v hv]) hmin_cH
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₁_mem).1).1
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₂_mem).1).1
          hx₁₂
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₁_mem).1).2
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₂_mem).1).2 le_rfl (by simpa using h1_le_log5)
      let mH : ℕ := Nat.floor (200 / ε₁ * (Real.log (H.card : ℝ)) ^ 3)
      have hmH_le_m : mH ≤ m := by
        dsimp [mH, m]
        apply Nat.floor_mono
        have hlog_le : Real.log (H.card : ℝ) ≤ Real.log n :=
          Real.log_le_log (lt_of_lt_of_le hdbar_pos hH_card_ge) hH_card_le
        have hlogH_pos : 0 < Real.log (H.card : ℝ) := by
          have : Real.log dbar ≤ Real.log (H.card : ℝ) := Real.log_le_log hdbar_pos hH_card_ge
          have : 0 < 1000 / ε₁ := by positivity
          linarith only [hd_log64, this, ‹Real.log dbar ≤ Real.log (H.card : ℝ)›]
        have hpow := pow_le_pow_left₀ hlogH_pos.le hlog_le 3
        have h200 : 200 / ε₁ ≤ 240 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
        exact mul_le_mul h200 hpow (by positivity) (by positivity)
      have hA_card_10m : adj_1.A.card ≤ 10 * m := by
        have := adj_1.hA_card; dsimp [mH] at hmH_le_m; omega
      have hx₁_deg : Δ ≤ degIn G S x₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁_mem).2).2
      have hx₂_deg : Δ ≤ degIn G S x₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂_mem).2).2
      have hU_nat : U.card ≤ 10 * D := by exact_mod_cast hU_le
      set Avail₁ : Finset V := nbrIn G S x₁ \ (U ∪ adj_1.A ∪ {x₁, x₂})
      have hAv1 : D - 1 ≤ Avail₁.card := by
        have h1 : degIn G S x₁ ≤ Avail₁.card + U.card + adj_1.A.card + 2 := by
          have hsub : nbrIn G S x₁ ⊆ Avail₁ ∪ U ∪ adj_1.A ∪ {x₁, x₂} := by
            intro z hz; simp only [Avail₁, Finset.mem_union, Finset.mem_sdiff]; tauto
          have a := Finset.card_le_card hsub
          have b := Finset.card_union_le (Avail₁ ∪ U ∪ adj_1.A) {x₁, x₂}
          have c := Finset.card_union_le (Avail₁ ∪ U) adj_1.A
          have d' := Finset.card_union_le Avail₁ U
          have e := Finset.card_le_two (a := x₁) (b := x₂)
          dsimp [degIn]; omega
        have hDsub : D - 1 ≤ D := Nat.sub_le D 1
        dsimp [Δ] at hx₁_deg; nlinarith only [hx₁_deg, h1, hU_nat, hA_card_10m, hm_ge100, hD1, hDsub]
      obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hAv1
      set Avail₂ : Finset V := nbrIn G S x₂ \ (U ∪ adj_1.A ∪ {x₁, x₂} ∪ X₁)
      have hAv2 : D - 1 ≤ Avail₂.card := by
        have h1 : degIn G S x₂ ≤ Avail₂.card + U.card + adj_1.A.card + 2 + X₁.card := by
          have hsub : nbrIn G S x₂ ⊆ Avail₂ ∪ U ∪ adj_1.A ∪ {x₁, x₂} ∪ X₁ := by
            intro z hz; simp only [Avail₂, Finset.mem_union, Finset.mem_sdiff]; tauto
          have a := Finset.card_le_card hsub
          have b := Finset.card_union_le (Avail₂ ∪ U ∪ adj_1.A ∪ {x₁, x₂}) X₁
          have c := Finset.card_union_le (Avail₂ ∪ U ∪ adj_1.A) {x₁, x₂}
          have d' := Finset.card_union_le (Avail₂ ∪ U) adj_1.A
          have e := Finset.card_union_le Avail₂ U
          have f := Finset.card_le_two (a := x₁) (b := x₂)
          dsimp [degIn]; omega
        have hDsub : D - 1 ≤ D := Nat.sub_le D 1
        have hX1_le : X₁.card ≤ D := hX₁_card ▸ hDsub
        dsimp [Δ] at hx₂_deg; nlinarith only [hx₂_deg, h1, hU_nat, hA_card_10m, hX1_le, hm_ge100, hD1, hDsub]
      obtain ⟨X₂, hX₂_sub, hX₂_card⟩ := Finset.exists_subset_card_eq hAv2
      have hx₁_SU : x₁ ∈ S \ U := hH_sub_SU (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₁_mem).1).1
      have hx₂_SU : x₂ ∈ S \ U := hH_sub_SU (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₂_mem).1).1
      have hX₁_nbr : X₁ ⊆ nbrIn G (S \ U) x₁ := fun z hz => by
        have hz' := Finset.mem_sdiff.mp (hX₁_sub hz)
        exact mem_nbrIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrIn.mp hz'.1).1, fun hU => hz'.2 (by simp [hU])⟩, (mem_nbrIn.mp hz'.1).2⟩
      have hX₂_nbr : X₂ ⊆ nbrIn G (S \ U) x₂ := fun z hz => by
        have hz' := Finset.mem_sdiff.mp (hX₂_sub hz)
        exact mem_nbrIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrIn.mp hz'.1).1, fun hU => hz'.2 (by simp [hU])⟩, (mem_nbrIn.mp hz'.1).2⟩
      have hF₁_exp := isExpansion_path_plus_star (G := G) (S := S \ U) (.nil : G.Walk x₁ x₁)
        SimpleGraph.Walk.IsPath.nil (fun w hw => by simp at hw; rw [hw]; exact hx₁_SU) hX₁_nbr
      have hF₂_exp := isExpansion_path_plus_star (G := G) (S := S \ U) (.nil : G.Walk x₂ x₂)
        SimpleGraph.Walk.IsPath.nil (fun w hw => by simp at hw; rw [hw]; exact hx₂_SU) hX₂_nbr
      have hF₁_eq : ((.nil : G.Walk x₁ x₁).support.toFinset ∪ X₁) = insert x₁ X₁ := by simp
      have hF₂_eq : ((.nil : G.Walk x₂ x₂).support.toFinset ∪ X₂) = insert x₂ X₂ := by simp
      rw [hF₁_eq] at hF₁_exp; rw [hF₂_eq] at hF₂_exp
      have hx₁_notX1 : x₁ ∉ X₁ := fun h => (Finset.mem_sdiff.mp (hX₁_sub h)).2 (by simp)
      have hx₂_notX2 : x₂ ∉ X₂ := fun h => (Finset.mem_sdiff.mp (hX₂_sub h)).2 (by simp)
      have hF₁_card : (insert x₁ X₁).card = D := by rw [Finset.card_insert_of_notMem hx₁_notX1, hX₁_card]; omega
      have hF₂_card : (insert x₂ X₂).card = D := by rw [Finset.card_insert_of_notMem hx₂_notX2, hX₂_card]; omega
      rw [hF₁_card] at hF₁_exp; rw [hF₂_card] at hF₂_exp
      have h1_le_2m : 1 ≤ 2 * m := by omega
      have hF₁_2m : IsExpansion G (S \ U) (insert x₁ X₁) x₁ D (2 * m) :=
        isExpansion_mono hF₁_exp Subset.rfl (by simpa using h1_le_2m)
      have hF₂_2m : IsExpansion G (S \ U) (insert x₂ X₂) x₂ D (2 * m) :=
        isExpansion_mono hF₂_exp Subset.rfl (by simpa using h1_le_2m)
      refine hno_adj ⟨{
        v₁ := x₁, F₁ := insert x₁ X₁, v₂ := x₂, F₂ := insert x₂ X₂, A := adj_1.A
        hF₁_sub := hF₁_2m.1, hF₂_sub := hF₂_2m.1, hA_sub := adj_1.hA_sub.trans hH_sub_SU
        hdisj₁₂ := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rw [Finset.mem_insert] at hz1 hz2
          rcases hz1 with rfl | hz1 <;> rcases hz2 with rfl | hz2
          · exact hx₁₂ rfl
          · exact (Finset.mem_sdiff.mp (hX₂_sub hz2)).2 (by simp)
          · exact (Finset.mem_sdiff.mp (hX₁_sub hz1)).2 (by simp)
          · exact (Finset.mem_sdiff.mp (hX₂_sub hz2)).2 (by simp [hz1])
        hdisj₁A := by
          rw [Finset.disjoint_left]; intro z hz1 hzA
          rw [Finset.mem_insert] at hz1
          rcases hz1 with rfl | hz1
          · exact Finset.disjoint_left.mp adj_1.hdisj₁A (hv1_eq ▸ adj_1.hexp₁.2.1) hzA
          · exact (Finset.mem_sdiff.mp (hX₁_sub hz1)).2 (by simp [hzA])
        hdisj₂A := by
          rw [Finset.disjoint_left]; intro z hz2 hzA
          rw [Finset.mem_insert] at hz2
          rcases hz2 with rfl | hz2
          · exact Finset.disjoint_left.mp adj_1.hdisj₂A (hv2_eq ▸ adj_1.hexp₂.2.1) hzA
          · exact (Finset.mem_sdiff.mp (hX₂_sub hz2)).2 (by simp [hzA])
        hexp₁ := hF₁_2m, hexp₂ := hF₂_2m
        hA_card := by omega
        baseLen := adj_1.baseLen
        hpaths := fun i hi => by
          obtain ⟨p, hp, hlen, hsup⟩ := adj_1.hpaths i hi
          refine ⟨walkCast hv1_eq hv2_eq p, by simpa using hp, by simpa using hlen, fun w hw => ?_⟩
          rw [walkCast_support] at hw
          have := hsup w hw; rwa [hv1_eq, hv2_eq] at this
      }⟩
  -- Step 3: Filter to A1_idx (adjusters with no ≤ ℓ₀ path to L \ U in S \ (U ∪ A))!
  let HasPathToL (i : Fin s_max) : Prop :=
    ∃ u ∈ (adj i).F₁ ∪ (adj i).F₂, ∃ x ∈ L \ U, ∃ p : G.Walk u x,
      p.IsPath ∧ p.length ≤ ℓ₀ ∧ ∀ w ∈ p.support, w ∈ S \ (U ∪ (adj i).A)
  set A1_idx : Finset (Fin s_max) := Finset.univ.filter (fun i => ¬ HasPathToL i)
  -- Helper: from two paths T₁ : v₁ → x₁ (x₁ ∈ L \ U) and T₂ : v₂ → x₂ (x₂ ∈ L \ U) disjoint from each other and U ∪ A,
  -- build a (D, 2 * m, 1)-adjuster in S \ U (contradicting hno_adj)!
  have hbuild_from_two_L : ∀ (i : Fin s_max) (x₁ x₂ : V)
      (T₁ : G.Walk (adj i).v₁ x₁) (T₂ : G.Walk (adj i).v₂ x₂),
      x₁ ∈ L \ U → x₂ ∈ L \ U →
      T₁.length + 1 ≤ 2 * m → T₂.length + 1 ≤ 2 * m →
      (∀ w ∈ T₁.support, w ∈ S \ U) → (∀ w ∈ T₂.support, w ∈ S \ U) →
      Disjoint T₁.support.toFinset (adj i).A →
      Disjoint T₂.support.toFinset (adj i).A →
      Disjoint T₁.support.toFinset T₂.support.toFinset → False := by
    intro i x₁ x₂ T₁ T₂ hx₁L hx₂L hT1len hT2len hT1sup hT2sup hT1A hT2A hT12
    have hA_card : (adj i).A.card ≤ 10 * m := by have := (adj i).hA_card; have := (hmA_bnd i).2; omega
    have hT1c : T₁.support.toFinset.card ≤ 2 * m := by
      have := List.toFinset_card_le T₁.support; rw [SimpleGraph.Walk.length_support] at this; omega
    have hT2c : T₂.support.toFinset.card ≤ 2 * m := by
      have := List.toFinset_card_le T₂.support; rw [SimpleGraph.Walk.length_support] at this; omega
    have hU_nat : U.card ≤ 10 * D := by exact_mod_cast hU_le
    set Bad1 : Finset V := U ∪ (adj i).A ∪ T₁.support.toFinset ∪ T₂.support.toFinset
    have hBad1_le : Bad1.card ≤ 10 * D + 14 * m := by
      have a := Finset.card_union_le (U ∪ (adj i).A ∪ T₁.support.toFinset) T₂.support.toFinset
      have b := Finset.card_union_le (U ∪ (adj i).A) T₁.support.toFinset
      have c := Finset.card_union_le U (adj i).A
      dsimp [Bad1]; omega
    have hx₁_deg : Δ ≤ degIn G S x₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁L).1).2
    have hx₂_deg : Δ ≤ degIn G S x₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂L).1).2
    have hAv1 : D ≤ (nbrIn G S x₁ \ Bad1).card := by
      have h1 : degIn G S x₁ ≤ (nbrIn G S x₁ \ Bad1).card + Bad1.card := by
        have := Finset.card_sdiff_add_card_inter (nbrIn G S x₁) Bad1
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S x₁) (s₂ := Bad1))
        dsimp [degIn]; omega
      dsimp [Δ] at hx₁_deg; nlinarith only [hx₁_deg, h1, hBad1_le, hm_ge100, hD1]
    obtain ⟨N₁, hN1_sub, hN1_card⟩ := Finset.exists_subset_card_eq hAv1
    have hAv2 : D ≤ (nbrIn G S x₂ \ (Bad1 ∪ N₁)).card := by
      have h1 : degIn G S x₂ ≤ (nbrIn G S x₂ \ (Bad1 ∪ N₁)).card + Bad1.card + N₁.card := by
        have a := Finset.card_sdiff_add_card_inter (nbrIn G S x₂) (Bad1 ∪ N₁)
        have b := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S x₂) (s₂ := Bad1 ∪ N₁))
        have c := Finset.card_union_le Bad1 N₁
        dsimp [degIn]; omega
      dsimp [Δ] at hx₂_deg; nlinarith only [hx₂_deg, h1, hBad1_le, hN1_card, hm_ge100, hD1]
    obtain ⟨N₂, hN2_sub, hN2_card⟩ := Finset.exists_subset_card_eq hAv2
    have hN1_nbr : N₁ ⊆ nbrIn G (S \ U) x₁ := fun z hz => by
      have hz' := Finset.mem_sdiff.mp (hN1_sub hz)
      exact mem_nbrIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrIn.mp hz'.1).1, fun hU => hz'.2 (by simp [Bad1, hU])⟩, (mem_nbrIn.mp hz'.1).2⟩
    have hN2_nbr : N₂ ⊆ nbrIn G (S \ U) x₂ := fun z hz => by
      have hz' := Finset.mem_sdiff.mp (hN2_sub hz)
      exact mem_nbrIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrIn.mp hz'.1).1, fun hU => hz'.2 (by simp [Bad1, hU])⟩, (mem_nbrIn.mp hz'.1).2⟩
    have hE1 := isExpansion_mono (isExpansion_path_plus_star T₁.bypass (SimpleGraph.Walk.bypass_isPath _)
      (fun w hw => hT1sup w (SimpleGraph.Walk.support_bypass_subset_support _ hw)) hN1_nbr) Subset.rfl
      (Nat.add_le_add_right (SimpleGraph.Walk.length_bypass_le_length T₁) 1 |>.trans hT1len)
    have hE2 := isExpansion_mono (isExpansion_path_plus_star T₂.bypass (SimpleGraph.Walk.bypass_isPath _)
      (fun w hw => hT2sup w (SimpleGraph.Walk.support_bypass_subset_support _ hw)) hN2_nbr) Subset.rfl
      (Nat.add_le_add_right (SimpleGraph.Walk.length_bypass_le_length T₂) 1 |>.trans hT2len)
    obtain ⟨F₁', hF1'_sub, hF1'_exp⟩ := prop_trimming G (S \ U) _ (adj i).v₁ hE1 hD1
      (hN1_card ▸ Finset.card_le_card Finset.subset_union_right)
    obtain ⟨F₂', hF2'_sub, hF2'_exp⟩ := prop_trimming G (S \ U) _ (adj i).v₂ hE2 hD1
      (hN2_card ▸ Finset.card_le_card Finset.subset_union_right)
    have hT1b_sub : T₁.bypass.support.toFinset ⊆ T₁.support.toFinset := fun z hz =>
      List.mem_toFinset.mpr (SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hz))
    have hT2b_sub : T₂.bypass.support.toFinset ⊆ T₂.support.toFinset := fun z hz =>
      List.mem_toFinset.mpr (SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hz))
    have hdisj12 : Disjoint (T₁.bypass.support.toFinset ∪ N₁) (T₂.bypass.support.toFinset ∪ N₂) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_union.mp hz1 with h1 | h1 <;> rcases Finset.mem_union.mp hz2 with h2 | h2
      · exact Finset.disjoint_left.mp hT12 (hT1b_sub h1) (hT2b_sub h2)
      · exact (Finset.mem_sdiff.mp (hN2_sub h2)).2 (Finset.mem_union_left _ (by simp [Bad1, hT1b_sub h1]))
      · exact (Finset.mem_sdiff.mp (hN1_sub h1)).2 (by simp [Bad1, hT2b_sub h2])
      · exact (Finset.mem_sdiff.mp (hN2_sub h2)).2 (Finset.mem_union_right _ h1)
    have hdisj1A : Disjoint (T₁.bypass.support.toFinset ∪ N₁) (adj i).A := by
      rw [Finset.disjoint_left]; intro z hz1 hzA
      rcases Finset.mem_union.mp hz1 with h1 | h1
      · exact Finset.disjoint_left.mp hT1A (hT1b_sub h1) hzA
      · exact (Finset.mem_sdiff.mp (hN1_sub h1)).2 (by simp [Bad1, hzA])
    have hdisj2A : Disjoint (T₂.bypass.support.toFinset ∪ N₂) (adj i).A := by
      rw [Finset.disjoint_left]; intro z hz2 hzA
      rcases Finset.mem_union.mp hz2 with h2 | h2
      · exact Finset.disjoint_left.mp hT2A (hT2b_sub h2) hzA
      · exact (Finset.mem_sdiff.mp (hN2_sub h2)).2 (Finset.mem_union_left _ (by simp [Bad1, hzA]))
    exact hno_adj ⟨{
      v₁ := (adj i).v₁, F₁ := F₁', v₂ := (adj i).v₂, F₂ := F₂', A := (adj i).A
      hF₁_sub := hF1'_exp.1, hF₂_sub := hF2'_exp.1, hA_sub := (adj i).hA_sub
      hdisj₁₂ := hdisj12.mono hF1'_sub hF2'_sub
      hdisj₁A := hdisj1A.mono_left hF1'_sub
      hdisj₂A := hdisj2A.mono_left hF2'_sub
      hexp₁ := hF1'_exp, hexp₂ := hF2'_exp
      hA_card := by omega
      baseLen := (adj i).baseLen
      hpaths := (adj i).hpaths
    }⟩
  -- Helper: from one path T₁ : v₁ → x₁ (x₁ ∈ L \ U) and an expansion F₂' of v₂ disjoint from U, A, T₁,
  -- build a (D, 2 * m, 1)-adjuster in S \ U (contradicting hno_adj)!
  have hbuild_from_one_L : ∀ (i : Fin s_max) (x₁ : V)
      (T₁ : G.Walk (adj i).v₁ x₁) (F₂' : Finset V),
      x₁ ∈ L \ U → T₁.length + 1 ≤ 2 * m →
      (∀ w ∈ T₁.support, w ∈ S \ U) →
      IsExpansion G (S \ U) F₂' (adj i).v₂ D (2 * m) →
      Disjoint T₁.support.toFinset (adj i).A →
      Disjoint F₂' (adj i).A →
      Disjoint T₁.support.toFinset F₂' → False := by
    intro i x₁ T₁ F₂' hx₁L hT1len hT1sup hF2'_exp hT1A hF2'A hT1F2
    have hA_card : (adj i).A.card ≤ 10 * m := by have := (adj i).hA_card; have := (hmA_bnd i).2; omega
    have hT1c : T₁.support.toFinset.card ≤ 2 * m := by
      have := List.toFinset_card_le T₁.support; rw [SimpleGraph.Walk.length_support] at this; omega
    have hU_nat : U.card ≤ 10 * D := by exact_mod_cast hU_le
    set Bad1 : Finset V := U ∪ (adj i).A ∪ T₁.support.toFinset ∪ F₂'
    have hBad1_le : Bad1.card ≤ 11 * D + 12 * m := by
      have a := Finset.card_union_le (U ∪ (adj i).A ∪ T₁.support.toFinset) F₂'
      have b := Finset.card_union_le (U ∪ (adj i).A) T₁.support.toFinset
      have c := Finset.card_union_le U (adj i).A
      rw [hF2'_exp.2.2.1] at a; dsimp [Bad1]; omega
    have hx₁_deg : Δ ≤ degIn G S x₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁L).1).2
    have hAv1 : D ≤ (nbrIn G S x₁ \ Bad1).card := by
      have h1 : degIn G S x₁ ≤ (nbrIn G S x₁ \ Bad1).card + Bad1.card := by
        have := Finset.card_sdiff_add_card_inter (nbrIn G S x₁) Bad1
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S x₁) (s₂ := Bad1))
        dsimp [degIn]; omega
      dsimp [Δ] at hx₁_deg; nlinarith only [hx₁_deg, h1, hBad1_le, hm_ge100, hD1]
    obtain ⟨N₁, hN1_sub, hN1_card⟩ := Finset.exists_subset_card_eq hAv1
    have hN1_nbr : N₁ ⊆ nbrIn G (S \ U) x₁ := fun z hz => by
      have hz' := Finset.mem_sdiff.mp (hN1_sub hz)
      exact mem_nbrIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrIn.mp hz'.1).1, fun hU => hz'.2 (by simp [Bad1, hU])⟩, (mem_nbrIn.mp hz'.1).2⟩
    have hE1 := isExpansion_mono (isExpansion_path_plus_star T₁.bypass (SimpleGraph.Walk.bypass_isPath _)
      (fun w hw => hT1sup w (SimpleGraph.Walk.support_bypass_subset_support _ hw)) hN1_nbr) Subset.rfl
      (Nat.add_le_add_right (SimpleGraph.Walk.length_bypass_le_length T₁) 1 |>.trans hT1len)
    obtain ⟨F₁', hF1'_sub, hF1'_exp⟩ := prop_trimming G (S \ U) _ (adj i).v₁ hE1 hD1
      (hN1_card ▸ Finset.card_le_card Finset.subset_union_right)
    have hT1b_sub : T₁.bypass.support.toFinset ⊆ T₁.support.toFinset := fun z hz =>
      List.mem_toFinset.mpr (SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hz))
    have hdisj12 : Disjoint (T₁.bypass.support.toFinset ∪ N₁) F₂' := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_union.mp hz1 with h1 | h1
      · exact Finset.disjoint_left.mp hT1F2 (hT1b_sub h1) hz2
      · exact (Finset.mem_sdiff.mp (hN1_sub h1)).2 (by simp [Bad1, hz2])
    have hdisj1A : Disjoint (T₁.bypass.support.toFinset ∪ N₁) (adj i).A := by
      rw [Finset.disjoint_left]; intro z hz1 hzA
      rcases Finset.mem_union.mp hz1 with h1 | h1
      · exact Finset.disjoint_left.mp hT1A (hT1b_sub h1) hzA
      · exact (Finset.mem_sdiff.mp (hN1_sub h1)).2 (by simp [Bad1, hzA])
    exact hno_adj ⟨{
      v₁ := (adj i).v₁, F₁ := F₁', v₂ := (adj i).v₂, F₂ := F₂', A := (adj i).A
      hF₁_sub := hF1'_exp.1, hF₂_sub := hF2'_exp.1, hA_sub := (adj i).hA_sub
      hdisj₁₂ := hdisj12.mono_left hF1'_sub
      hdisj₁A := hdisj1A.mono_left hF1'_sub
      hdisj₂A := hF2'A
      hexp₁ := hF1'_exp, hexp₂ := hF2'_exp
      hA_card := by omega
      baseLen := (adj i).baseLen
      hpaths := (adj i).hpaths
    }⟩
  -- Claim ping2: n^(1/4) / 2 ≤ A1_idx.card!
  have hping2 : n ^ (1 / 4 : ℝ) / 2 ≤ (A1_idx.card : ℝ) := by
    set Bad_idx : Finset (Fin s_max) := Finset.univ \ A1_idx
    have hBad_lt : (Bad_idx.card : ℝ) < n ^ (1 / 8 : ℝ) := by
      by_contra hge; push Not at hge
      -- For each i ∈ Bad_idx, take a SHORTEST path P_i' from (adj i).F₁ ∪ (adj i).F₂ to L \ U in S \ (U ∪ (adj i).A)!
      have hex_minP : ∀ i ∈ Bad_idx, ∃ (u : V) (x : V) (p : G.Walk u x),
          u ∈ (adj i).F₁ ∪ (adj i).F₂ ∧ x ∈ L \ U ∧ p.IsPath ∧ p.length ≤ ℓ₀ ∧
          (∀ w ∈ p.support, w ∈ S \ (U ∪ (adj i).A)) ∧
          (∀ a ∈ (adj i).F₁ ∪ (adj i).F₂, ∀ b ∈ L \ U, ∀ q : G.Walk a b,
            q.IsPath → (∀ w ∈ q.support, w ∈ S \ (U ∪ (adj i).A)) → p.length ≤ q.length) := by
        intro i hi
        have hhas : HasPathToL i := by
          have := (Finset.mem_sdiff.mp hi).2
          simp only [A1_idx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
          exact this
        have hex_len : ∃ len, ∃ u ∈ (adj i).F₁ ∪ (adj i).F₂, ∃ x ∈ L \ U, ∃ p : G.Walk u x,
            p.IsPath ∧ p.length = len ∧ ∀ w ∈ p.support, w ∈ S \ (U ∪ (adj i).A) := by
          rcases hhas with ⟨u, hu, x, hx, p, hp, _, hsup⟩
          exact ⟨p.length, u, hu, x, hx, p, hp, rfl, hsup⟩
        let mlen := Nat.find hex_len
        obtain ⟨u, hu, x, hx, p, hp, hplen, hsup⟩ := Nat.find_spec hex_len
        have hmlen_le : mlen ≤ ℓ₀ := by
          rcases hhas with ⟨u0, hu0, x0, hx0, p0, hp0, hlen0, hsup0⟩
          exact (Nat.find_min' hex_len ⟨u0, hu0, x0, hx0, p0, hp0, rfl, hsup0⟩).trans hlen0
        refine ⟨u, x, p, hu, hx, hp, hplen.le.trans hmlen_le, hsup, ?_⟩
        intro a ha b hb q hq hqsup
        rw [hplen]
        exact Nat.find_min' hex_len ⟨a, ha, b, hb, q, hq, rfl, hqsup⟩
      -- Orient each i ∈ Bad_idx so the start of P_i' is in F₁!
      let u_st (i : Fin s_max) : V := if hi : i ∈ Bad_idx then (hex_minP i hi).choose else (adj i).v₁
      let x_end (i : Fin s_max) : V := if hi : i ∈ Bad_idx then (hex_minP i hi).choose_spec.choose else (adj i).v₁
      let P_raw (i : Fin s_max) : G.Walk (u_st i) (x_end i) :=
        if hi : i ∈ Bad_idx then
          walkCast (by simp [u_st, hi]) (by simp [x_end, hi]) (hex_minP i hi).choose_spec.choose_spec.choose
        else walkCast (by simp [u_st, hi]) (by simp [x_end, hi]) (.nil : G.Walk (adj i).v₁ (adj i).v₁)
      have hP_spec : ∀ i ∈ Bad_idx,
          u_st i ∈ (adj i).F₁ ∪ (adj i).F₂ ∧ x_end i ∈ L \ U ∧ (P_raw i).IsPath ∧ (P_raw i).length ≤ ℓ₀ ∧
          (∀ w ∈ (P_raw i).support, w ∈ S \ (U ∪ (adj i).A)) ∧
          (∀ a ∈ (adj i).F₁ ∪ (adj i).F₂, ∀ b ∈ L \ U, ∀ q : G.Walk a b,
            q.IsPath → (∀ w ∈ q.support, w ∈ S \ (U ∪ (adj i).A)) → (P_raw i).length ≤ q.length) := by
        intro i hi
        have hs := (hex_minP i hi).choose_spec.choose_spec.choose_spec
        simpa [u_st, x_end, P_raw, hi] using hs
      let adj_o (i : Fin s_max) : IsAdjuster G (S \ U) (mA i ^ 2) (mA i) 1 :=
        if u_st i ∈ (adj i).F₁ then adj i else isAdjuster_swap (adj i)
      have hadjo_union : ∀ i, (adj_o i).F₁ ∪ (adj_o i).F₂ = (adj i).F₁ ∪ (adj i).F₂ := fun i => by
        dsimp [adj_o]; split_ifs; rfl; exact Finset.union_comm _ _
      have hadjo_A : ∀ i, (adj_o i).A = (adj i).A := fun i => by dsimp [adj_o]; split_ifs <;> rfl
      have hust_F1 : ∀ i ∈ Bad_idx, u_st i ∈ (adj_o i).F₁ := fun i hi => by
        dsimp [adj_o]; split_ifs with h1
        · exact h1
        · exact (Finset.mem_union.mp (hP_spec i hi).1).resolve_left h1
      -- Path Q_i inside (adj_o i).F₁ from (adj_o i).v₁ to u_st i of length ≤ mA i!
      have hex_Q : ∀ i ∈ Bad_idx, ∃ Q : G.Walk (adj_o i).v₁ (u_st i),
          Q.IsPath ∧ Q.length ≤ mA i ∧ ∀ w ∈ Q.support, w ∈ (adj_o i).F₁ := fun i hi => by
        obtain ⟨a, ha, Q, hQp, hQlen, hQsup⟩ :=
          (mem_ball_iff_exists_path G (adj_o i).F₁ {(adj_o i).v₁} (mA i) (u_st i)).mp
            ((adj_o i).hexp₁.2.2.2 (hust_F1 i hi))
        have hav : a = (adj_o i).v₁ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
        subst a; exact ⟨Q, hQp, hQlen, hQsup⟩
      let Q_of (i : Fin s_max) : G.Walk (adj_o i).v₁ (u_st i) :=
        if hi : i ∈ Bad_idx then (hex_Q i hi).choose
        else walkCast (by simp [adj_o, u_st, hi, (adj i).hexp₁.2.1]) (by simp [u_st, hi]) (.nil : G.Walk (adj i).v₁ (adj i).v₁)
      have hQ_spec : ∀ i ∈ Bad_idx, (Q_of i).IsPath ∧ (Q_of i).length ≤ mA i ∧
          ∀ w ∈ (Q_of i).support, w ∈ (adj_o i).F₁ := fun i hi => by
        simpa [Q_of, hi] using (hex_Q i hi).choose_spec
      -- Define As i = (adj_o i).F₂, Bs i = (adj_o i).A ∪ Q_i ∪ {x_end i}, Cs i = P_i \ {x_end i}!
      let As (i : Fin s_max) : Finset V := (adj_o i).F₂
      let Bs (i : Fin s_max) : Finset V := (adj_o i).A ∪ (Q_of i).support.toFinset ∪ {x_end i}
      let Cs (i : Fin s_max) : Finset V := (P_raw i).support.toFinset.erase (x_end i)
      -- First: P_raw i is completely disjoint from As i (by minimality of P_raw i)!
      have hP_disj_As : ∀ i ∈ Bad_idx, Disjoint (P_raw i).support.toFinset (As i) := by
        intro i hi
        rw [Finset.disjoint_left]
        intro w hwP hwA
        have hwP' : w ∈ (P_raw i).support := List.mem_toFinset.mp hwP
        have hspec := SimpleGraph.Walk.take_spec (P_raw i) hwP'
        have hsum : ((P_raw i).takeUntil w hwP').length + ((P_raw i).dropUntil w hwP').length = (P_raw i).length := by
          rw [← SimpleGraph.Walk.length_append, hspec]
        have hmin_le := (hP_spec i hi).2.2.2.2.2 w (by rw [← hadjo_union i]; exact Finset.mem_union_right _ hwA)
          (x_end i) (hP_spec i hi).2.1 ((P_raw i).dropUntil w hwP')
          ((hP_spec i hi).2.2.1.dropUntil hwP')
          (fun z hz => (hP_spec i hi).2.2.2.2.1 z (SimpleGraph.Walk.support_dropUntil_subset_support _ hwP' hz))
        have hlen0 : ((P_raw i).takeUntil w hwP').length = 0 := by omega
        have hwu : u_st i = w := eq_of_walk_length_eq_zero _ hlen0
        exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ (hust_F1 i hi) (hwu ▸ hwA)
      -- Key claim: for every i ∈ Bad_idx, ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ is disjoint from L!
      have hball_disj_L : ∀ i ∈ Bad_idx, Disjoint (ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀) L := by
        intro i hi
        rw [Finset.disjoint_left]
        intro y hy_ball hyL
        obtain ⟨a, ha, R, _, hRlen, hRsup⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ y).mp hy_ball
        have haF2 : a ∈ (adj_o i).F₂ := (Finset.mem_inter.mp ha).1
        obtain ⟨b, hb, R2, _, hR2len, hR2sup⟩ :=
          (mem_ball_iff_exists_path G (adj_o i).F₂ {(adj_o i).v₂} (mA i) a).mp ((adj_o i).hexp₂.2.2.2 haF2)
        have hbv : b = (adj_o i).v₂ := Finset.mem_singleton.mp (Finset.mem_inter.mp hb).1
        subst b
        let T₂ : G.Walk (adj_o i).v₂ y := (R2.append R).bypass
        let T₁ : G.Walk (adj_o i).v₁ (x_end i) := ((Q_of i).append (P_raw i)).bypass
        have hT1len : T₁.length + 1 ≤ 2 * m := by
          have h1 : T₁.length ≤ (Q_of i).length + (P_raw i).length :=
            (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
          have := (hQ_spec i hi).2.1; have := (hP_spec i hi).2.2.2.1; have := (hmA_bnd i).2; omega
        have hT2len : T₂.length + 1 ≤ 2 * m := by
          have h1 : T₂.length ≤ R2.length + R.length :=
            (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
          have := (hmA_bnd i).2; omega
        have hy_LU : y ∈ L \ U := Finset.mem_sdiff.mpr ⟨hyL, fun hU =>
          (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hy_ball)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
        have hT1sup : ∀ w ∈ T₁.support, w ∈ S \ U := fun w hw => by
          have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hQ | hP
          · exact (adj_o i).hF₁_sub ((hQ_spec i hi).2.2 w hQ)
          · have h1 := (hP_spec i hi).2.2.2.2.1 w hP
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hU => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hU)⟩
        have hT2sup : ∀ w ∈ T₂.support, w ∈ S \ U := fun w hw => by
          have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hR2 | hR
          · exact (adj_o i).hF₂_sub (hR2sup w hR2)
          · have h1 := hRsup w hR
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hU => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
        have hT1A : Disjoint T₁.support.toFinset (adj_o i).A := by
          rw [Finset.disjoint_left]; intro w hw1 hwA
          have hw' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hw1)
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hQ | hP
          · exact Finset.disjoint_left.mp (adj_o i).hdisj₁A ((hQ_spec i hi).2.2 w hQ) hwA
          · exact (Finset.mem_sdiff.mp ((hP_spec i hi).2.2.2.2.1 w hP)).2 (Finset.mem_union_right _ (hadjo_A i ▸ hwA))
        have hT2A : Disjoint T₂.support.toFinset (adj_o i).A := by
          rw [Finset.disjoint_left]; intro w hw2 hwA
          have hw' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hw2)
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hR2 | hR
          · exact Finset.disjoint_left.mp (adj_o i).hdisj₂A (hR2sup w hR2) hwA
          · exact (Finset.mem_sdiff.mp (hRsup w hR)).2 (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_union_left _ hwA))))
        have hT12 : Disjoint T₁.support.toFinset T₂.support.toFinset := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          have hw1' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hw1)
          have hw2' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hw2)
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw1' hw2'
          rcases hw1' with hQ | hP <;> rcases hw2' with hR2 | hR
          · exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ ((hQ_spec i hi).2.2 w hQ) (hR2sup w hR2)
          · exact (Finset.mem_sdiff.mp (hRsup w hR)).2 (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hQ)))))
          · exact Finset.disjoint_left.mp (hP_disj_As i hi) (List.mem_toFinset.mpr hP) (hR2sup w hR2)
          · by_cases hwx : w = x_end i
            · exact (Finset.mem_sdiff.mp (hRsup w hR)).2 (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr hwx))))
            · exact (Finset.mem_sdiff.mp (hRsup w hR)).2 (Finset.mem_union_right _
                (Finset.mem_erase.mpr ⟨hwx, List.mem_toFinset.mpr hP⟩))
        -- Apply hbuild_from_two_L (reorienting back to adj i)!
        by_cases h1 : u_st i ∈ (adj i).F₁
        · have hv1 : (adj_o i).v₁ = (adj i).v₁ := by simp [adj_o, h1]
          have hv2 : (adj_o i).v₂ = (adj i).v₂ := by simp [adj_o, h1]
          exact hbuild_from_two_L i (x_end i) y (walkCast hv1 rfl T₁) (walkCast hv2 rfl T₂)
            (hP_spec i hi).2.1 hy_LU (by simpa using hT1len) (by simpa using hT2len)
            (fun w hw => hT1sup w (by simpa using hw)) (fun w hw => hT2sup w (by simpa using hw))
            (by simpa [hadjo_A i] using hT1A) (by simpa [hadjo_A i] using hT2A) (by simpa using hT12)
        · have hv1 : (adj_o i).v₁ = (adj i).v₂ := by simp [adj_o, h1, isAdjuster_swap]
          have hv2 : (adj_o i).v₂ = (adj i).v₁ := by simp [adj_o, h1, isAdjuster_swap]
          exact hbuild_from_two_L i y (x_end i) (walkCast hv2 rfl T₂) (walkCast hv1 rfl T₁)
            hy_LU (hP_spec i hi).2.1 (by simpa using hT2len) (by simpa using hT1len)
            (fun w hw => hT2sup w (by simpa using hw)) (fun w hw => hT1sup w (by simpa using hw))
            (by simpa [hadjo_A i] using hT2A) (by simpa [hadjo_A i] using hT1A) (by simpa using hT12.symm)
      -- Hence ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ ⊆ ball G S' ((adj i).F₁ ∪ (adj i).F₂) ℓ₀!
      have hball_sub_S' : ∀ i ∈ Bad_idx,
          ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ ⊆ ball G S' ((adj i).F₁ ∪ (adj i).F₂) ℓ₀ := by
        intro i hi z hz
        obtain ⟨a, ha, p, hp, hplen, hpsup⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ z).mp hz
        rw [mem_ball_iff_exists_path]
        have haF : a ∈ (adj i).F₁ ∪ (adj i).F₂ := by rw [← hadjo_union i]; exact Finset.mem_union_right _ (Finset.mem_inter.mp ha).1
        refine ⟨a, Finset.mem_inter.mpr ⟨haF, hadj_S' i haF⟩, p, hp, hplen, fun w hw => ?_⟩
        have hw_ball : w ∈ ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ := by
          rw [mem_ball_iff_exists_path]
          exact ⟨a, ha, p.takeUntil w hw, hp.takeUntil hw,
            (SimpleGraph.Walk.length_takeUntil_le_length p hw).trans hplen,
            fun y hy => hpsup y (SimpleGraph.Walk.support_takeUntil_subset_support p hw hy)⟩
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hpsup w hw)).1,
          Finset.disjoint_left.mp (hball_disj_L i hi) hw_ball⟩
      -- Apply lem_newbit_other to Bad_idx!
      have hU_nb : (U.card : ℝ) ≤ Real.exp ((Real.log (Real.log n)) ^ 2) := by
        have h1 : (U.card : ℝ) ≤ 10 * (Real.log n) ^ k := by linarith only [hU_le, hD_le]
        exact h1.trans hn_U_nb
      obtain ⟨j, hj_bad, hj_big⟩ :=
        hnb G S U Bad_idx As Bs Cs d hd_nb hd_le hexp hmindeg hUS hU_nb hge
          (fun i hi => by
            refine ⟨(adj_o i).hF₂_sub, ?_, ?_⟩
            · refine Finset.union_subset (Finset.union_subset (adj_o i).hA_sub
                (fun w hw => (adj_o i).hF₁_sub ((hQ_spec i hi).2.2 w (List.mem_toFinset.mp hw)))) ?_
              rw [Finset.singleton_subset_iff]
              exact Finset.mem_sdiff.mpr ⟨(Finset.filter_subset _ S) (Finset.mem_sdiff.mp (hP_spec i hi).2.1).1,
                (Finset.mem_sdiff.mp (hP_spec i hi).2.1).2⟩
            · intro w hw
              have h1 := (hP_spec i hi).2.2.2.2.1 w (List.mem_toFinset.mp (Finset.mem_of_mem_erase hw))
              exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hU => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hU)⟩)
          (fun i hi => by
            rw [Finset.disjoint_left]; intro w hwBC hwA
            rcases Finset.mem_union.mp hwBC with hwB | hwC
            · rcases Finset.mem_union.mp hwB with hwAQ | hwx
              · rcases Finset.mem_union.mp hwAQ with hwA' | hwQ
                · exact Finset.disjoint_left.mp (adj_o i).hdisj₂A hwA hwA'
                · exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ ((hQ_spec i hi).2.2 w (List.mem_toFinset.mp hwQ)) hwA
              · rw [Finset.mem_singleton] at hwx
                exact (Finset.mem_sdiff.mp (hadj_S' i (by rw [← hadjo_union i]; exact Finset.mem_union_right _ hwA))).2
                  (hwx ▸ (Finset.mem_sdiff.mp (hP_spec i hi).2.1).1)
            · exact Finset.disjoint_left.mp (hP_disj_As i hi) (Finset.mem_of_mem_erase hwC) hwA)
          (fun i _ => by
            dsimp [As]; rw [(adj_o i).hexp₂.2.2.1]
            have h1 : (M₀ : ℝ) ^ 2 ≤ (mA i : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hmA_bnd i).1) 2
            have h2 := (hM0_prop (M₀ : ℝ) hM0_ge_r).1
            push_cast; exact ((le_max_left _ _).trans h2).trans h1)
          (fun i hi => by
            dsimp [As]; rw [(adj_o i).hexp₂.2.2.1]
            have hBc : (Bs i).card ≤ 11 * mA i + 2 := by
              have a := Finset.card_union_le ((adj_o i).A ∪ (Q_of i).support.toFinset) {x_end i}
              have b := Finset.card_union_le (adj_o i).A (Q_of i).support.toFinset
              have c := (adj_o i).hA_card
              have d' := List.toFinset_card_le (Q_of i).support
              rw [SimpleGraph.Walk.length_support] at d'
              have e := (hQ_spec i hi).2.1
              dsimp [Bs]; simp only [Finset.card_singleton] at a; omega
            have hBr : ((Bs i).card : ℝ) ≤ 20 * (mA i : ℝ) + 2 := by
              have : (Bs i).card ≤ 20 * mA i + 2 := by omega
              exact_mod_cast this
            have hM := (hM0_prop (mA i : ℝ) (hM0_ge_r.trans (by exact_mod_cast (hmA_bnd i).1))).2.1
            push_cast; exact hBr.trans hM)
          (fun i hi => by
            refine hasLimitedContact_four_of_shortest_path (F₁ := (adj_o i).F₁) (P_raw i) ?_ ?_ (Finset.erase_subset _ _) ?_
              (hP_spec i hi).2.1 (hP_spec i hi).2.2.2.2.1
            · intro w hw; simp only [Bs, Finset.mem_sdiff, Finset.mem_union] at hw ⊢
              exact ⟨hw.1, by rintro (hU | hA); exact hw.2 (Or.inl hU); exact hw.2 (Or.inr (Or.inl (Or.inl (hadjo_A i ▸ hA))))⟩
            · intro w hw; simp only [Bs, Finset.mem_sdiff, Finset.mem_union]
              refine ⟨(Finset.mem_sdiff.mp ((adj_o i).hF₂_sub hw)).1, ?_⟩
              rintro (hU | ((hA | hQ) | hwx))
              · exact (Finset.mem_sdiff.mp ((adj_o i).hF₂_sub hw)).2 hU
              · exact Finset.disjoint_left.mp (adj_o i).hdisj₂A hw hA
              · exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ ((hQ_spec i hi).2.2 w (List.mem_toFinset.mp hQ)) hw
              · rw [Finset.mem_singleton] at hwx
                exact (Finset.mem_sdiff.mp (hadj_S' i (by rw [← hadjo_union i]; exact Finset.mem_union_right _ hw))).2
                  (hwx ▸ (Finset.mem_sdiff.mp (hP_spec i hi).2.1).1)
            · intro a ha b hb q hq hqsup
              rw [hadjo_union i] at ha
              exact (hP_spec i hi).2.2.2.2.2 a ha b hb q hq hqsup)
          (fun i hi v hv => by
            have hvS' := hball_sub_S' i hi hv
            have hv_notU1L : v ∉ U₁ \ L := Finset.disjoint_left.mp (hadj_U1 i)
              (ball_mono_radius G S' _ (by omega) hvS')
            have hv_notL : v ∉ L := (Finset.mem_sdiff.mp (ball_subset_S G S' _ _ hvS')).2
            have hv_notU0 : v ∉ U₀ := fun hU0 => hv_notU1L (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hU0, hv_notL⟩)
            have hvSU : v ∈ S \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hv)).1,
              fun hU => (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hv)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
            have hlt : ((nbrIn G U v).card : ℝ) < d / 2 := by
              by_contra hge'; push Not at hge'
              exact hv_notU0 (Finset.mem_filter.mpr ⟨hvSU, hge'⟩)
            nlinarith only [hlt, hε₂_lt, hd_pos])
          (fun i hi j' hj' hij =>
            (hadj_disj i j' hij).mono
              ((hball_sub_S' i hi).trans (ball_mono_radius G S' _ (by omega)))
              ((hball_sub_S' j' hj').trans (ball_mono_radius G S' _ (by omega))))
      -- Now |ball G (S \ (U ∪ Bs j ∪ Cs j)) (As j) ℓ₀| ≥ (log n)^k_nb ≥ D! Build (D, 2*m, 1)-adjuster!
      set B_big : Finset V := ball G (S \ (U ∪ Bs j ∪ Cs j)) (As j) ℓ₀
      have hD_le_Bbig : D ≤ B_big.card := by
        have h1 : (Real.log n) ^ k ≤ (Real.log n) ^ k_nb :=
          pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by dsimp [k_nb]; omega)
        exact_mod_cast (hD_le.trans (h1.trans hj_big))
      have hBbig_exp : IsExpansion G (S \ U) B_big (adj_o j).v₂ B_big.card (2 * m) := by
        have hBbig_sub : B_big ⊆ S \ U := (ball_subset_S G _ _ _).trans (by
          intro w hw; simp only [Finset.mem_sdiff, Finset.mem_union] at hw ⊢
          exact ⟨hw.1, fun hU => hw.2 (Or.inl (Or.inl hU))⟩)
        have hAs_sub_Bbig : As j ⊆ B_big := by
          intro w hw
          refine ball_mono_radius G _ _ (Nat.zero_le _) (Finset.mem_inter.mpr ⟨hw, ?_⟩)
          simp only [Bs, Cs, Finset.mem_sdiff, Finset.mem_union]
          refine ⟨(Finset.mem_sdiff.mp ((adj_o j).hF₂_sub hw)).1, ?_⟩
          rintro ((hU | ((hA | hQ) | hwx)) | hwC)
          · exact (Finset.mem_sdiff.mp ((adj_o j).hF₂_sub hw)).2 hU
          · exact Finset.disjoint_left.mp (adj_o j).hdisj₂A hw hA
          · exact Finset.disjoint_left.mp (adj_o j).hdisj₁₂ ((hQ_spec j hj_bad).2.2 w (List.mem_toFinset.mp hQ)) hw
          · rw [Finset.mem_singleton] at hwx
            exact (Finset.mem_sdiff.mp (hadj_S' j (by rw [← hadjo_union j]; exact Finset.mem_union_right _ hw))).2
              (hwx ▸ (Finset.mem_sdiff.mp (hP_spec j hj_bad).2.1).1)
          · exact Finset.disjoint_left.mp (hP_disj_As j hj_bad) (Finset.mem_of_mem_erase hwC) hw
        refine ⟨hBbig_sub, hAs_sub_Bbig (adj_o j).hexp₂.2.1, rfl, ?_⟩
        intro w hw
        have hw1 : w ∈ ball G B_big (As j) ℓ₀ := ball_subset_ball_self G _ _ ℓ₀ hw
        have hAs_in : As j ⊆ ball G B_big {(adj_o j).v₂} (mA j) :=
          ((adj_o j).hexp₂.2.2.2).trans (ball_mono_S hAs_sub_Bbig (mA j))
        have hw2 := ball_mono_A hAs_in ℓ₀ hw1
        rw [← ball_add] at hw2
        have := (hmA_bnd j).2
        exact ball_mono_radius G B_big {(adj_o j).v₂} (by omega) hw2
      obtain ⟨F₂', hF2'_sub, hF2'_exp⟩ := prop_trimming G (S \ U) B_big (adj_o j).v₂ hBbig_exp hD1 hD_le_Bbig
      let T₁ : G.Walk (adj_o j).v₁ (x_end j) := ((Q_of j).append (P_raw j)).bypass
      have hT1len : T₁.length + 1 ≤ 2 * m := by
        have h1 : T₁.length ≤ (Q_of j).length + (P_raw j).length :=
          (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
        have := (hQ_spec j hj_bad).2.1; have := (hP_spec j hj_bad).2.2.2.1; have := (hmA_bnd j).2; omega
      have hT1sup : ∀ w ∈ T₁.support, w ∈ S \ U := fun w hw => by
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with hQ | hP
        · exact (adj_o j).hF₁_sub ((hQ_spec j hj_bad).2.2 w hQ)
        · have h1 := (hP_spec j hj_bad).2.2.2.2.1 w hP
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hU => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hU)⟩
      have hT1A : Disjoint T₁.support.toFinset (adj_o j).A := by
        rw [Finset.disjoint_left]; intro w hw1 hwA
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hw1)
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with hQ | hP
        · exact Finset.disjoint_left.mp (adj_o j).hdisj₁A ((hQ_spec j hj_bad).2.2 w hQ) hwA
        · exact (Finset.mem_sdiff.mp ((hP_spec j hj_bad).2.2.2.2.1 w hP)).2 (Finset.mem_union_right _ (hadjo_A j ▸ hwA))
      have hF2'A : Disjoint F₂' (adj_o j).A := by
        rw [Finset.disjoint_left]; intro w hwF hwA
        exact (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ (hF2'_sub hwF))).2
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwA))))
      have hT1F2 : Disjoint T₁.support.toFinset F₂' := by
        rw [Finset.disjoint_left]; intro w hw1 hwF
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hw1)
        have hnot := (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ (hF2'_sub hwF))).2
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with hQ | hP
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hQ)))))
        · by_cases hwx : w = x_end j
          · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hwx))))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwx, List.mem_toFinset.mpr hP⟩))
      by_cases h1 : u_st j ∈ (adj j).F₁
      · have hv1 : (adj_o j).v₁ = (adj j).v₁ := by simp [adj_o, h1]
        have hv2 : (adj_o j).v₂ = (adj j).v₂ := by simp [adj_o, h1]
        exact hbuild_from_one_L j (x_end j) (walkCast hv1 rfl T₁) F₂' (hP_spec j hj_bad).2.1
          (by simpa using hT1len) (fun w hw => hT1sup w (by simpa using hw))
          (hv2 ▸ hF2'_exp) (by simpa [hadjo_A j] using hT1A) (by simpa [hadjo_A j] using hF2'A)
          (by simpa using hT1F2)
      · -- Swapped: (adj j).v₂ has path T₁ to L \ U, (adj j).v₁ has expansion F₂'!
        have hv1 : (adj_o j).v₁ = (adj j).v₂ := by simp [adj_o, h1, isAdjuster_swap]
        have hv2 : (adj_o j).v₂ = (adj j).v₁ := by simp [adj_o, h1, isAdjuster_swap]
        let T₁' : G.Walk (adj j).v₂ (x_end j) := walkCast hv1 rfl T₁
        have hF2'_exp' : IsExpansion G (S \ U) F₂' (adj j).v₁ D (2 * m) := hv2 ▸ hF2'_exp
        have hT1'len : T₁'.length + 1 ≤ 2 * m := by simpa [T₁'] using hT1len
        have hT1'sup : ∀ w ∈ T₁'.support, w ∈ S \ U := fun w hw => hT1sup w (by simpa [T₁'] using hw)
        have hT1'A : Disjoint T₁'.support.toFinset (adj j).A := by simpa [T₁', hadjo_A j] using hT1A
        have hF2'A' : Disjoint F₂' (adj j).A := by simpa [hadjo_A j] using hF2'A
        have hT1'F2 : Disjoint T₁'.support.toFinset F₂' := by simpa [T₁'] using hT1F2
        have hBad1_le : (U ∪ (adj j).A ∪ T₁'.support.toFinset ∪ F₂').card ≤ 11 * D + 12 * m := by
          have hAc : (adj j).A.card ≤ 10 * m := by have := (adj j).hA_card; have := (hmA_bnd j).2; omega
          have hT1c : T₁'.support.toFinset.card ≤ 2 * m := by
            have := List.toFinset_card_le T₁'.support; rw [SimpleGraph.Walk.length_support] at this; omega
          have hU_nat : U.card ≤ 10 * D := by exact_mod_cast hU_le
          have a := Finset.card_union_le (U ∪ (adj j).A ∪ T₁'.support.toFinset) F₂'
          have b := Finset.card_union_le (U ∪ (adj j).A) T₁'.support.toFinset
          have c := Finset.card_union_le U (adj j).A
          rw [hF2'_exp'.2.2.1] at a; omega
        set Bad1 := U ∪ (adj j).A ∪ T₁'.support.toFinset ∪ F₂'
        have hx_deg : Δ ≤ degIn G S (x_end j) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hP_spec j hj_bad).2.1).1).2
        have hAv1 : D ≤ (nbrIn G S (x_end j) \ Bad1).card := by
          have h1' : degIn G S (x_end j) ≤ (nbrIn G S (x_end j) \ Bad1).card + Bad1.card := by
            have := Finset.card_sdiff_add_card_inter (nbrIn G S (x_end j)) Bad1
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S (x_end j)) (s₂ := Bad1))
            dsimp [degIn]; omega
          dsimp [Δ] at hx_deg; nlinarith only [hx_deg, h1', hBad1_le, hm_ge100, hD1]
        obtain ⟨N₁, hN1_sub, hN1_card⟩ := Finset.exists_subset_card_eq hAv1
        have hN1_nbr : N₁ ⊆ nbrIn G (S \ U) (x_end j) := fun z hz => by
          have hz' := Finset.mem_sdiff.mp (hN1_sub hz)
          exact mem_nbrIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_nbrIn.mp hz'.1).1, fun hU => hz'.2 (by simp [Bad1, hU])⟩, (mem_nbrIn.mp hz'.1).2⟩
        have hT1'_path : T₁'.IsPath := by simpa [T₁'] using SimpleGraph.Walk.bypass_isPath ((Q_of j).append (P_raw j))
        have hE1 := isExpansion_mono (isExpansion_path_plus_star T₁' hT1'_path hT1'sup hN1_nbr) Subset.rfl hT1'len
        obtain ⟨F₁', hF1'_sub, hF1'_exp⟩ := prop_trimming G (S \ U) _ (adj j).v₂ hE1 hD1
          (hN1_card ▸ Finset.card_le_card Finset.subset_union_right)
        have hdisj12 : Disjoint F₂' (T₁'.support.toFinset ∪ N₁) := by
          rw [Finset.disjoint_right]; intro z hz1 hz2
          rcases Finset.mem_union.mp hz1 with h1' | h1'
          · exact Finset.disjoint_left.mp hT1'F2 h1' hz2
          · exact (Finset.mem_sdiff.mp (hN1_sub h1')).2 (by simp [Bad1, hz2])
        have hdisj2A : Disjoint (T₁'.support.toFinset ∪ N₁) (adj j).A := by
          rw [Finset.disjoint_left]; intro z hz1 hzA
          rcases Finset.mem_union.mp hz1 with h1' | h1'
          · exact Finset.disjoint_left.mp hT1'A h1' hzA
          · exact (Finset.mem_sdiff.mp (hN1_sub h1')).2 (by simp [Bad1, hzA])
        exact hno_adj ⟨{
          v₁ := (adj j).v₁, F₁ := F₂', v₂ := (adj j).v₂, F₂ := F₁', A := (adj j).A
          hF₁_sub := hF2'_exp'.1, hF₂_sub := hF1'_exp.1, hA_sub := (adj j).hA_sub
          hdisj₁₂ := hdisj12.mono_right hF1'_sub
          hdisj₁A := hF2'A'
          hdisj₂A := hdisj2A.mono_left hF1'_sub
          hexp₁ := hF2'_exp', hexp₂ := hF1'_exp
          hA_card := by have := (adj j).hA_card; have := (hmA_bnd j).2; omega
          baseLen := (adj j).baseLen
          hpaths := (adj j).hpaths
        }⟩
    have hsum_card : A1_idx.card + Bad_idx.card = s_max := by
      have := Finset.card_sdiff_add_card_inter Finset.univ A1_idx
      have h1 : Finset.univ ∩ A1_idx = A1_idx := Finset.univ_inter _
      rw [h1, Finset.card_univ, Fintype.card_fin] at this
      dsimp [Bad_idx]; omega
    have hsum_r : (A1_idx.card : ℝ) + (Bad_idx.card : ℝ) = (s_max : ℝ) := by exact_mod_cast hsum_card
    linarith only [hping, hBad_lt, hsum_r, hn_18_14]
  -- Step 4: Take A1'_idx ⊆ A1_idx of size ⌈n^(1/4) / 2⌉ and find Z via cl_egg + prop_trimming!
  set s1' : ℕ := Nat.ceil (n ^ (1 / 4 : ℝ) / 2)
  have hs1'_le : s1' ≤ A1_idx.card := Nat.ceil_le.mpr hping2
  obtain ⟨A1'_idx, hA1'_sub, hA1'_card⟩ := Finset.exists_subset_card_eq hs1'_le
  have hA1'_ge : n ^ (1 / 4 : ℝ) / 2 ≤ (A1'_idx.card : ℝ) := by
    rw [hA1'_card]; exact Nat.le_ceil _
  have hA1'_le : (A1'_idx.card : ℝ) ≤ n ^ (1 / 4 : ℝ) := by
    rw [hA1'_card]
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ n ^ (1 / 4 : ℝ) / 2)
    have h18_nn : 0 ≤ n ^ (1 / 8 : ℝ) := Real.rpow_nonneg hn_pos.le _
    linarith only [hlt, hn_18_14, h18_nn]
  set W_Z : Finset V := U ∪ A1'_idx.biUnion (fun i => (adj i).A) ∪
    ball G S' (A1'_idx.biUnion (fun i => ((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A) \ L)) ℓ₀
  have hWZ_sub : W_Z ⊆ S := Finset.union_subset
    (Finset.union_subset hUS (Finset.biUnion_subset.mpr fun i _ => (adj i).hA_sub.trans Finset.sdiff_subset))
    ((ball_subset_S G _ _ _).trans Finset.sdiff_subset)
  have hWZ_card : (W_Z.card : ℝ) ≤ n ^ (1 / 2 : ℝ) := by
    set SeedZ := A1'_idx.biUnion (fun i => ((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A) \ L)
    set UA_Z := U ∪ A1'_idx.biUnion (fun i => (adj i).A)
    have hballZ : (ball G S' SeedZ ℓ₀).card ≤ SeedZ.card * (Δ + 1) ^ ℓ₀ :=
      card_ball_le_pow_maxDeg hmax_S'_in ℓ₀
    have h1 : W_Z.card ≤ UA_Z.card + SeedZ.card * (Δ + 1) ^ ℓ₀ :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hballZ _)
    have h1r : (W_Z.card : ℝ) ≤ (UA_Z.card : ℝ) + (SeedZ.card : ℝ) * (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) := by exact_mod_cast h1
    have hpow_le : (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) ≤ n ^ (1 / 6 : ℝ) := by
      have hlogΔ : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ ((k + 5 : ℕ) : ℝ) * Real.log (Real.log n) := by
        have := Real.log_le_log (by positivity) hΔ1_le_log
        rwa [Real.log_pow] at this
      have hl0_r : (ℓ₀ : ℝ) ≤ (Real.log (Real.log n)) ^ 20 := Nat.floor_le (pow_nonneg hlln_pos.le 20)
      have hexp_le : (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) ≤ Real.exp ((10 * (k + 5 : ℝ)) * (Real.log (Real.log n)) ^ 21) := by
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
        have hmul := mul_le_mul hl0_r hlogΔ
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Δ + 1 by omega))) (by positivity)
        have heq : (Real.log (Real.log n)) ^ 20 * (((k + 5 : ℕ) : ℝ) * Real.log (Real.log n)) =
            ((k + 5 : ℝ)) * (Real.log (Real.log n)) ^ 21 := by push_cast; ring
        have hnn : 0 ≤ (k + 5 : ℝ) * (Real.log (Real.log n)) ^ 21 := by positivity
        linarith only [hmul, heq, hnn]
      exact hexp_le.trans hn_exp16
    have hU_Seed : (UA_Z.card : ℝ) + (SeedZ.card : ℝ) ≤ n ^ (1 / 3 : ℝ) := by
      have hU2k : (U.card : ℝ) ≤ 200 * (Real.log n) ^ (2 * k) := by
        have hpow : (Real.log n) ^ k ≤ (Real.log n) ^ (2 * k) :=
          pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
        linarith only [hU_le, hD_le, hpow]
      have hA_bi : (A1'_idx.biUnion (fun i => (adj i).A)).card ≤ A1'_idx.card * (10 * m) := by
        calc _ ≤ ∑ i ∈ A1'_idx, (adj i).A.card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ A1'_idx, (10 * m) := Finset.sum_le_sum fun i _ => by have := (adj i).hA_card; have := (hmA_bnd i).2; omega
          _ = A1'_idx.card * (10 * m) := by rw [Finset.sum_const, smul_eq_mul]
      have hterm : ∀ i ∈ A1'_idx, (((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A) \ L).card ≤ 2 * m ^ 2 + 10 * m := fun i _ => by
        have h0 := Finset.card_le_card (Finset.sdiff_subset (s := (adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A) (t := L))
        have h1' := Finset.card_union_le ((adj i).F₁ ∪ (adj i).F₂) (adj i).A
        have h2 := Finset.card_union_le (adj i).F₁ (adj i).F₂
        have hF1 : (adj i).F₁.card = mA i ^ 2 := (adj i).hexp₁.2.2.1
        have hF2 : (adj i).F₂.card = mA i ^ 2 := (adj i).hexp₂.2.2.1
        have hA : (adj i).A.card ≤ 10 * mA i * 1 := (adj i).hA_card
        have hmA_m : mA i ≤ m := (hmA_bnd i).2
        have hsq : mA i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmA_m 2
        omega
      have hbi : SeedZ.card ≤ A1'_idx.card * (2 * m ^ 2 + 10 * m) := by
        calc SeedZ.card ≤ ∑ i ∈ A1'_idx, (((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A) \ L).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ A1'_idx, (2 * m ^ 2 + 10 * m) := Finset.sum_le_sum hterm
          _ = A1'_idx.card * (2 * m ^ 2 + 10 * m) := by rw [Finset.sum_const, smul_eq_mul]
      have hUA_le : UA_Z.card + SeedZ.card ≤ U.card + A1'_idx.card * (2 * m ^ 2 + 20 * m) := by
        have h1' := Finset.card_union_le U (A1'_idx.biUnion (fun i => (adj i).A))
        dsimp [UA_Z]; nlinarith only [h1', hA_bi, hbi]
      have hbir : (UA_Z.card : ℝ) + (SeedZ.card : ℝ) ≤ (U.card : ℝ) + (A1'_idx.card : ℝ) * (2 * (m : ℝ) ^ 2 + 20 * (m : ℝ)) := by
        exact_mod_cast hUA_le
      have h3m2 : 2 * (m : ℝ) ^ 2 + 20 * (m : ℝ) ≤ 3 * (240 / ε₁ * (Real.log n) ^ 3) ^ 2 + 10 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
        have h20 : 20 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 20 ≤ m by omega)
          nlinarith only [this]
        linarith only [hsq, h20]
      have hprod := mul_le_mul hA1'_le h3m2 (by positivity) (Real.rpow_nonneg hn_pos.le _)
      linarith only [hU2k, hbir, hprod, hn_W13]
    have h1_le_pow : (1 : ℝ) ≤ (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ Δ + 1 by omega))
    have hprod := mul_le_mul hU_Seed hpow_le (by positivity) (Real.rpow_nonneg hn_pos.le _)
    rw [← Real.rpow_add hn_pos, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num] at hprod
    have hU_le_mul : (UA_Z.card : ℝ) ≤ (UA_Z.card : ℝ) * (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_pow
    have hcomb : (UA_Z.card : ℝ) + (SeedZ.card : ℝ) * (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) ≤
        ((UA_Z.card : ℝ) + (SeedZ.card : ℝ)) * (((Δ + 1 : ℕ) : ℝ) ^ ℓ₀) := by linarith only [hU_le_mul]
    exact h1r.trans (hcomb.trans hprod)
  have hWZ_egg : (W_Z.card : ℝ) ≤ ε₁ * n / (100 * (Real.log n) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hlog_eps : 1000 / ε₁ ≤ Real.log n := by
      have h1 : Real.log (n / 64) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith only [hn_pos])
      linarith only [hn_log64, h1]
    have h100_le : 100 * (Real.log n) ^ 2 ≤ ε₁ * (Real.log n) ^ (k + 5) := by
      have h1 : 100 ≤ ε₁ * Real.log n := by
        have := (div_le_iff₀ hε₁).mp hlog_eps
        linarith only [this]
      have h2 : (Real.log n) ^ 3 ≤ (Real.log n) ^ (k + 5) :=
        pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
      have h3 : (100 : ℝ) * (Real.log n) ^ 2 ≤ (ε₁ * Real.log n) * (Real.log n) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogn_pos.le 2)
      have h4 : (ε₁ * Real.log n) * (Real.log n) ^ 2 = ε₁ * (Real.log n) ^ 3 := by ring
      have h5 : ε₁ * (Real.log n) ^ 3 ≤ ε₁ * (Real.log n) ^ (k + 5) :=
        mul_le_mul_of_nonneg_left h2 hε₁.le
      linarith only [h3, h4, h5]
    have hmul1 : (W_Z.card : ℝ) * (100 * (Real.log n) ^ 2) ≤ n ^ (1 / 2 : ℝ) * (ε₁ * (Real.log n) ^ (k + 5)) :=
      mul_le_mul hWZ_card h100_le (by positivity) (Real.rpow_nonneg hn_pos.le _)
    have hmul2 : n ^ (1 / 2 : ℝ) * (ε₁ * (Real.log n) ^ (k + 5)) = ε₁ * (n ^ (1 / 2 : ℝ) * (Real.log n) ^ (k + 5)) := by ring
    have hmul3 : ε₁ * (n ^ (1 / 2 : ℝ) * (Real.log n) ^ (k + 5)) ≤ ε₁ * n :=
      mul_le_mul_of_nonneg_left hn_W'Δ hε₁.le
    exact hmul1.trans (hmul2.le.trans hmul3)
  obtain ⟨v_Z, Z_raw, hZraw_exp, hZraw_card⟩ :=
    hegg G S W_Z d hd_egg hd_le hexp hmindeg hWZ_sub hWZ_egg
  set zSize : ℕ := 10 * m ^ 2 * D
  have hzSize_le : zSize ≤ Z_raw.card := by
    have h1 : (zSize : ℝ) ≤ 10 * (240 / ε₁ * (Real.log n) ^ 3) ^ 2 * (Real.log n) ^ k := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      have hmul := mul_le_mul hsq hD_le (Nat.cast_nonneg D) (by positivity)
      dsimp [zSize]; push_cast; linarith only [hmul]
    exact_mod_cast (h1.trans (hn_Z_25.trans hZraw_card))
  have hzSize_ge1 : 1 ≤ zSize := by dsimp [zSize]; nlinarith only [hm_ge100, hD1]
  obtain ⟨Z, hZ_sub_raw, hZ_exp_raw⟩ := prop_trimming G (S \ W_Z) Z_raw v_Z hZraw_exp hzSize_ge1 hzSize_le
  have hZ_sub_SWZ : Z ⊆ S \ W_Z := hZ_exp_raw.1
  have hZ_sub_SU : Z ⊆ S \ U := fun w hw =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hZ_sub_SWZ hw)).1,
      fun hU => (Finset.mem_sdiff.mp (hZ_sub_SWZ hw)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
  have hZ_rad_m4 : 2 * Nat.floor (50 / ε₁ * (Real.log n) ^ 3) ≤ m / 2 := by
    have hfl : (Nat.floor (50 / ε₁ * (Real.log n) ^ 3) : ℝ) ≤ 50 / ε₁ * (Real.log n) ^ 3 :=
      Nat.floor_le (by positivity)
    have h4 : (4 * (Nat.floor (50 / ε₁ * (Real.log n) ^ 3)) : ℝ) ≤ (m : ℝ) := by
      linarith only [hfl, hm_ge_200]
    have h4n : 4 * Nat.floor (50 / ε₁ * (Real.log n) ^ 3) ≤ m := by exact_mod_cast h4
    omega
  have hZ_recenter : ∀ w ∈ Z, IsExpansion G (S \ U) Z w zSize (m / 2) := fun w hw =>
    isExpansion_mono (isExpansion_recenter hZ_exp_raw hw)
      (fun u hu => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, fun hU => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩)
      hZ_rad_m4
  -- Step 5: Filter A1'_idx to A2_idx (no ≤ m/2 path to Z in S \ (U ∪ A))!
  let HasPathToZ (i : Fin s_max) : Prop :=
    ∃ u ∈ (adj i).F₁ ∪ (adj i).F₂, ∃ z ∈ Z, ∃ p : G.Walk u z,
      p.IsPath ∧ p.length ≤ m / 2 ∧ ∀ w ∈ p.support, w ∈ S \ (U ∪ (adj i).A)
  set A2_idx : Finset (Fin s_max) := A1'_idx.filter (fun i => ¬ HasPathToZ i)
  -- Claim ping3: n^(1/4) / 4 ≤ A2_idx.card!
  have hping3 : n ^ (1 / 4 : ℝ) / 4 ≤ (A2_idx.card : ℝ) := by
    set Bad2 : Finset (Fin s_max) := A1'_idx \ A2_idx
    have hBad2_lt : (Bad2.card : ℝ) < n ^ (1 / 8 : ℝ) := by
      by_contra hge; push Not at hge
      have hex_minP2 : ∀ i ∈ Bad2, ∃ (u : V) (z : V) (p : G.Walk u z),
          u ∈ (adj i).F₁ ∪ (adj i).F₂ ∧ z ∈ Z ∧ p.IsPath ∧ p.length ≤ m / 2 ∧
          (∀ w ∈ p.support, w ∈ S \ (U ∪ (adj i).A)) ∧
          (∀ a ∈ (adj i).F₁ ∪ (adj i).F₂, ∀ b ∈ Z, ∀ q : G.Walk a b,
            q.IsPath → (∀ w ∈ q.support, w ∈ S \ (U ∪ (adj i).A)) → p.length ≤ q.length) := by
        intro i hi
        have hhas : HasPathToZ i := by
          have hi1 : i ∈ A1'_idx := (Finset.mem_sdiff.mp hi).1
          have hi2 := (Finset.mem_sdiff.mp hi).2
          simp only [A2_idx, Finset.mem_filter, hi1, true_and, not_not] at hi2
          exact hi2
        have hex_len : ∃ len, ∃ u ∈ (adj i).F₁ ∪ (adj i).F₂, ∃ z ∈ Z, ∃ p : G.Walk u z,
            p.IsPath ∧ p.length = len ∧ ∀ w ∈ p.support, w ∈ S \ (U ∪ (adj i).A) := by
          rcases hhas with ⟨u, hu, z, hz, p, hp, _, hsup⟩
          exact ⟨p.length, u, hu, z, hz, p, hp, rfl, hsup⟩
        let mlen := Nat.find hex_len
        obtain ⟨u, hu, z, hz, p, hp, hplen, hsup⟩ := Nat.find_spec hex_len
        have hmlen_le : mlen ≤ m / 2 := by
          rcases hhas with ⟨u0, hu0, z0, hz0, p0, hp0, hlen0, hsup0⟩
          exact (Nat.find_min' hex_len ⟨u0, hu0, z0, hz0, p0, hp0, rfl, hsup0⟩).trans hlen0
        refine ⟨u, z, p, hu, hz, hp, hplen.le.trans hmlen_le, hsup, ?_⟩
        intro a ha b hb q hq hqsup
        rw [hplen]
        exact Nat.find_min' hex_len ⟨a, ha, b, hb, q, hq, rfl, hqsup⟩
      let u_st (i : Fin s_max) : V := if hi : i ∈ Bad2 then (hex_minP2 i hi).choose else (adj i).v₁
      let z_end (i : Fin s_max) : V := if hi : i ∈ Bad2 then (hex_minP2 i hi).choose_spec.choose else (adj i).v₁
      let P_raw (i : Fin s_max) : G.Walk (u_st i) (z_end i) :=
        if hi : i ∈ Bad2 then
          walkCast (by simp [u_st, hi]) (by simp [z_end, hi]) (hex_minP2 i hi).choose_spec.choose_spec.choose
        else walkCast (by simp [u_st, hi]) (by simp [z_end, hi]) (.nil : G.Walk (adj i).v₁ (adj i).v₁)
      have hP_spec : ∀ i ∈ Bad2,
          u_st i ∈ (adj i).F₁ ∪ (adj i).F₂ ∧ z_end i ∈ Z ∧ (P_raw i).IsPath ∧ (P_raw i).length ≤ m / 2 ∧
          (∀ w ∈ (P_raw i).support, w ∈ S \ (U ∪ (adj i).A)) ∧
          (∀ a ∈ (adj i).F₁ ∪ (adj i).F₂, ∀ b ∈ Z, ∀ q : G.Walk a b,
            q.IsPath → (∀ w ∈ q.support, w ∈ S \ (U ∪ (adj i).A)) → (P_raw i).length ≤ q.length) := by
        intro i hi
        have hs := (hex_minP2 i hi).choose_spec.choose_spec.choose_spec
        simpa [u_st, z_end, P_raw, hi] using hs
      let adj_o (i : Fin s_max) : IsAdjuster G (S \ U) (mA i ^ 2) (mA i) 1 :=
        if u_st i ∈ (adj i).F₁ then adj i else isAdjuster_swap (adj i)
      have hadjo_union : ∀ i, (adj_o i).F₁ ∪ (adj_o i).F₂ = (adj i).F₁ ∪ (adj i).F₂ := fun i => by
        dsimp [adj_o]; split_ifs; rfl; exact Finset.union_comm _ _
      have hadjo_A : ∀ i, (adj_o i).A = (adj i).A := fun i => by dsimp [adj_o]; split_ifs <;> rfl
      have hust_F1 : ∀ i ∈ Bad2, u_st i ∈ (adj_o i).F₁ := fun i hi => by
        dsimp [adj_o]; split_ifs with h1
        · exact h1
        · exact (Finset.mem_union.mp (hP_spec i hi).1).resolve_left h1
      have hex_Q : ∀ i ∈ Bad2, ∃ Q : G.Walk (adj_o i).v₁ (u_st i),
          Q.IsPath ∧ Q.length ≤ mA i ∧ ∀ w ∈ Q.support, w ∈ (adj_o i).F₁ := fun i hi => by
        obtain ⟨a, ha, Q, hQp, hQlen, hQsup⟩ :=
          (mem_ball_iff_exists_path G (adj_o i).F₁ {(adj_o i).v₁} (mA i) (u_st i)).mp
            ((adj_o i).hexp₁.2.2.2 (hust_F1 i hi))
        have hav : a = (adj_o i).v₁ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
        subst a; exact ⟨Q, hQp, hQlen, hQsup⟩
      let Q_of (i : Fin s_max) : G.Walk (adj_o i).v₁ (u_st i) :=
        if hi : i ∈ Bad2 then (hex_Q i hi).choose
        else walkCast (by simp [adj_o, u_st, hi, (adj i).hexp₁.2.1]) (by simp [u_st, hi]) (.nil : G.Walk (adj i).v₁ (adj i).v₁)
      have hQ_spec : ∀ i ∈ Bad2, (Q_of i).IsPath ∧ (Q_of i).length ≤ mA i ∧
          ∀ w ∈ (Q_of i).support, w ∈ (adj_o i).F₁ := fun i hi => by
        simpa [Q_of, hi] using (hex_Q i hi).choose_spec
      let As (i : Fin s_max) : Finset V := (adj_o i).F₂
      let Bs (i : Fin s_max) : Finset V := (adj_o i).A ∪ (Q_of i).support.toFinset
      let Cs (i : Fin s_max) : Finset V := (P_raw i).support.toFinset
      have hP_disj_As : ∀ i ∈ Bad2, Disjoint (P_raw i).support.toFinset (As i) := by
        intro i hi
        rw [Finset.disjoint_left]; intro w hwP hwA
        have hwP' : w ∈ (P_raw i).support := List.mem_toFinset.mp hwP
        have hspec := SimpleGraph.Walk.take_spec (P_raw i) hwP'
        have hsum : ((P_raw i).takeUntil w hwP').length + ((P_raw i).dropUntil w hwP').length = (P_raw i).length := by
          rw [← SimpleGraph.Walk.length_append, hspec]
        have hmin_le := (hP_spec i hi).2.2.2.2.2 w (by rw [← hadjo_union i]; exact Finset.mem_union_right _ hwA)
          (z_end i) (hP_spec i hi).2.1 ((P_raw i).dropUntil w hwP')
          ((hP_spec i hi).2.2.1.dropUntil hwP')
          (fun z hz => (hP_spec i hi).2.2.2.2.1 z (SimpleGraph.Walk.support_dropUntil_subset_support _ hwP' hz))
        have hlen0 : ((P_raw i).takeUntil w hwP').length = 0 := by omega
        have hwu : u_st i = w := eq_of_walk_length_eq_zero _ hlen0
        exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ (hust_F1 i hi) (hwu ▸ hwA)
      -- By A1_idx property, ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ is disjoint from L!
      have hball_sub_S' : ∀ i ∈ Bad2,
          ball G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ ⊆ ball G S' ((adj i).F₁ ∪ (adj i).F₂) ℓ₀ := by
        intro i hi z hz
        have hi_A1 : i ∈ A1_idx := hA1'_sub (Finset.mem_sdiff.mp hi).1
        have hnoL : ¬ HasPathToL i := (Finset.mem_filter.mp hi_A1).2
        obtain ⟨a, ha, p, hp, hplen, hpsup⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ Bs i ∪ Cs i)) (As i) ℓ₀ z).mp hz
        have haF : a ∈ (adj i).F₁ ∪ (adj i).F₂ := by rw [← hadjo_union i]; exact Finset.mem_union_right _ (Finset.mem_inter.mp ha).1
        rw [mem_ball_iff_exists_path]
        refine ⟨a, Finset.mem_inter.mpr ⟨haF, hadj_S' i haF⟩, p, hp, hplen, fun w hw => ?_⟩
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hpsup w hw)).1, fun hwL => hnoL ?_⟩
        refine ⟨a, haF, w, Finset.mem_sdiff.mpr ⟨hwL, fun hU => (Finset.mem_sdiff.mp (hpsup w hw)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩,
          p.takeUntil w hw, hp.takeUntil hw, (SimpleGraph.Walk.length_takeUntil_le_length p hw).trans hplen, fun y hy => ?_⟩
        have hy' := Finset.mem_sdiff.mp (hpsup y (SimpleGraph.Walk.support_takeUntil_subset_support p hw hy))
        refine Finset.mem_sdiff.mpr ⟨hy'.1, ?_⟩
        rw [Finset.mem_union]; rintro (hU | hA)
        · exact hy'.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))
        · exact hy'.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hadjo_A i ▸ hA))))
      have hU_nb : (U.card : ℝ) ≤ Real.exp ((Real.log (Real.log n)) ^ 2) :=
        (by linarith only [hU_le, hD_le] : (U.card : ℝ) ≤ 10 * (Real.log n) ^ k).trans hn_U_nb
      obtain ⟨j, hj_bad2, hj_big⟩ :=
        hnb G S U Bad2 As Bs Cs d hd_nb hd_le hexp hmindeg hUS hU_nb hge
          (fun i hi => by
            refine ⟨(adj_o i).hF₂_sub, Finset.union_subset (adj_o i).hA_sub
              (fun w hw => (adj_o i).hF₁_sub ((hQ_spec i hi).2.2 w (List.mem_toFinset.mp hw))), ?_⟩
            intro w hw
            have h1 := (hP_spec i hi).2.2.2.2.1 w (List.mem_toFinset.mp hw)
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hU => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hU)⟩)
          (fun i hi => by
            rw [Finset.disjoint_left]; intro w hwBC hwA
            rcases Finset.mem_union.mp hwBC with hwB | hwC
            · rcases Finset.mem_union.mp hwB with hwA' | hwQ
              · exact Finset.disjoint_left.mp (adj_o i).hdisj₂A hwA hwA'
              · exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ ((hQ_spec i hi).2.2 w (List.mem_toFinset.mp hwQ)) hwA
            · exact Finset.disjoint_left.mp (hP_disj_As i hi) hwC hwA)
          (fun i _ => by
            dsimp [As]; rw [(adj_o i).hexp₂.2.2.1]
            have h1 : (M₀ : ℝ) ^ 2 ≤ (mA i : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hmA_bnd i).1) 2
            have h2 := (hM0_prop (M₀ : ℝ) hM0_ge_r).1
            push_cast; exact ((le_max_left _ _).trans h2).trans h1)
          (fun i hi => by
            dsimp [As]; rw [(adj_o i).hexp₂.2.2.1]
            have hBc : (Bs i).card ≤ 11 * mA i + 1 := by
              have b := Finset.card_union_le (adj_o i).A (Q_of i).support.toFinset
              have c := (adj_o i).hA_card
              have d' := List.toFinset_card_le (Q_of i).support
              rw [SimpleGraph.Walk.length_support] at d'
              have e := (hQ_spec i hi).2.1
              dsimp [Bs]; omega
            have hBr : ((Bs i).card : ℝ) ≤ 20 * (mA i : ℝ) + 2 := by
              have : (Bs i).card ≤ 20 * mA i + 2 := by omega
              exact_mod_cast this
            have hM := (hM0_prop (mA i : ℝ) (hM0_ge_r.trans (by exact_mod_cast (hmA_bnd i).1))).2.1
            push_cast; exact hBr.trans hM)
          (fun i hi => by
            refine hasLimitedContact_four_of_shortest_path (F₁ := (adj_o i).F₁) (P_raw i) ?_ ?_ Subset.rfl ?_
              (hP_spec i hi).2.1 (hP_spec i hi).2.2.2.2.1
            · intro w hw; simp only [Bs, Finset.mem_sdiff, Finset.mem_union] at hw ⊢
              exact ⟨hw.1, by rintro (hU | hA); exact hw.2 (Or.inl hU); exact hw.2 (Or.inr (Or.inl (hadjo_A i ▸ hA)))⟩
            · intro w hw; simp only [Bs, Finset.mem_sdiff, Finset.mem_union]
              refine ⟨(Finset.mem_sdiff.mp ((adj_o i).hF₂_sub hw)).1, ?_⟩
              rintro (hU | (hA | hQ))
              · exact (Finset.mem_sdiff.mp ((adj_o i).hF₂_sub hw)).2 hU
              · exact Finset.disjoint_left.mp (adj_o i).hdisj₂A hw hA
              · exact Finset.disjoint_left.mp (adj_o i).hdisj₁₂ ((hQ_spec i hi).2.2 w (List.mem_toFinset.mp hQ)) hw
            · intro a ha b hb q hq hqsup
              rw [hadjo_union i] at ha
              exact (hP_spec i hi).2.2.2.2.2 a ha b hb q hq hqsup)
          (fun i hi v hv => by
            have hvS' := hball_sub_S' i hi hv
            have hv_notU1L : v ∉ U₁ \ L := Finset.disjoint_left.mp (hadj_U1 i)
              (ball_mono_radius G S' _ (by omega) hvS')
            have hv_notL : v ∉ L := (Finset.mem_sdiff.mp (ball_subset_S G S' _ _ hvS')).2
            have hv_notU0 : v ∉ U₀ := fun hU0 => hv_notU1L (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hU0, hv_notL⟩)
            have hvSU : v ∈ S \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hv)).1,
              fun hU => (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hv)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
            have hlt : ((nbrIn G U v).card : ℝ) < d / 2 := by
              by_contra hge'; push Not at hge'
              exact hv_notU0 (Finset.mem_filter.mpr ⟨hvSU, hge'⟩)
            nlinarith only [hlt, hε₂_lt, hd_pos])
          (fun i hi j' hj' hij =>
            (hadj_disj i j' hij).mono
              ((hball_sub_S' i hi).trans (ball_mono_radius G S' _ (by omega)))
              ((hball_sub_S' j' hj').trans (ball_mono_radius G S' _ (by omega))))
      -- Now build (D, 2*m, 1)-adjuster from B_big (trimmed to F₂') and Q_j ++ P_j ++ Z (trimmed to F₁')!
      set B_big : Finset V := ball G (S \ (U ∪ Bs j ∪ Cs j)) (As j) ℓ₀
      have hD_le_Bbig : D ≤ B_big.card := by
        have h1 : (Real.log n) ^ k ≤ (Real.log n) ^ k_nb :=
          pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by dsimp [k_nb]; omega)
        exact_mod_cast (hD_le.trans (h1.trans hj_big))
      have hBbig_exp : IsExpansion G (S \ U) B_big (adj_o j).v₂ B_big.card (2 * m) := by
        have hBbig_sub : B_big ⊆ S \ U := (ball_subset_S G _ _ _).trans (by
          intro w hw; simp only [Finset.mem_sdiff, Finset.mem_union] at hw ⊢
          exact ⟨hw.1, fun hU => hw.2 (Or.inl (Or.inl hU))⟩)
        have hAs_sub_Bbig : As j ⊆ B_big := by
          intro w hw
          refine ball_mono_radius G _ _ (Nat.zero_le _) (Finset.mem_inter.mpr ⟨hw, ?_⟩)
          simp only [Bs, Cs, Finset.mem_sdiff, Finset.mem_union]
          refine ⟨(Finset.mem_sdiff.mp ((adj_o j).hF₂_sub hw)).1, ?_⟩
          rintro ((hU | (hA | hQ)) | hwC)
          · exact (Finset.mem_sdiff.mp ((adj_o j).hF₂_sub hw)).2 hU
          · exact Finset.disjoint_left.mp (adj_o j).hdisj₂A hw hA
          · exact Finset.disjoint_left.mp (adj_o j).hdisj₁₂ ((hQ_spec j hj_bad2).2.2 w (List.mem_toFinset.mp hQ)) hw
          · exact Finset.disjoint_left.mp (hP_disj_As j hj_bad2) hwC hw
        refine ⟨hBbig_sub, hAs_sub_Bbig (adj_o j).hexp₂.2.1, rfl, ?_⟩
        intro w hw
        have hw1 : w ∈ ball G B_big (As j) ℓ₀ := ball_subset_ball_self G _ _ ℓ₀ hw
        have hAs_in : As j ⊆ ball G B_big {(adj_o j).v₂} (mA j) :=
          ((adj_o j).hexp₂.2.2.2).trans (ball_mono_S hAs_sub_Bbig (mA j))
        have hw2 := ball_mono_A hAs_in ℓ₀ hw1
        rw [← ball_add] at hw2
        have := (hmA_bnd j).2
        exact ball_mono_radius G B_big {(adj_o j).v₂} (by omega) hw2
      obtain ⟨F₂', hF2'_sub, hF2'_exp⟩ := prop_trimming G (S \ U) B_big (adj_o j).v₂ hBbig_exp hD1 hD_le_Bbig
      -- Notice B_big is disjoint from Z (since j ∈ A1'_idx and Z ⊆ S \ W_Z)!
      have hBbig_disj_Z : Disjoint B_big Z := by
        rw [Finset.disjoint_left]; intro w hwB hwZ
        have hwS' : w ∈ ball G S' ((adj j).F₁ ∪ (adj j).F₂) ℓ₀ := hball_sub_S' j hj_bad2 hwB
        have hsub_seed : (adj j).F₁ ∪ (adj j).F₂ ⊆ A1'_idx.biUnion (fun i => ((adj i).F₁ ∪ (adj i).F₂ ∪ (adj i).A) \ L) := by
          intro y hy
          exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_sdiff.mp hj_bad2).1,
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hy, (Finset.mem_sdiff.mp (hadj_S' j hy)).2⟩⟩
        have hwWZ : w ∈ W_Z := Finset.mem_union_right _ (ball_mono_A hsub_seed ℓ₀ hwS')
        exact (Finset.mem_sdiff.mp (hZ_sub_SWZ hwZ)).2 hwWZ
      -- Also Z is disjoint from (adj_o j).A (since Z ⊆ S \ W_Z and A \ L ⊆ W_Z and Z ⊆ S \ W_Z — wait: could Z hit A ∩ L?)
      -- WAIT A SECOND!! CHECK THIS!! Could Z intersect (adj_o j).A ∩ L?!
      -- Wait: in P_raw j, P_raw j avoids (adj j).A, and (adj j).A might contain vertices in L!
      -- Does Z avoid (adj j).A ∩ L?!
      -- Let's check: Z_raw came from `cl_egg` with forbidden set `W_Z = U ∪ ball G S' (...) ℓ₀`!
      -- If we ALSO include `A1'_idx.biUnion (fun i => (adj i).A)` in `W_Z` (size ≤ n^(1/3), doesn't affect `|W_Z| ≤ n^(1/2)` AT ALL!),
      -- THEN `Z` IS 100% DISJOINT FROM `(adj i).A` FOR EVERY `i ∈ A1'_idx`!!
      -- OMG!! WHAT A CATCH!! Let's check: `Z ⊆ S \ W_Z`, so putting `A1'_idx.biUnion (fun i => (adj i).A)` into `W_Z` makes `Disjoint Z (adj j).A` a 1-LINER!
      -- (We'll include `A1'_idx.biUnion (fun i => (adj i).A)` in `W_Z` right above — wait, let's check here assuming it's in `W_Z`!)
      let T₁ : G.Walk (adj_o j).v₁ (z_end j) := ((Q_of j).append (P_raw j)).bypass
      have hT1_sup : ∀ w ∈ T₁.support, w ∈ S \ U := fun w hw => by
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with hQ | hP
        · exact (adj_o j).hF₁_sub ((hQ_spec j hj_bad2).2.2 w hQ)
        · have h1 := (hP_spec j hj_bad2).2.2.2.2.1 w hP
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, fun hU => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ hU)⟩
      have hT1Z_exp : IsExpansion G (S \ U) (T₁.support.toFinset ∪ Z) (adj_o j).v₁ (T₁.support.toFinset ∪ Z).card (2 * m) := by
        have hpu := isExpansion_path_union T₁ (SimpleGraph.Walk.bypass_isPath _) hT1_sup (hZ_recenter (z_end j) (hP_spec j hj_bad2).2.1)
        have hlen : T₁.length + m / 2 ≤ 2 * m := by
          have h1 : T₁.length ≤ (Q_of j).length + (P_raw j).length :=
            (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
          have := (hQ_spec j hj_bad2).2.1; have := (hP_spec j hj_bad2).2.2.2.1; have := (hmA_bnd j).2; omega
        exact isExpansion_mono hpu Subset.rfl hlen
      have hD_le_T1Z : D ≤ (T₁.support.toFinset ∪ Z).card := by
        have h1 : D ≤ zSize := by
          dsimp [zSize]
          have hm2 : 1 ≤ 10 * m ^ 2 := by
            have : 1 ≤ m ^ 2 := one_le_pow₀ (by omega)
            omega
          exact Nat.le_mul_of_pos_left D (by omega)
        exact h1.trans (hZ_exp_raw.2.2.1 ▸ Finset.card_le_card Finset.subset_union_right)
      obtain ⟨F₁', hF1'_sub, hF1'_exp⟩ := prop_trimming G (S \ U) _ (adj_o j).v₁ hT1Z_exp hD1 hD_le_T1Z
      have hT1Z_disj_Bbig : Disjoint (T₁.support.toFinset ∪ Z) B_big := by
        rw [Finset.disjoint_left]; intro w hw1 hwB
        rcases Finset.mem_union.mp hw1 with hwT | hwZ
        · have hw' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hwT)
          have hnot := (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hwB)).2
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hQ | hP
          · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hQ))))
          · exact hnot (Finset.mem_union_right _ (List.mem_toFinset.mpr hP))
        · exact Finset.disjoint_left.mp hBbig_disj_Z hwB hwZ
      have hBbig_disj_A : Disjoint B_big (adj_o j).A := by
        rw [Finset.disjoint_left]; intro w hwB hwA
        exact (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hwB)).2
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hwA)))
      have hT1Z_disj_A : Disjoint (T₁.support.toFinset ∪ Z) (adj_o j).A := by
        rw [Finset.disjoint_left]; intro w hw1 hwA
        rcases Finset.mem_union.mp hw1 with hwT | hwZ
        · have hw' := SimpleGraph.Walk.support_bypass_subset_support _ (List.mem_toFinset.mp hwT)
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hQ | hP
          · exact Finset.disjoint_left.mp (adj_o j).hdisj₁A ((hQ_spec j hj_bad2).2.2 w hQ) hwA
          · exact (Finset.mem_sdiff.mp ((hP_spec j hj_bad2).2.2.2.2.1 w hP)).2 (Finset.mem_union_right _ (hadjo_A j ▸ hwA))
        · have hwWZ : w ∈ W_Z := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_sdiff.mp hj_bad2).1, hadjo_A j ▸ hwA⟩))
          exact (Finset.mem_sdiff.mp (hZ_sub_SWZ hwZ)).2 hwWZ
      exact hno_adj ⟨{
        v₁ := (adj_o j).v₁, F₁ := F₁', v₂ := (adj_o j).v₂, F₂ := F₂', A := (adj_o j).A
        hF₁_sub := hF1'_exp.1, hF₂_sub := hF2'_exp.1, hA_sub := (adj_o j).hA_sub
        hdisj₁₂ := hT1Z_disj_Bbig.mono hF1'_sub hF2'_sub
        hdisj₁A := hT1Z_disj_A.mono_left hF1'_sub
        hdisj₂A := hBbig_disj_A.mono_left hF2'_sub
        hexp₁ := hF1'_exp, hexp₂ := hF2'_exp
        hA_card := by have := (adj_o j).hA_card; have := (hmA_bnd j).2; omega
        baseLen := (adj_o j).baseLen
        hpaths := (adj_o j).hpaths
      }⟩
    have hsum_card : A2_idx.card + Bad2.card = A1'_idx.card := by
      have := Finset.card_sdiff_add_card_inter A1'_idx A2_idx
      have h1 : A1'_idx ∩ A2_idx = A2_idx := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [h1] at this; dsimp [Bad2]; omega
    have hsum_r : (A2_idx.card : ℝ) + (Bad2.card : ℝ) = (A1'_idx.card : ℝ) := by exact_mod_cast hsum_card
    linarith only [hA1'_ge, hBad2_lt, hsum_r, hn_18_14]
  -- Step 6: Final contradiction from A2_idx via lem_newbit_other + new_connect!
  have hA2_ge_18 : n ^ (1 / 8 : ℝ) ≤ (A2_idx.card : ℝ) := by linarith only [hping3, hn_18_14]
  let As2 (i : Fin s_max) : Finset V := (adj i).F₁ ∪ (adj i).F₂
  let Bs2 (i : Fin s_max) : Finset V := (adj i).A
  let Cs2 (_ : Fin s_max) : Finset V := ∅
  have hball2_sub_S' : ∀ i ∈ A2_idx,
      ball G (S \ (U ∪ Bs2 i ∪ Cs2 i)) (As2 i) ℓ₀ ⊆ ball G S' ((adj i).F₁ ∪ (adj i).F₂) ℓ₀ := by
    intro i hi z hz
    have hi_A1 : i ∈ A1_idx := hA1'_sub (Finset.mem_filter.mp hi).1
    have hnoL : ¬ HasPathToL i := (Finset.mem_filter.mp hi_A1).2
    obtain ⟨a, ha, p, hp, hplen, hpsup⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ Bs2 i ∪ Cs2 i)) (As2 i) ℓ₀ z).mp hz
    have haF : a ∈ (adj i).F₁ ∪ (adj i).F₂ := (Finset.mem_inter.mp ha).1
    rw [mem_ball_iff_exists_path]
    refine ⟨a, Finset.mem_inter.mpr ⟨haF, hadj_S' i haF⟩, p, hp, hplen, fun w hw => ?_⟩
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hpsup w hw)).1, fun hwL => hnoL ?_⟩
    refine ⟨a, haF, w, Finset.mem_sdiff.mpr ⟨hwL, fun hU => (Finset.mem_sdiff.mp (hpsup w hw)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩,
      p.takeUntil w hw, hp.takeUntil hw, (SimpleGraph.Walk.length_takeUntil_le_length p hw).trans hplen, fun y hy => ?_⟩
    have hy' := Finset.mem_sdiff.mp (hpsup y (SimpleGraph.Walk.support_takeUntil_subset_support p hw hy))
    exact Finset.mem_sdiff.mpr ⟨hy'.1, fun hUA => hy'.2 (Finset.mem_union_left _ hUA)⟩
  have hU_nb : (U.card : ℝ) ≤ Real.exp ((Real.log (Real.log n)) ^ 2) :=
    (by linarith only [hU_le, hD_le] : (U.card : ℝ) ≤ 10 * (Real.log n) ^ k).trans hn_U_nb
  obtain ⟨j, hj_A2, hj_big⟩ :=
    hnb G S U A2_idx As2 Bs2 Cs2 d hd_nb hd_le hexp hmindeg hUS hU_nb hA2_ge_18
      (fun i _ => ⟨Finset.union_subset (adj i).hF₁_sub (adj i).hF₂_sub, (adj i).hA_sub, Finset.empty_subset _⟩)
      (fun i _ => by
        rw [Finset.union_empty, Finset.disjoint_union_right]
        exact ⟨(adj i).hdisj₁A.symm, (adj i).hdisj₂A.symm⟩)
      (fun i _ => by
        have hc : (As2 i).card = 2 * mA i ^ 2 := by
          dsimp [As2]; rw [Finset.card_union_of_disjoint (adj i).hdisj₁₂, (adj i).hexp₁.2.2.1, (adj i).hexp₂.2.2.1]; ring
        rw [hc]
        have h1 : (M₀ : ℝ) ^ 2 ≤ (mA i : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hmA_bnd i).1) 2
        have h2 := (hM0_prop (M₀ : ℝ) hM0_ge_r).1
        push_cast; nlinarith only [h1, h2, le_max_left d_nb (Real.exp 20)])
      (fun i _ => by
        have hc : (As2 i).card = 2 * mA i ^ 2 := by
          dsimp [As2]; rw [Finset.card_union_of_disjoint (adj i).hdisj₁₂, (adj i).hexp₁.2.2.1, (adj i).hexp₂.2.2.1]; ring
        rw [hc]
        have hB : ((Bs2 i).card : ℝ) ≤ 20 * (mA i : ℝ) + 2 := by
          have : (adj i).A.card ≤ 20 * mA i + 2 := by have := (adj i).hA_card; omega
          exact_mod_cast this
        have hM := (hM0_prop (mA i : ℝ) (hM0_ge_r.trans (by exact_mod_cast (hmA_bnd i).1))).2.1
        have hmono := div_log_pow_ten_mono
          ((le_max_right d_nb (Real.exp 20)).trans ((hM0_prop (mA i : ℝ) (hM0_ge_r.trans (by exact_mod_cast (hmA_bnd i).1))).1))
          (by nlinarith only [sq_nonneg (mA i : ℝ)] : (mA i : ℝ) ^ 2 ≤ 2 * (mA i : ℝ) ^ 2)
        push_cast; exact hB.trans (hM.trans hmono))
      (fun i _ => hasLimitedContact_empty _ _ _ 4)
      (fun i hi v hv => by
        have hvS' := hball2_sub_S' i hi hv
        have hv_notU1L : v ∉ U₁ \ L := Finset.disjoint_left.mp (hadj_U1 i)
          (ball_mono_radius G S' _ (by omega) hvS')
        have hv_notL : v ∉ L := (Finset.mem_sdiff.mp (ball_subset_S G S' _ _ hvS')).2
        have hv_notU0 : v ∉ U₀ := fun hU0 => hv_notU1L (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hU0, hv_notL⟩)
        have hvSU : v ∈ S \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hv)).1,
          fun hU => (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hv)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hU))⟩
        have hlt : ((nbrIn G U v).card : ℝ) < d / 2 := by
          by_contra hge'; push Not at hge'
          exact hv_notU0 (Finset.mem_filter.mpr ⟨hvSU, hge'⟩)
        nlinarith only [hlt, hε₂_lt, hd_pos])
      (fun i hi j' hj' hij =>
        (hadj_disj i j' hij).mono
          ((hball2_sub_S' i hi).trans (ball_mono_radius G S' _ (by omega)))
          ((hball2_sub_S' j' hj').trans (ball_mono_radius G S' _ (by omega))))
  -- Connect B_fin := ball G (S \ (U ∪ (adj j).A)) (As2 j) ℓ₀ to Z avoiding U ∪ (adj j).A via new_connect!
  set B_fin : Finset V := ball G (S \ (U ∪ Bs2 j ∪ Cs2 j)) (As2 j) ℓ₀
  have hBfin_ge : (zSize : ℝ) ≤ (B_fin.card : ℝ) := by
    have h1 : (zSize : ℝ) ≤ 10 * (240 / ε₁ * (Real.log n) ^ 3) ^ 2 * (Real.log n) ^ k := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      have hmul := mul_le_mul hsq hD_le (Nat.cast_nonneg D) (by positivity)
      dsimp [zSize]; push_cast; linarith only [hmul]
    exact h1.trans (hn_Z_nb.trans hj_big)
  have hZ_card_ge : (zSize : ℝ) ≤ (Z.card : ℝ) := by rw [hZ_exp_raw.2.2.1]
  have hUA_sdiff : U ∪ (adj j).A ⊆ S \ (B_fin ∪ Z) := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_union.mp hw with hU | hA
      · exact hUS hU
      · exact (Finset.mem_sdiff.mp ((adj j).hA_sub hA)).1
    · rintro (hB | hZ)
      · exact (Finset.mem_sdiff.mp (ball_subset_S G _ _ _ hB)).2 (Finset.mem_union_left _ hw)
      · rcases Finset.mem_union.mp hw with hU | hA
        · exact (Finset.mem_sdiff.mp (hZ_sub_SU hZ)).2 hU
        · exact (Finset.mem_sdiff.mp (hZ_sub_SWZ hZ)).2 (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_filter.mp hj_A2).1, hA⟩)))
  have hUA_conn : ((U ∪ (adj j).A).card : ℝ) * (Real.log n) ^ 3 ≤ 10 * (zSize : ℝ) := by
    have h1 : (U ∪ (adj j).A).card ≤ U.card + (adj j).A.card := Finset.card_union_le _ _
    have hAc : (adj j).A.card ≤ 10 * m := by have := (adj j).hA_card; have := (hmA_bnd j).2; omega
    have hU_nat : U.card ≤ 10 * D := by exact_mod_cast hU_le
    have h1r : ((U ∪ (adj j).A).card : ℝ) ≤ 10 * (D : ℝ) + 10 * (m : ℝ) := by
      exact_mod_cast (show (U ∪ (adj j).A).card ≤ 10 * D + 10 * m by omega)
    have h2 : (10 * (D : ℝ) + 10 * (m : ℝ)) * (Real.log n) ^ 3 ≤ 20 * (m : ℝ) ^ 2 * (D : ℝ) := by
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have h1' : 10 * (D : ℝ) + 10 * (m : ℝ) ≤ 20 * (m : ℝ) * (D : ℝ) := by nlinarith only [hD1r, hm1r]
      have hmul := mul_le_mul h1' hm_ge_log3 (by positivity) (by positivity)
      have heq : 20 * (m : ℝ) * (D : ℝ) * (m : ℝ) = 20 * (m : ℝ) ^ 2 * (D : ℝ) := by ring
      linarith only [hmul, heq]
    have hz_eq : 10 * (zSize : ℝ) = 100 * (m : ℝ) ^ 2 * (D : ℝ) := by dsimp [zSize]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_right h1r (pow_nonneg hlogn_pos.le 3)
    have hnn : 0 ≤ (m : ℝ) ^ 2 * (D : ℝ) := by positivity
    linarith only [hmul, h2, hz_eq, hnn]
  obtain ⟨u_b, hu_b, z_b, hz_b, R_fin, _, hRfin_len, hRfin_sup⟩ :=
    hconn G S B_fin Z (U ∪ (adj j).A) d (zSize : ℝ) hd_conn hd_le (by exact_mod_cast hzSize_ge1) hexp
      (fun v hv => by linarith only [hmindeg v hv])
      ((ball_subset_S G _ _ _).trans Finset.sdiff_subset) (hZ_sub_SU.trans Finset.sdiff_subset)
      hUA_sdiff hBfin_ge hZ_card_ge hUA_conn
  obtain ⟨u_start, hu_start, P_pre, _, hPpre_len, hPpre_sup⟩ :=
    (mem_ball_iff_exists_path G (S \ (U ∪ Bs2 j ∪ Cs2 j)) (As2 j) ℓ₀ u_b).mp hu_b
  let P_tot : G.Walk u_start z_b := (P_pre.append R_fin).bypass
  have hPtot_len : P_tot.length ≤ m / 2 := by
    have h1 : P_tot.length ≤ P_pre.length + R_fin.length :=
      (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
    have hR_m4 : R_fin.length ≤ m / 4 := by
      have h4 : 4 * (40 / ε₁ * (Real.log n) ^ 3) ≤ (m : ℝ) := by linarith only [hm_ge_200]
      have h4r : (4 * R_fin.length : ℝ) ≤ (m : ℝ) := by linarith only [hRfin_len, h4]
      have h4n : 4 * R_fin.length ≤ m := by exact_mod_cast h4r
      omega
    omega
  have hPtot_sup : ∀ w ∈ P_tot.support, w ∈ S \ (U ∪ (adj j).A) := fun w hw => by
    have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
    rcases hw' with h1 | h2
    · have h1' := Finset.mem_sdiff.mp (hPpre_sup w h1)
      exact Finset.mem_sdiff.mpr ⟨h1'.1, fun hUA => h1'.2 (Finset.mem_union_left _ hUA)⟩
    · exact hRfin_sup w h2
  exact (Finset.mem_filter.mp hj_A2).2
    ⟨u_start, (Finset.mem_inter.mp hu_start).1, z_b, hz_b, P_tot, SimpleGraph.Walk.bypass_isPath _, hPtot_len, hPtot_sup⟩

end LemRobustAdj

end Jsp0083
