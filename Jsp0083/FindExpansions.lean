import Jsp0083.LargeExpansions
import Jsp0083.ShortestCycle

/-!
# JSP-000083: Finding Disjoint Vertex Expansions Avoiding a Shortest Cycle
(Liu–Montgomery 2023, Lemma 3.11; MMPS26 Lemma A.7)

Proves unconditionally (without requiring bipartiteness):
- `hasLimitedContact_ball1_of_singleton`: `{x}` has `K`-limited contact ⇒ `B¹(x)` has `2K`-limited contact.
- `card_nbrSet_ball_inter_cycle_le`: `|N_S(B^{i-1}_{S\Z}(v)) ∩ C| ≤ 5 * i` for a shortest cycle `C ⊆ Z`.
- `card_ball_le_pow_maxDeg`: `|ball G S' A r| ≤ |A| * (Δ + 1)^r` when `Δ(G[S']) ≤ Δ`.
- `shortest_cycle_length_le_two_log`: `c.length ≤ 2 * log |S|` when `δ(G[S]) ≥ d - 1` (`d ≥ 100`).
- `lem_expansion` (Lemma 3.11 / A.7): finding `k_vert × k_vert` disjoint `(D_{i,j}, 5m)`-expansions
  around distinct vertices `x_1, ..., x_{k_vert}` avoiding a shortest cycle `C`.
-/

open Finset Function Filter

namespace Jsp0083

section ExpansionHelpers

variable {V : Type*} [DecidableEq V]

/-- If `{x}` has `K`-limited contact with `Z` in `S`, then `ball G (S \ Z) {x} 1` has
`2 * K`-limited contact with `Z` in `S`. -/
lemma hasLimitedContact_ball1_of_singleton {G : SimpleGraph V} {S Z : Finset V} {x : V} {K : ℕ}
    (hlim : HasLimitedContact G S {x} Z K) :
    HasLimitedContact G S (ball G (S \ Z) {x} 1) Z (2 * K) := by
  intro i hi
  have h1 : ball G (S \ Z) (ball G (S \ Z) {x} 1) (i - 1) = ball G (S \ Z) {x} i := by
    rw [← ball_add]; congr 1; omega
  rw [h1]
  have h2 := hlim (i + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h2
  calc (nbrSet G S (ball G (S \ Z) {x} i) ∩ Z).card ≤ K * (i + 1) := h2
    _ ≤ 2 * K * i := by nlinarith only [hi]

/-- For a shortest cycle `c` in `G[S]` and any `Z ⊆ S`, `v ∈ S`, `i ≥ 1`,
`|nbrSet G S (ball G (S \ Z) {v} (i - 1)) ∩ c.support.toFinset| ≤ 5 * i`. -/
lemma card_nbrSet_ball_inter_cycle_le {G : SimpleGraph V} {S Z : Finset V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hmin : IsShortestCycleIn G S v₀ c) (v : V) (i : ℕ) (hi : 1 ≤ i) :
    (nbrSet G S (ball G (S \ Z) {v} (i - 1)) ∩ c.support.toFinset).card ≤ 5 * i := by
  have hsub : nbrSet G S (ball G (S \ Z) {v} (i - 1)) ∩ c.support.toFinset ⊆
      ball G S {v} i ∩ c.support.toFinset := by
    intro w hw
    rw [Finset.mem_inter, mem_nbrSet] at hw
    rw [Finset.mem_inter]
    refine ⟨?_, hw.2⟩
    rcases hw.1 with ⟨hwS, _, u, hu, hadj⟩
    have hu_ball : u ∈ ball G S {v} (i - 1) := ball_mono_S Finset.sdiff_subset (i - 1) hu
    have hi_eq : i = (i - 1) + 1 := by omega
    rw [hi_eq, ball_succ, Finset.mem_union]
    by_cases hmem : w ∈ ball G S {v} (i - 1)
    · exact Or.inl hmem
    · exact Or.inr (mem_nbrSet.mpr ⟨hwS, hmem, u, hu_ball, hadj⟩)
  exact (Finset.card_le_card hsub).trans ((card_ball_inter_shortest_cycle hmin v i).trans (by omega))

/-- Maximum-degree ball growth bound: if every vertex in `S'` has degree `≤ Δ` inside `S'`,
then `|(ball G S' A r)| ≤ |A| * (Δ + 1)^r`. -/
lemma card_ball_le_pow_maxDeg {G : SimpleGraph V} {S' A : Finset V} {Δ : ℕ}
    (hmax : ∀ v ∈ S', degIn G S' v ≤ Δ) (r : ℕ) :
    (ball G S' A r).card ≤ A.card * (Δ + 1) ^ r := by
  induction r with
  | zero =>
    simp only [ball_zero, pow_zero, mul_one]
    exact Finset.card_le_card Finset.inter_subset_left
  | succ r ih =>
    have hnbr : (nbrSet G S' (ball G S' A r)).card ≤ (ball G S' A r).card * Δ := by
      have hsub : nbrSet G S' (ball G S' A r) ⊆ (ball G S' A r).biUnion (fun u => nbrIn G S' u) := by
        intro v hv
        rw [mem_nbrSet] at hv
        rcases hv with ⟨hvS', _, u, hu, hadj⟩
        exact Finset.mem_biUnion.mpr ⟨u, hu, mem_nbrIn.mpr ⟨hvS', hadj⟩⟩
      calc (nbrSet G S' (ball G S' A r)).card
          ≤ ((ball G S' A r).biUnion (fun u => nbrIn G S' u)).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ ball G S' A r, (nbrIn G S' u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ ball G S' A r, Δ :=
            Finset.sum_le_sum fun u hu => hmax u (ball_subset_S G S' A r hu)
        _ = (ball G S' A r).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    rw [card_ball_succ]
    calc (ball G S' A r).card + (nbrSet G S' (ball G S' A r)).card
        ≤ (ball G S' A r).card + (ball G S' A r).card * Δ := Nat.add_le_add_left hnbr _
      _ = (ball G S' A r).card * (Δ + 1) := by ring
      _ ≤ A.card * (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = A.card * (Δ + 1) ^ (r + 1) := by ring

lemma takeUntil_start_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (h : u ∈ p.support) :
    (p.takeUntil u h).length = 0 := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [SimpleGraph.Walk.takeUntil]

/-- Girth bound for any shortest cycle in `G[S]` with minimum degree `≥ d - 1` (`d ≥ 100`):
`c.length ≤ 2 * Real.log |S|`. -/
lemma shortest_cycle_length_le_two_log {G : SimpleGraph V} {S : Finset V} {v₀ : V}
    {c : G.Walk v₀ v₀} {d : ℝ} (hd : 100 ≤ d)
    (hdeg : ∀ v ∈ S, d - 1 ≤ (degIn G S v : ℝ))
    (hmin : IsShortestCycleIn G S v₀ c) :
    (c.length : ℝ) ≤ 2 * Real.log (S.card : ℝ) := by
  classical
  have hS_ne : S.Nonempty := ⟨v₀, hmin.2.1 v₀ (SimpleGraph.Walk.start_mem_support c)⟩
  set t : ℕ := Nat.floor (d - 1)
  have ht_ge90 : 90 ≤ t := by
    have : (90 : ℝ) ≤ d - 1 := by linarith only [hd]
    exact Nat.le_floor this
  have hdeg_nat : ∀ v ∈ S, t ≤ degIn G S v := fun v hv => by
    have h1 : (t : ℝ) ≤ (degIn G S v : ℝ) := (Nat.floor_le (by linarith only [hd])).trans (hdeg v hv)
    exact_mod_cast h1
  obtain ⟨v₁, _, c₁, hmin₁, hpow⟩ := exists_shortest_cycle_of_minDeg hS_ne (by omega : 3 ≤ t) hdeg_nat
  have hlen_eq : c.length = c₁.length :=
    le_antisymm (hmin.2.2 v₁ c₁ hmin₁.1 hmin₁.2.1) (hmin₁.2.2 v₀ c hmin.1 hmin.2.1)
  rw [← hlen_eq] at hpow
  -- t - 1 ≥ 89 > e^4 (since e < 3, e^4 < 81 < 89)!
  have he4_lt : Real.exp 4 < 81 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    linarith only [h2, h3, show (3 : ℝ) ^ 4 = 81 by norm_num]
  have he4 : Real.exp 4 ≤ ((t - 1 : ℕ) : ℝ) := by
    have ht1 : (89 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 89 ≤ t - 1 by omega)
    linarith only [he4_lt, ht1]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS_ne
  have hS_ge90 : (90 : ℝ) ≤ (S.card : ℝ) := by
    have h1 : degIn G S v₀ ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : t ≤ S.card := (hdeg_nat v₀ (hmin.2.1 v₀ (SimpleGraph.Walk.start_mem_support c))).trans h1
    exact_mod_cast (show 90 ≤ S.card by omega)
  have hlogS_ge4 : (4 : ℝ) ≤ Real.log (S.card : ℝ) :=
    (Real.le_log_iff_exp_le hS_pos).mpr (by linarith only [he4_lt, hS_ge90])
  have hlog_pow : (((c.length - 1) / 2 : ℕ) : ℝ) * 4 ≤ Real.log (S.card : ℝ) := by
    have h1 : Real.exp ((((c.length - 1) / 2 : ℕ) : ℝ) * 4) ≤ ((t - 1 : ℕ) : ℝ) ^ ((c.length - 1) / 2) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 4).le he4 _
    have h2 := Real.log_le_log (Real.exp_pos _) (h1.trans hpow)
    rwa [Real.log_exp] at h2
  have hlen_nat : c.length ≤ 2 * ((c.length - 1) / 2) + 2 := by omega
  have hlen_r : (c.length : ℝ) ≤ 2 * (((c.length - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hlen_nat
  linarith only [hlen_r, hlog_pow, hlogS_ge4]

end ExpansionHelpers

section LemExpansion

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 4800000 in
/-- Lemma 3.11 of Liu–Montgomery (2023) / Lemma A.7 of MMPS26 (`lem-expansion`):
In an `n`-vertex `(ε₁, ε₂ * d)`-expander `G[S]` with minimum degree `≥ d - 1`,
given a shortest cycle `c` in `S`, `k_vert` distinct vertices `x : Fin k_vert → V` in `S`,
and sizes `D_mat i j ∈ [1, (log n)^(5 * k_exp)]`, there exist subgraphs `F i j ⊆ S` such that:
- `F i j` is a `(D_mat i j, 5 * ⌊(40 / ε₁) (log n)^3⌋)`-expansion around `x i`,
- `F i j \ {x i}` is disjoint from `c.support.toFinset ∪ Finset.univ.image x`,
- the sets `F i j \ {x i}` are pairwise disjoint over `(i, j) : Fin k_vert × Fin k_vert`. -/
theorem lem_expansion (ε₁ ε₂ : ℝ) (k_vert k_exp : ℕ)
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    (hk_v : 1 ≤ k_vert) (hk_e : 1 ≤ k_exp) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S : Finset V) (d : ℝ)
      (v₀ : V) (c : G.Walk v₀ v₀) (x : Fin k_vert → V) (D_mat : Fin k_vert → Fin k_vert → ℕ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d - 1 ≤ (degIn G S v : ℝ)) →
      IsShortestCycleIn G S v₀ c →
      Function.Injective x →
      (∀ i : Fin k_vert, x i ∈ S) →
      (∀ i j : Fin k_vert, 1 ≤ D_mat i j ∧ (D_mat i j : ℝ) ≤ (Real.log (S.card : ℝ)) ^ (5 * k_exp)) →
      ∃ F : Fin k_vert → Fin k_vert → Finset V,
        (∀ i j : Fin k_vert,
          IsExpansion G S (F i j) (x i) (D_mat i j) (5 * Nat.floor (40 / ε₁ * (Real.log (S.card : ℝ)) ^ 3))) ∧
        (∀ i j : Fin k_vert, Disjoint (F i j \ {x i}) (c.support.toFinset ∪ Finset.univ.image x)) ∧
        (∀ i₁ j₁ i₂ j₂ : Fin k_vert, (i₁, j₁) ≠ (i₂, j₂) →
          Disjoint (F i₁ j₁ \ {x i₁}) (F i₂ j₂ \ {x i₂})) := by
  classical
  set k : ℕ := max k_vert k_exp
  have hk_ge1 : 1 ≤ k := le_trans hk_v (le_max_left _ _)
  set K_lim : ℕ := 40 * k * k
  have hK_ge1 : 1 ≤ K_lim := by dsimp [K_lim]; nlinarith only [hk_ge1]
  obtain ⟨d₁, hd₁_100, hlim_K⟩ := limit_contact (V := V) ε₁ ε₂ K_lim hε₁ hε₁_lt hε₂ hε₂_lt hK_ge1
  obtain ⟨d₁', hd₁'_100, hlim_av⟩ := limit_contact_avoid (V := V) ε₁ ε₂ K_lim hε₁ hε₁_lt hε₂ hε₂_lt hK_ge1
  obtain ⟨d₂, hd₂_100, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  have hev : ∀ᶠ x : ℝ in atTop,
      max d₁ d₁' ≤ x ∧ d₂ ≤ x ∧
      100 / ε₁ + 100 * (k : ℝ) ^ 2 + 100 ≤ Real.log x ∧
      100 * (k : ℝ) ^ 2 + 100 ≤ x ∧
      15 / ε₂ ≤ x ∧
      (Real.log (Real.log x)) ^ 5 ≤ Real.log x ∧
      (40 / ε₁) * (Real.log x) ^ 3 * (10 * (k : ℝ) ^ 2) + 10 * Real.log x ≤ (Real.log x) ^ 4 ∧
      (Real.log x) ^ 7 ≤ (Real.log x) ^ (10 * k_exp) / 2 ∧
      (2 * (k : ℝ) ^ 2 + 4) * (Real.log x) ^ (5 * k_exp) + (Real.log x) ^ 4 ≤ (Real.log x) ^ (10 * k_exp) / 4 ∧
      (4 * (k : ℝ) ^ 2 + 2 * Real.log x) * Real.exp ((200 * (k_exp : ℝ) + 200) * (Real.log (Real.log x)) ^ 6) < x / 2 ∧
      2 * (k : ℝ) ^ 2 + 2 * Real.log x ≤ x / 2 ∧
      2 * (k : ℝ) ^ 2 ≤ ε₁ * (x / 2) / (4 * (Real.log x) ^ 2) := by
    have ha1 : ∀ᶠ x : ℝ in atTop, (Real.log (Real.log x)) ^ 5 ≤ Real.log x := by
      have h := eventually_mul_log_pow_le_rpow 5 (a := 1) zero_lt_one 1
      filter_upwards [Real.tendsto_log_atTop.eventually h] with x hx
      simpa [Real.rpow_one] using hx
    have ha2 : ∀ᶠ x : ℝ in atTop,
        (40 / ε₁) * (Real.log x) ^ 3 * (10 * (k : ℝ) ^ 2) + 10 * Real.log x ≤ (Real.log x) ^ 4 := by
      filter_upwards [eventually_log_ge (400 / ε₁ * (k : ℝ) ^ 2 + 20)] with x hl
      have hl_ge2 : (2 : ℝ) ≤ Real.log x := by
        have : 0 ≤ 400 / ε₁ * (k : ℝ) ^ 2 := by positivity
        linarith only [hl, this]
      have h1 : 10 * Real.log x ≤ 10 * (Real.log x) ^ 3 := by
        have : Real.log x ≤ (Real.log x) ^ 3 := by
          calc Real.log x = (Real.log x) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log x) ^ 3 := pow_le_pow_right₀ (by linarith only [hl_ge2]) (by omega)
        linarith only [this]
      have h4 : (Real.log x) ^ 4 = Real.log x * (Real.log x) ^ 3 := by ring
      rw [h4]
      have hmul := mul_le_mul_of_nonneg_right hl (pow_nonneg (by linarith only [hl_ge2]) 3)
      have heq : (400 / ε₁ * (k : ℝ) ^ 2 + 20) * (Real.log x) ^ 3 =
          40 / ε₁ * (Real.log x) ^ 3 * (10 * (k : ℝ) ^ 2) + 20 * (Real.log x) ^ 3 := by ring
      have hnn : 0 ≤ (Real.log x) ^ 3 := pow_nonneg (by linarith only [hl_ge2]) 3
      linarith only [h1, hmul, heq, hnn]
    have ha3 : ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ 7 ≤ (Real.log x) ^ (10 * k_exp) / 2 ∧
        (2 * (k : ℝ) ^ 2 + 4) * (Real.log x) ^ (5 * k_exp) + (Real.log x) ^ 4 ≤ (Real.log x) ^ (10 * k_exp) / 4 := by
      filter_upwards [eventually_log_ge (4 * (2 * (k : ℝ) ^ 2 + 6))] with x hl
      have hl_ge4 : (4 : ℝ) ≤ Real.log x := by
        have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
        linarith only [hl, this]
      have h10 : 10 ≤ 10 * k_exp := by omega
      have h7_le : (Real.log x) ^ 7 * 2 ≤ (Real.log x) ^ (10 * k_exp) := by
        have h8 : (Real.log x) ^ 7 * 2 ≤ (Real.log x) ^ 8 := by
          have h8eq : (Real.log x) ^ 8 = (Real.log x) ^ 7 * Real.log x := by ring
          rw [h8eq]
          exact mul_le_mul_of_nonneg_left (by linarith only [hl_ge4]) (pow_nonneg (by linarith only [hl_ge4]) 7)
        exact h8.trans (pow_le_pow_right₀ (by linarith only [hl_ge4]) (by omega))
      refine ⟨by linarith only [h7_le], ?_⟩
      have h4_le : (Real.log x) ^ 4 ≤ (Real.log x) ^ (5 * k_exp) :=
        pow_le_pow_right₀ (by linarith only [hl_ge4]) (by omega)
      have hpow_ge : 4 * (2 * (k : ℝ) ^ 2 + 6) ≤ (Real.log x) ^ (5 * k_exp) := by
        calc 4 * (2 * (k : ℝ) ^ 2 + 6) ≤ Real.log x := hl
          _ = (Real.log x) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log x) ^ (5 * k_exp) := pow_le_pow_right₀ (by linarith only [hl_ge4]) (by omega)
      have h10eq : (Real.log x) ^ (10 * k_exp) = (Real.log x) ^ (5 * k_exp) * (Real.log x) ^ (5 * k_exp) := by
        rw [← pow_add]; congr 1; omega
      have hmul := mul_le_mul_of_nonneg_right hpow_ge (pow_nonneg (by linarith only [hl_ge4]) (5 * k_exp))
      have hnn : 0 ≤ (Real.log x) ^ (5 * k_exp) := pow_nonneg (by linarith only [hl_ge4]) _
      rw [h10eq]
      linarith only [h4_le, hmul, hnn]
    have ha4 : ∀ᶠ x : ℝ in atTop,
        (4 * (k : ℝ) ^ 2 + 2 * Real.log x) * Real.exp ((200 * (k_exp : ℝ) + 200) * (Real.log (Real.log x)) ^ 6) < x / 2 := by
      have h1 := eventually_mul_log_pow_le_rpow 1 (a := (1 : ℝ) / 4) (by norm_num) 4
      have h2 := eventually_exp_log_log_pow_le_rpow 7 (a := (1 : ℝ) / 4) (by norm_num) 1
      filter_upwards [h1, h2, eventually_log_ge (4 * (k : ℝ) ^ 2 + 10),
        eventually_log_log_ge (200 * (k_exp : ℝ) + 200), eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hl hll hx16
      have hx_pos : 0 < x := by linarith only [hx16]
      have h1' : 4 * (k : ℝ) ^ 2 + 2 * Real.log x ≤ x ^ ((1 : ℝ) / 4) := by
        have hle4 : 4 * (k : ℝ) ^ 2 + 2 * Real.log x ≤ 4 * (Real.log x) ^ 1 := by
          rw [pow_one]
          have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
          linarith only [hl, hnn]
        exact hle4.trans hx1
      have h2' : Real.exp ((200 * (k_exp : ℝ) + 200) * (Real.log (Real.log x)) ^ 6) ≤ x ^ ((1 : ℝ) / 4) := by
        have h7 : (200 * (k_exp : ℝ) + 200) * (Real.log (Real.log x)) ^ 6 ≤ (Real.log (Real.log x)) ^ 7 := by
          have h7eq : (Real.log (Real.log x)) ^ 7 = Real.log (Real.log x) * (Real.log (Real.log x)) ^ 6 := by ring
          rw [h7eq]
          exact mul_le_mul_of_nonneg_right hll (pow_nonneg (by linarith only [hll, Nat.cast_nonneg (α := ℝ) k_exp]) 6)
        exact (Real.exp_le_exp.mpr h7).trans (by simpa using hx2)
      have hprod := mul_le_mul h1' h2' (Real.exp_pos _).le (Real.rpow_nonneg hx_pos.le _)
      rw [← Real.rpow_add hx_pos, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num] at hprod
      have hhalf : x ^ ((1 : ℝ) / 2) < x / 2 := by
        have hsq : (x ^ ((1 : ℝ) / 2)) ^ 2 < (x / 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          have heq : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
          rw [heq, Real.rpow_one]
          nlinarith only [hx16]
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by linarith only [hx16]) hge 2
        linarith only [hsq, this]
      exact lt_of_le_of_lt hprod hhalf
    have ha5 : ∀ᶠ x : ℝ in atTop,
        2 * (k : ℝ) ^ 2 + 2 * Real.log x ≤ x / 2 ∧
        2 * (k : ℝ) ^ 2 ≤ ε₁ * (x / 2) / (4 * (Real.log x) ^ 2) := by
      have h1 := eventually_mul_log_pow_le_rpow 1 (a := 1) zero_lt_one 8
      have h2 := eventually_mul_log_pow_le_rpow 2 (a := 1) zero_lt_one (16 * (k : ℝ) ^ 2 / ε₁ + 1)
      filter_upwards [h1, h2, eventually_ge_atTop (8 * (k : ℝ) ^ 2 + 10), eventually_log_ge 2] with x hx1 hx2 hx8 hl
      rw [pow_one, Real.rpow_one] at hx1
      rw [Real.rpow_one] at hx2
      refine ⟨by linarith only [hx1, hx8], ?_⟩
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hx2 hε₁.le
      have heq : ε₁ * ((16 * (k : ℝ) ^ 2 / ε₁ + 1) * (Real.log x) ^ 2) =
          16 * (k : ℝ) ^ 2 * (Real.log x) ^ 2 + ε₁ * (Real.log x) ^ 2 := by
        field_simp [hε₁.ne']
      have hnn : 0 ≤ ε₁ * (Real.log x) ^ 2 := by positivity
      linarith only [hmul, heq, hnn]
    filter_upwards [eventually_ge_atTop (max d₁ d₁'), eventually_ge_atTop d₂,
      eventually_log_ge (100 / ε₁ + 100 * (k : ℝ) ^ 2 + 100),
      eventually_ge_atTop (100 * (k : ℝ) ^ 2 + 100),
      eventually_ge_atTop (15 / ε₂), ha1, ha2, ha3, ha4, ha5] with
      x a b c d' e f g h i j
    exact ⟨a, b, c, d', e, f, g, h.1, h.2, i, j.1, j.2⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S d v₀ c x D_mat hd_ge hd_le hexp hmindeg hmin_c hx_inj hx_S hD_mat
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_d1_max, hd_d2, _, hd_k2, hd_15, _, _, _, _, _, _, _⟩ := hd₀_prop d hd_d₀
  have hd_d1 : d₁ ≤ d := (le_max_left d₁ d₁').trans hd_d1_max
  have hd_d1' : d₁' ≤ d := (le_max_right d₁ d₁').trans hd_d1_max
  obtain ⟨_, _, hn_log, _, _, hn_ll5, hn_U4, hn_7_10, hn_Delta, hn_case2_ball, hn_S'_half, hn_L_rho⟩ :=
    hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_100 : (100 : ℝ) ≤ d := (le_max_right d₀ 100).trans hd_ge
  have hd_pos : 0 < d := by linarith only [hd_100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge100 : (100 : ℝ) ≤ Real.log n := by
    have : 0 < 100 / ε₁ + 100 * (k : ℝ) ^ 2 := by positivity
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge100]
  set m : ℕ := Nat.floor (40 / ε₁ * (Real.log n) ^ 3)
  set m_lim : ℕ := Nat.floor (16 / ε₁ * (Real.log n) ^ 3)
  set ℓ₀_lim : ℕ := Nat.floor ((Real.log (Real.log n)) ^ 5)
  set D : ℕ := Nat.floor ((Real.log n) ^ (5 * k_exp))
  set Δ : ℕ := D * D
  set r : ℕ := k_vert * k_vert
  set C : Finset V := c.support.toFinset
  set X : Finset V := Finset.univ.image x
  set L : Finset V := S.filter (fun v => Δ ≤ degIn G S v)
  -- Helper bounds on D, Δ, m, m_lim, ℓ₀_lim, |C|, |X|:
  have hD_ge_half : (Real.log n) ^ (5 * k_exp) / 2 ≤ (D : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log n) ^ (5 * k_exp))
    have h2 : (2 : ℝ) ≤ (Real.log n) ^ (5 * k_exp) := by
      calc (2 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge100]
        _ = (Real.log n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log n) ^ (5 * k_exp) := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
    linarith only [hfl, h2]
  have hD_le : (D : ℝ) ≤ (Real.log n) ^ (5 * k_exp) := Nat.floor_le (by positivity)
  have hD_ge1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ (D : ℝ) := by
      have : (2 : ℝ) ≤ (Real.log n) ^ (5 * k_exp) := by
        calc (2 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge100]
          _ = (Real.log n) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log n) ^ (5 * k_exp) := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
      linarith only [hD_ge_half, this]
    exact_mod_cast this
  have hΔ_ge : (Real.log n) ^ (10 * k_exp) / 4 ≤ (Δ : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hD_ge_half 2
    have heq1 : ((Real.log n) ^ (5 * k_exp) / 2) ^ 2 = (Real.log n) ^ (10 * k_exp) / 4 := by
      rw [div_pow, ← pow_mul, show 5 * k_exp * 2 = 10 * k_exp by omega]; norm_num
    have heq2 : ((Δ : ℕ) : ℝ) = (D : ℝ) ^ 2 := by dsimp [Δ]; push_cast; ring
    linarith only [h1, heq1, heq2]
  have hΔ_le : (Δ : ℝ) ≤ (Real.log n) ^ (10 * k_exp) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
    have heq1 : ((Real.log n) ^ (5 * k_exp)) ^ 2 = (Real.log n) ^ (10 * k_exp) := by
      rw [← pow_mul]; congr 1; omega
    have heq2 : ((Δ : ℕ) : ℝ) = (D : ℝ) ^ 2 := by dsimp [Δ]; push_cast; ring
    linarith only [h1, heq1, heq2]
  have hC_card : (C.card : ℝ) ≤ 2 * Real.log n := by
    have h1 : C.card ≤ c.length := by
      -- c.support = v₀ :: c.support.tail, and v₀ = c.getVert c.length ∈ c.support.tail!
      -- Even simpler: C ⊆ (Finset.range c.length).image c.getVert!
      have hsub : C ⊆ (Finset.range c.length).image c.getVert := by
        intro w hw
        obtain ⟨idx, hidx, rfl⟩ := (mem_cycle_support_iff hmin_c.1).mp (List.mem_toFinset.mp hw)
        exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    exact (Nat.cast_le.mpr h1).trans (shortest_cycle_length_le_two_log hd_100 hmindeg hmin_c)
  have hX_card : X.card = k_vert := by
    dsimp [X]; rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hm_lim_le_m : m_lim + 2 ≤ m := by
    have h1 : (m_lim : ℝ) ≤ 16 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
    have h2 : 40 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (3 : ℝ) ≤ 24 / ε₁ * (Real.log n) ^ 3 := by
      have ha : (24 : ℝ) ≤ 24 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
      nlinarith only [ha, hb]
    have h4 : ((m_lim + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      have heq : 16 / ε₁ * (Real.log n) ^ 3 + 24 / ε₁ * (Real.log n) ^ 3 = 40 / ε₁ * (Real.log n) ^ 3 := by ring
      linarith only [h1, h2, h3, heq]
    exact_mod_cast h4
  have hmlim_ge_log3 : (Real.log n) ^ 3 ≤ (m_lim : ℝ) := by
    have h1 : 16 / ε₁ * (Real.log n) ^ 3 - 1 < (m_lim : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (16 : ℝ) ≤ 16 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h3 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
    nlinarith only [h1, h2, h3]
  have hℓ₀_le_m : ℓ₀_lim + 1 ≤ m := by
    have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith only [hlogn_ge100])
    have h1 : (ℓ₀_lim : ℝ) ≤ (Real.log (Real.log n)) ^ 5 := Nat.floor_le (pow_nonneg hll_pos.le 5)
    have h2 : (Real.log n) ≤ (Real.log n) ^ 3 := by
      calc Real.log n = (Real.log n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
    have hmlim_m_r : (m_lim : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_lim_le_m
    have h3 : ((ℓ₀_lim + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast; linarith only [h1, hn_ll5, h2, hmlim_ge_log3, hmlim_m_r]
    exact_mod_cast h3
  -- It suffices to produce uniform (D, 5 * m)-expansions F' i j, then trim via prop_trimming!
  suffices hunif : ∃ F' : Fin k_vert → Fin k_vert → Finset V,
      (∀ i j : Fin k_vert, IsExpansion G S (F' i j) (x i) D (5 * m)) ∧
      (∀ i j : Fin k_vert, Disjoint (F' i j \ {x i}) (C ∪ X)) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin k_vert, (i₁, j₁) ≠ (i₂, j₂) →
        Disjoint (F' i₁ j₁ \ {x i₁}) (F' i₂ j₂ \ {x i₂})) by
    obtain ⟨F', hF'_exp, hF'_disjCX, hF'_disj⟩ := hunif
    have htrim : ∀ i j : Fin k_vert, ∃ Fij ⊆ F' i j, IsExpansion G S Fij (x i) (D_mat i j) (5 * m) :=
      fun i j => prop_trimming G S (F' i j) (x i) (hF'_exp i j) (hD_mat i j).1 (Nat.le_floor (hD_mat i j).2)
    refine ⟨fun i j => Classical.choose (htrim i j),
      fun i j => (Classical.choose_spec (htrim i j)).2,
      fun i j => (hF'_disjCX i j).mono_left (Finset.sdiff_subset_sdiff (Classical.choose_spec (htrim i j)).1 Subset.rfl),
      fun i₁ j₁ i₂ j₂ hne => (hF'_disj i₁ j₁ i₂ j₂ hne).mono
        (Finset.sdiff_subset_sdiff (Classical.choose_spec (htrim i₁ j₁)).1 Subset.rfl)
        (Finset.sdiff_subset_sdiff (Classical.choose_spec (htrim i₂ j₂)).1 Subset.rfl)⟩
  -- Split into Case I: 2 * r ≤ (L \ C).card vs Case II: (L \ C).card < 2 * r!
  by_cases hcase1 : 2 * r ≤ (L \ C).card
  · -- ========================================================================
    -- CASE I: Many high-degree vertices outside C (|(L \ C)| ≥ 2 * r)
    -- ========================================================================
    have hr_le : r ≤ ((L \ C) \ X).card := by
      have h1 : (L \ C).card ≤ ((L \ C) \ X).card + X.card := by
        have := Finset.card_sdiff_add_card_inter (L \ C) X
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := L \ C) (s₂ := X))
        omega
      have hk_r : k_vert ≤ r := by dsimp [r]; nlinarith only [hk_v]
      omega
    obtain ⟨Vset, hVset_sub, hVset_card⟩ := Finset.exists_subset_card_eq hr_le
    have hVset_L : Vset ⊆ L := hVset_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
    have hVset_S : Vset ⊆ S := hVset_L.trans (Finset.filter_subset _ _)
    have hVset_disjC : Disjoint Vset C := by
      rw [Finset.disjoint_left]; intro v hv; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hVset_sub hv)).1).2
    have hVset_disjX : Disjoint Vset X := by
      rw [Finset.disjoint_left]; intro v hv; exact (Finset.mem_sdiff.mp (hVset_sub hv)).2
    -- Valid collection of paths indexed by E ⊆ Fin k_vert × Fin k_vert with total length sumLen!
    let GoodP (E : Finset (Fin k_vert × Fin k_vert)) (sumLen : ℕ) : Prop :=
      ∃ (v_of : Fin k_vert × Fin k_vert → V) (P_of : ∀ p, G.Walk (x p.1) (v_of p)),
        (∑ p ∈ E, (P_of p).length = sumLen) ∧
        (∀ p ∈ E, v_of p ∈ Vset ∧ (P_of p).IsPath ∧ (P_of p).length ≤ 3 * m ∧
          (∀ w ∈ (P_of p).support, w ∈ S) ∧
          (∀ w ∈ (P_of p).support, w ≠ x p.1 → w ≠ v_of p → w ∉ C ∪ X ∪ Vset)) ∧
        (∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁ ≠ p₂ →
          v_of p₁ ≠ v_of p₂ ∧
          Disjoint ((P_of p₁).support.toFinset \ {x p₁.1}) ((P_of p₂).support.toFinset \ {x p₂.1}))
    have hGoodP_empty : GoodP ∅ 0 := by
      refine ⟨fun p => x p.1, fun _ => .nil, by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
    -- Maximize |E|, then subject to max |E| minimize sumLen!
    let validCard := (Finset.range (r + 1)).filter (fun sz => ∃ E sumLen, E.card = sz ∧ GoodP E sumLen)
    have hvc_ne : validCard.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ∅, 0, Finset.card_empty, hGoodP_empty⟩⟩
    obtain ⟨szMax, hsz_mem, hsz_max⟩ := Finset.exists_max_image validCard id hvc_ne
    have hsz_ex : ∃ sumLen, ∃ E, E.card = szMax ∧ GoodP E sumLen := by
      rcases (Finset.mem_filter.mp hsz_mem).2 with ⟨E, sL, hEc, hG⟩
      exact ⟨sL, E, hEc, hG⟩
    let minLen := Nat.find hsz_ex
    obtain ⟨E, hE_card, hE_good⟩ := Nat.find_spec hsz_ex
    obtain ⟨v_of, P_of, hsumLen, hP_prop, hP_disj⟩ := hE_good
    -- Prove E = Finset.univ!
    have hE_univ : E = Finset.univ := by
      by_contra hE_ne
      have hex_p0 : ∃ p₀ : Fin k_vert × Fin k_vert, p₀ ∉ E := by
        by_contra hnone; push Not at hnone
        exact hE_ne (Finset.eq_univ_iff_forall.mpr hnone)
      obtain ⟨p₀, hp₀_notE⟩ := hex_p0
      set x₀ : V := x p₀.1
      set VP : Finset V := E.biUnion (fun p => (P_of p).support.toFinset)
      set U : Finset V := (Vset ∪ X ∪ VP ∪ C).erase x₀
      have hU_sub_S : U ⊆ S := by
        refine (Finset.erase_subset _ _).trans
          (Finset.union_subset (Finset.union_subset (Finset.union_subset hVset_S
            (by intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hx_S i))
            (Finset.biUnion_subset.mpr fun p hp => fun w hw => (hP_prop p hp).2.2.2.1 w (List.mem_toFinset.mp hw)))
            (fun w hw => hmin_c.2.1 w (List.mem_toFinset.mp hw)))
      have hx₀_notU : x₀ ∉ U := Finset.notMem_erase x₀ _
      have hx₀_S : x₀ ∈ S := hx_S p₀.1
      -- Swap argument: for every p ∈ E and ℓ ≥ 1, |N_S(B^{ℓ-1}_{S\U}(x₀)) ∩ V(P_of p)| ≤ ℓ + 1!
      have hcontact_P : ∀ p ∈ E, ∀ ℓ ≥ 1,
          (nbrSet G S (ball G (S \ U) {x₀} (ℓ - 1)) ∩ (P_of p).support.toFinset).card ≤ ℓ + 1 := by
        intro p hp ℓ hℓ
        apply card_filter_support_le_of_takeUntil_le (P_of p) (nbrSet G S (ball G (S \ U) {x₀} (ℓ - 1))) ℓ
        intro z hzP hzNbr
        by_contra hgt
        push Not at hgt
        rw [mem_nbrSet] at hzNbr
        rcases hzNbr with ⟨hzS, _, u, hu_ball, hadj_uz⟩
        obtain ⟨a, ha, Q, hQp, hQlen, hQsup⟩ := (mem_ball_iff_exists_path G (S \ U) {x₀} (ℓ - 1) u).mp hu_ball
        have hax₀ : a = x₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
        subst a
        -- Build Q_new from x₀ to v_of p: Q ++ (u -- z) ++ (P_of p).dropUntil z hzP, bypassed!
        have hQu : z ∉ Q.support := fun hzQ => by
          have hz_notU : z ∉ U := (Finset.mem_sdiff.mp (hQsup z hzQ)).2
          have hz_in : z ∈ Vset ∪ X ∪ VP ∪ C :=
            Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hzP⟩))
          have hzx₀ : z = x₀ := by
            by_contra hne; exact hz_notU (Finset.mem_erase.mpr ⟨hne, hz_in⟩)
          -- If z = x₀, then (P_of p).takeUntil z hzP has length ≥ ℓ + 1 ≥ 2, so z ≠ x p.1!
          -- Hence z is an internal vertex of P_of p (z ≠ v_of p since Vset is disjoint from X!),
          -- contradicting that internal vertices of P_of p avoid X!
          have hz_ne_xp : z ≠ x p.1 := by
            rintro rfl
            have htk0 := takeUntil_start_length (P_of p) hzP
            omega
          have hz_ne_vp : z ≠ v_of p := fun heq =>
            Finset.disjoint_left.mp hVset_disjX
              (heq ▸ (hP_prop p hp).1) (hzx₀ ▸ Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, rfl⟩)
          have := (hP_prop p hp).2.2.2.2 z hzP hz_ne_xp hz_ne_vp
          exact this (Finset.mem_union_left _ (Finset.mem_union_right _
            (hzx₀ ▸ Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, rfl⟩)))
        let Qz : G.Walk x₀ z := Q.concat hadj_uz
        let Q_new : G.Walk x₀ (v_of p) := (Qz.append ((P_of p).dropUntil z hzP)).bypass
        have hQnew_lt : Q_new.length < (P_of p).length := by
          have hspec := SimpleGraph.Walk.take_spec (P_of p) hzP
          have hsum : ((P_of p).takeUntil z hzP).length + ((P_of p).dropUntil z hzP).length = (P_of p).length := by
            rw [← SimpleGraph.Walk.length_append, hspec]
          have h1 : Q_new.length ≤ Qz.length + ((P_of p).dropUntil z hzP).length :=
            (SimpleGraph.Walk.length_bypass_le_length _).trans (by rw [SimpleGraph.Walk.length_append])
          have h2 : Qz.length ≤ ℓ := by simp only [Qz, SimpleGraph.Walk.length_concat]; omega
          omega
        have hQnew_sub : ∀ w ∈ Q_new.support, w ∈ Q.support ∨ w ∈ ((P_of p).dropUntil z hzP).support := by
          intro w hw
          have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
          rcases hw' with hwQz | hwD
          · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwQz
            rcases hwQz with hwQ | rfl
            · exact Or.inl hwQ
            · exact Or.inr (SimpleGraph.Walk.start_mem_support _)
          · exact Or.inr hwD
        -- Swap p for p₀ in E to strictly decrease sumLen!
        let E' : Finset (Fin k_vert × Fin k_vert) := insert p₀ (E.erase p)
        have hp₀_notEr : p₀ ∉ E.erase p := fun h => hp₀_notE (Finset.mem_of_mem_erase h)
        have hE'_card : E'.card = szMax := by
          dsimp [E']; rw [Finset.card_insert_of_notMem hp₀_notEr, Finset.card_erase_of_mem hp, hE_card]
          have : 1 ≤ E.card := Finset.card_pos.mpr ⟨p, hp⟩
          omega
        let v_of' (q : Fin k_vert × Fin k_vert) : V := if q = p₀ then v_of p else v_of q
        let P_of' (q : Fin k_vert × Fin k_vert) : G.Walk (x q.1) (v_of' q) :=
          if h : q = p₀ then walkCast (by rw [h]) (by simp [v_of', h]) Q_new
          else walkCast rfl (by simp [v_of', h]) (P_of q)
        have hE'_sum : ∑ q ∈ E', (P_of' q).length < minLen := by
          have h1 : ∑ q ∈ E', (P_of' q).length = Q_new.length + ∑ q ∈ E.erase p, (P_of q).length := by
            dsimp [E']
            rw [Finset.sum_insert hp₀_notEr]
            congr 1
            · simp [P_of']
            · refine Finset.sum_congr rfl fun q hq => ?_
              have hqne : q ≠ p₀ := fun h => hp₀_notEr (h ▸ hq)
              simp [P_of', hqne]
          have h2 : minLen = (P_of p).length + ∑ q ∈ E.erase p, (P_of q).length := by
            dsimp [minLen]
            rw [← hsumLen, ← Finset.add_sum_erase E _ hp]
          omega
        have hE'_good : GoodP E' (∑ q ∈ E', (P_of' q).length) := by
          refine ⟨v_of', P_of', rfl, ?_, ?_⟩
          · intro q hq
            rw [Finset.mem_insert] at hq
            by_cases hqp₀ : q = p₀
            · subst hqp₀
              simp only [v_of', P_of', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
              refine ⟨(hP_prop p hp).1, SimpleGraph.Walk.bypass_isPath _,
                hQnew_lt.le.trans (hP_prop p hp).2.2.1, ?_, ?_⟩
              · intro w hw
                rcases hQnew_sub w hw with hwQ | hwD
                · exact (Finset.mem_sdiff.mp (hQsup w hwQ)).1
                · exact (hP_prop p hp).2.2.2.1 w (SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hwD)
              · intro w hw hwx₀ hwvp
                rcases hQnew_sub w hw with hwQ | hwD
                · intro hmem
                  have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwx₀, by
                    simp only [Finset.mem_union] at hmem ⊢; tauto⟩
                  exact (Finset.mem_sdiff.mp (hQsup w hwQ)).2 hwU
                · have hwP : w ∈ (P_of p).support :=
                    SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hwD
                  have hwxp : w ≠ x p.1 := by
                    -- If w = x p.1, since w ∈ (P_of p).dropUntil z hzP and P_of p is a path starting at x p.1,
                    -- z = x p.1, contradicting (P_of p).takeUntil z hzP having length ≥ ℓ + 1 ≥ 2!
                    rintro rfl
                    have hnd := (hP_prop p hp).2.1.support_nodup
                    have hspec := SimpleGraph.Walk.take_spec (P_of p) hzP
                    have hsup_eq : (P_of p).support = ((P_of p).takeUntil z hzP).support ++ ((P_of p).dropUntil z hzP).support.tail := by
                      conv_lhs => rw [← hspec]
                      exact SimpleGraph.Walk.support_append _ _
                    by_cases hzx : z = x p.1
                    · have h0 : ((P_of p).takeUntil z hzP).length = 0 := by
                        subst hzx; exact takeUntil_start_length (P_of p) hzP
                      omega
                    · -- x p.1 is in dropUntil.support and ≠ z = head of dropUntil, so x p.1 ∈ dropUntil.support.tail!
                      have htail : x p.1 ∈ ((P_of p).dropUntil z hzP).support.tail := by
                        cases hd : ((P_of p).dropUntil z hzP).support with
                        | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
                        | cons a tl =>
                          have ha : a = z := by
                            have := SimpleGraph.Walk.head_support ((P_of p).dropUntil z hzP)
                            simp [hd] at this; exact this
                          rw [hd, List.mem_cons] at hwD
                          rcases hwD with h1 | h2
                          · exact absurd (h1.trans ha).symm hzx
                          · exact h2
                      rw [hsup_eq, List.nodup_append] at hnd
                      exact hnd.2.2 (x p.1) (SimpleGraph.Walk.start_mem_support _) (x p.1) htail rfl
                  exact (hP_prop p hp).2.2.2.2 w hwP hwxp hwvp
            · have hqEr : q ∈ E.erase p := hq.resolve_left hqp₀
              simp only [v_of', P_of', hqp₀, ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
              exact hP_prop q (Finset.mem_of_mem_erase hqEr)
          · intro q₁ hq₁ q₂ hq₂ hne
            rw [Finset.mem_insert] at hq₁ hq₂
            by_cases h1 : q₁ = p₀ <;> by_cases h2 : q₂ = p₀
            · exact absurd (h1.trans h2.symm) hne
            · subst h1
              have hq₂Er : q₂ ∈ E.erase p := hq₂.resolve_left h2
              have hq₂E : q₂ ∈ E := Finset.mem_of_mem_erase hq₂Er
              have hp_ne_q₂ : p ≠ q₂ := (Finset.ne_of_mem_erase hq₂Er).symm
              simp only [v_of', P_of', ↓reduceIte, ↓reduceDIte, h2, walkCast_support]
              refine ⟨(hP_disj p hp q₂ hq₂E hp_ne_q₂).1, ?_⟩
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton] at hw1 hw2
              rcases hQnew_sub w hw1.1 with hwQ | hwD
              · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hw1.2,
                  Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨q₂, hq₂E, List.mem_toFinset.mpr hw2.1⟩))⟩
                exact (Finset.mem_sdiff.mp (hQsup w hwQ)).2 hwU
              · have hwP : w ∈ (P_of p).support :=
                  SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hwD
                have hwxp : w ≠ x p.1 := by
                  rintro rfl
                  have hnd := (hP_prop p hp).2.1.support_nodup
                  have hspec := SimpleGraph.Walk.take_spec (P_of p) hzP
                  have hsup_eq : (P_of p).support = ((P_of p).takeUntil z hzP).support ++ ((P_of p).dropUntil z hzP).support.tail := by
                    conv_lhs => rw [← hspec]; exact SimpleGraph.Walk.support_append _ _
                  by_cases hzx : z = x p.1
                  · have h0 : ((P_of p).takeUntil z hzP).length = 0 := by
                      subst hzx; exact takeUntil_start_length (P_of p) hzP
                    omega
                  · have htail : x p.1 ∈ ((P_of p).dropUntil z hzP).support.tail := by
                      cases hd : ((P_of p).dropUntil z hzP).support with
                      | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
                      | cons a tl =>
                        have ha : a = z := by have := SimpleGraph.Walk.head_support ((P_of p).dropUntil z hzP); simp [hd] at this; exact this
                        rw [hd, List.mem_cons] at hwD
                        rcases hwD with h1' | h2'
                        · exact absurd (h1'.trans ha).symm hzx
                        · exact h2'
                    rw [hsup_eq, List.nodup_append] at hnd
                    exact hnd.2.2 (x p.1) (SimpleGraph.Walk.start_mem_support _) (x p.1) htail rfl
                exact Finset.disjoint_left.mp (hP_disj p hp q₂ hq₂E hp_ne_q₂).2
                  (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwP, Finset.mem_singleton.not.mpr hwxp⟩)
                  (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw2.1, Finset.mem_singleton.not.mpr hw2.2⟩)
            · subst h2
              have hq₁Er : q₁ ∈ E.erase p := hq₁.resolve_left h1
              have hq₁E : q₁ ∈ E := Finset.mem_of_mem_erase hq₁Er
              have hq₁_ne_p : q₁ ≠ p := Finset.ne_of_mem_erase hq₁Er
              simp only [v_of', P_of', ↓reduceIte, ↓reduceDIte, h1, walkCast_support]
              refine ⟨(hP_disj q₁ hq₁E p hp hq₁_ne_p).1, ?_⟩
              rw [Finset.disjoint_right]
              intro w hw2 hw1
              rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton] at hw1 hw2
              rcases hQnew_sub w hw2.1 with hwQ | hwD
              · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hw2.2,
                  Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨q₁, hq₁E, List.mem_toFinset.mpr hw1.1⟩))⟩
                exact (Finset.mem_sdiff.mp (hQsup w hwQ)).2 hwU
              · have hwP : w ∈ (P_of p).support :=
                  SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hwD
                have hwxp : w ≠ x p.1 := by
                  rintro rfl
                  have hnd := (hP_prop p hp).2.1.support_nodup
                  have hspec := SimpleGraph.Walk.take_spec (P_of p) hzP
                  have hsup_eq : (P_of p).support = ((P_of p).takeUntil z hzP).support ++ ((P_of p).dropUntil z hzP).support.tail := by
                    conv_lhs => rw [← hspec]; exact SimpleGraph.Walk.support_append _ _
                  by_cases hzx : z = x p.1
                  · have h0 : ((P_of p).takeUntil z hzP).length = 0 := by
                      subst hzx; exact takeUntil_start_length (P_of p) hzP
                    omega
                  · have htail : x p.1 ∈ ((P_of p).dropUntil z hzP).support.tail := by
                      cases hd : ((P_of p).dropUntil z hzP).support with
                      | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
                      | cons a tl =>
                        have ha : a = z := by have := SimpleGraph.Walk.head_support ((P_of p).dropUntil z hzP); simp [hd] at this; exact this
                        rw [hd, List.mem_cons] at hwD
                        rcases hwD with h1' | h2'
                        · exact absurd (h1'.trans ha).symm hzx
                        · exact h2'
                    rw [hsup_eq, List.nodup_append] at hnd
                    exact hnd.2.2 (x p.1) (SimpleGraph.Walk.start_mem_support _) (x p.1) htail rfl
                exact Finset.disjoint_left.mp (hP_disj q₁ hq₁E p hp hq₁_ne_p).2
                  (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw1.1, Finset.mem_singleton.not.mpr hw1.2⟩)
                  (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwP, Finset.mem_singleton.not.mpr hwxp⟩)
            · have hq₁E : q₁ ∈ E := Finset.mem_of_mem_erase (hq₁.resolve_left h1)
              have hq₂E : q₂ ∈ E := Finset.mem_of_mem_erase (hq₂.resolve_left h2)
              simp only [v_of', P_of', h1, h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
              exact hP_disj q₁ hq₁E q₂ hq₂E hne
        exact Nat.find_min hsz_ex hE'_sum ⟨E', hE'_card, hE'_good⟩
      -- Hence {x₀} has (20 * k * k)-limited contact with U in S!
      have hlim_x0 : HasLimitedContact G S {x₀} U (20 * k * k) := by
        intro ℓ hℓ
        set Nset := nbrSet G S (ball G (S \ U) {x₀} (ℓ - 1))
        have hcov : Nset ∩ U ⊆ Vset ∪ X ∪ E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset) ∪ (Nset ∩ C) := by
          intro w hw
          rw [Finset.mem_inter] at hw
          have hw' := Finset.mem_of_mem_erase hw.2
          dsimp [VP] at hw'
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hw' ⊢
          rcases hw' with ((hV | hX) | ⟨p, hp, hwP⟩) | hC
          · exact Or.inl (Or.inl (Or.inl hV))
          · exact Or.inl (Or.inl (Or.inr hX))
          · exact Or.inl (Or.inr ⟨p, hp, hw.1, hwP⟩)
          · exact Or.inr ⟨hw.1, hC⟩
        have h1 : (Nset ∩ U).card ≤ Vset.card + X.card +
            (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)).card + (Nset ∩ C).card := by
          have a := Finset.card_le_card hcov
          have b := Finset.card_union_le (Vset ∪ X ∪ E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)) (Nset ∩ C)
          have c' := Finset.card_union_le (Vset ∪ X) (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset))
          have d' := Finset.card_union_le Vset X
          omega
        have hE_le_r : E.card ≤ r := by
          have := Finset.card_le_univ E
          simp only [Fintype.card_prod, Fintype.card_fin] at this; exact this
        have hP_sum : (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)).card ≤ r * (ℓ + 1) := by
          calc (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)).card
              ≤ ∑ p ∈ E, (Nset ∩ (P_of p).support.toFinset).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ E, (ℓ + 1) := Finset.sum_le_sum fun p hp => hcontact_P p hp ℓ hℓ
            _ = E.card * (ℓ + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ r * (ℓ + 1) := Nat.mul_le_mul_right _ hE_le_r
        have hC_5 : (Nset ∩ C).card ≤ 5 * ℓ := card_nbrSet_ball_inter_cycle_le hmin_c x₀ ℓ hℓ
        have hr_le_kk : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
        have hkv_k : k_vert ≤ k := le_max_left _ _
        have hkv_le_kk : k_vert ≤ k * k := by nlinarith only [hk_v, hkv_k]
        have hkk_ge1 : 1 ≤ k * k := by nlinarith only [hk_ge1]
        rw [hVset_card, hX_card] at h1
        nlinarith only [h1, hP_sum, hC_5, hr_le_kk, hkv_le_kk, hkk_ge1, hℓ]
      -- Apply limit_contact to A₀ := ball G (S \ U) {x₀} 1!
      set A₀ : Finset V := ball G (S \ U) {x₀} 1
      have hA₀_lim : HasLimitedContact G S A₀ U K_lim := by
        have h2 := hasLimitedContact_ball1_of_singleton hlim_x0
        have heq : 2 * (20 * k * k) = K_lim := by dsimp [K_lim]; ring
        rwa [heq] at h2
      have hA₀_card : ε₂ * d / 2 ≤ (A₀.card : ℝ) := by
        have hnbr_sub : nbrIn G S x₀ \ U ⊆ A₀ := by
          intro w hw
          rw [Finset.mem_sdiff, mem_nbrIn] at hw
          dsimp [A₀]; rw [ball_succ, Finset.mem_union]
          right; rw [mem_nbrSet]
          refine ⟨Finset.mem_sdiff.mpr ⟨hw.1.1, hw.2⟩, ?_, x₀,
            Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, Finset.mem_sdiff.mpr ⟨hx₀_S, hx₀_notU⟩⟩, hw.1.2⟩
          simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
          rintro ⟨h, _⟩; exact hw.1.2.ne' h
        have hU_nbr : (nbrIn G S x₀ ∩ U).card ≤ 20 * k * k := by
          have h1 := hlim_x0 1 le_rfl
          have hsub : nbrIn G S x₀ ∩ U ⊆ nbrSet G S (ball G (S \ U) {x₀} 0) ∩ U := by
            intro w hw
            rw [Finset.mem_inter, mem_nbrIn] at hw
            refine Finset.mem_inter.mpr ⟨mem_nbrSet.mpr ⟨hw.1.1, ?_, x₀,
              Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, Finset.mem_sdiff.mpr ⟨hx₀_S, hx₀_notU⟩⟩, hw.1.2⟩, hw.2⟩
            simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
            rintro ⟨h, _⟩; exact hw.1.2.ne' h
          exact (Finset.card_le_card hsub).trans (by simpa using h1)
        have h1 : degIn G S x₀ ≤ A₀.card + 20 * k * k := by
          have a := Finset.card_sdiff_add_card_inter (nbrIn G S x₀) U
          have b := Finset.card_le_card hnbr_sub
          dsimp [degIn]; omega
        have h1r : (degIn G S x₀ : ℝ) ≤ (A₀.card : ℝ) + 20 * (k : ℝ) ^ 2 := by
          have : degIn G S x₀ ≤ A₀.card + 20 * k ^ 2 := by simpa [sq, mul_assoc] using h1
          exact_mod_cast this
        have hdeg0 := hmindeg x₀ hx₀_S
        nlinarith only [h1r, hdeg0, hd_k2, hε₂_lt, hd_pos]
      have hA₀_sub_S : A₀ ⊆ S := (ball_subset_S G (S \ U) {x₀} 1).trans Finset.sdiff_subset
      have hU_sdiff_A₀ : U ⊆ S \ A₀ := by
        intro w hw; exact Finset.mem_sdiff.mpr ⟨hU_sub_S hw, fun h => (Finset.mem_sdiff.mp (ball_subset_S G _ _ 1 h)).2 hw⟩
      have hball_big := (hlim_K G S A₀ ∅ ∅ U d hd_d1 hd_le hexp hA₀_sub_S
        (Finset.empty_subset _) (Finset.empty_subset _) hU_sdiff_A₀ hA₀_card
        (by simp only [Finset.card_empty, Nat.cast_zero]; dsimp [rho]; split_ifs <;> positivity)
        (Finset.disjoint_empty_right _) (by simp) hA₀_lim).2
      have hSU_eq : S \ (∅ ∪ ∅ ∪ U) = S \ U := by simp
      rw [hSU_eq] at hball_big
      -- Pick a free vertex v_free ∈ Vset \ E.image v_of!
      have hex_vfree : ∃ v_free ∈ Vset, v_free ∉ E.image v_of := by
        by_contra hnone; push Not at hnone
        have hle := Finset.card_le_card hnone
        have hE_lt : E.card < r := by
          have hsub : E ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hE_ne⟩
          have := Finset.card_lt_card hsub
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this; exact this
        have himg := Finset.card_image_le (f := v_of) (s := E)
        omega
      obtain ⟨v_free, hvfree_V, hvfree_not⟩ := hex_vfree
      -- Bound |U| ≤ (log n)^4!
      have hU_card : (U.card : ℝ) ≤ (Real.log n) ^ 4 := by
        have h1 : U.card ≤ Vset.card + X.card + VP.card + C.card := by
          have a := Finset.card_le_card (Finset.erase_subset x₀ (Vset ∪ X ∪ VP ∪ C))
          have b := Finset.card_union_le (Vset ∪ X ∪ VP) C
          have c' := Finset.card_union_le (Vset ∪ X) VP
          have d' := Finset.card_union_le Vset X
          dsimp [U]; omega
        have hVP : VP.card ≤ r * (3 * m + 1) := by
          have hE_le : E.card ≤ r := by
            have := Finset.card_le_univ E
            simp only [Fintype.card_prod, Fintype.card_fin] at this; exact this
          have hterm : ∀ p ∈ E, ((P_of p).support.toFinset).card ≤ 3 * m + 1 := fun p hp => by
            have := List.toFinset_card_le (P_of p).support; rw [SimpleGraph.Walk.length_support] at this
            have := (hP_prop p hp).2.2.1; omega
          calc VP.card ≤ ∑ p ∈ E, ((P_of p).support.toFinset).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ E, (3 * m + 1) := Finset.sum_le_sum hterm
            _ = E.card * (3 * m + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ r * (3 * m + 1) := Nat.mul_le_mul_right _ hE_le
        have h1r : (U.card : ℝ) ≤ (r : ℝ) + (k_vert : ℝ) + (r : ℝ) * (3 * (m : ℝ) + 1) + (C.card : ℝ) := by
          rw [hVset_card, hX_card] at h1
          exact_mod_cast (show U.card ≤ r + k_vert + r * (3 * m + 1) + C.card by omega)
        have hm_le : (m : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
        have hr_le : (r : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast (show k_vert * k_vert ≤ k ^ 2 by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
        have hkv_le : (k_vert : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hkv_k : k_vert ≤ k := le_max_left _ _
          exact_mod_cast (show k_vert ≤ k ^ 2 by rw [sq]; nlinarith only [hk_v, hkv_k])
        have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by
          have h1' : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
          have h2' : (m_lim : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_lim_le_m
          linarith only [h1', hmlim_ge_log3, h2']
        have h3m1 : 3 * (m : ℝ) + 1 ≤ 4 * (40 / ε₁ * (Real.log n) ^ 3) := by linarith only [hm_le, h1_le_m]
        have hprod : (r : ℝ) * (3 * (m : ℝ) + 1) ≤ (k : ℝ) ^ 2 * (4 * (40 / ε₁ * (Real.log n) ^ 3)) :=
          mul_le_mul hr_le h3m1 (by linarith only [h1_le_m]) (sq_nonneg _)
        have h2r : (r : ℝ) + (k_vert : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by linarith only [hr_le, hkv_le]
        have h2k_le : 2 * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) ^ 2 * (40 / ε₁ * (Real.log n) ^ 3) := by
          have h1' : (1 : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := by linarith only [h1_le_m, hm_le]
          have hnn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
          nlinarith only [h1', hnn]
        linarith only [h1r, hprod, h2r, h2k_le, hC_card, hn_U4]
      -- Connect ball G (S \ U) A₀ m_lim and nbrIn G S v_free \ U avoiding U using new_connect!
      set B_free : Finset V := nbrIn G S v_free \ U
      set B_x0 : Finset V := ball G (S \ U) A₀ m_lim
      have hBx0_sub : B_x0 ⊆ S := (ball_subset_S G (S \ U) A₀ m_lim).trans Finset.sdiff_subset
      have hBfree_sub : B_free ⊆ S := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
      have hU_sdiff_BB : U ⊆ S \ (B_x0 ∪ B_free) := by
        intro w hw; rw [Finset.mem_sdiff, Finset.mem_union]
        refine ⟨hU_sub_S hw, ?_⟩
        rintro (h1 | h2)
        · exact (Finset.mem_sdiff.mp (ball_subset_S G (S \ U) A₀ m_lim h1)).2 hw
        · exact (Finset.mem_sdiff.mp h2).2 hw
      set x_conn : ℝ := (Real.log n) ^ 7
      have hx_conn_ge1 : (1 : ℝ) ≤ x_conn := one_le_pow₀ (by linarith only [hlogn_ge100])
      have hBfree_ge : x_conn ≤ (B_free.card : ℝ) := by
        have hdeg_v : Δ ≤ degIn G S v_free := (Finset.mem_filter.mp (hVset_L hvfree_V)).2
        have h1 : degIn G S v_free ≤ B_free.card + U.card := by
          have a := Finset.card_sdiff_add_card_inter (nbrIn G S v_free) U
          have b := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S v_free) (s₂ := U))
          dsimp [degIn, B_free]; omega
        have h1r : (Δ : ℝ) ≤ (B_free.card : ℝ) + (U.card : ℝ) := by exact_mod_cast (hdeg_v.trans h1)
        have h4_le_7 : (Real.log n) ^ 4 ≤ (Real.log n) ^ 7 :=
          pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
        -- Wait: hΔ_ge gives (log n)^(10 k_exp) / 4 ≤ Δ, whereas hn_7_10 gives (log n)^7 ≤ (log n)^(10 k_exp) / 2!
        -- Actually Δ ≥ (log n)^(10 k_exp) / 4 and (log n)^7 ≤ (log n)^10 / 8 (since log n ≥ 100)!
        have h7_le_8 : 2 * (Real.log n) ^ 7 ≤ (Real.log n) ^ (10 * k_exp) / 4 := by
          have h10 : (Real.log n) ^ 10 = (Real.log n) ^ 7 * (Real.log n) ^ 3 := by ring
          have h3 : (8 : ℝ) ≤ (Real.log n) ^ 3 := by
            calc (8 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge100]
              _ = (Real.log n) ^ 1 := (pow_one _).symm
              _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
          have hle10 : (Real.log n) ^ 10 ≤ (Real.log n) ^ (10 * k_exp) :=
            pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
          have hmul := mul_le_mul_of_nonneg_left h3 (pow_nonneg hlogn_pos.le 7)
          linarith only [h10, hle10, hmul]
        linarith only [h1r, hΔ_ge, hU_card, h4_le_7, h7_le_8]
      have hBx0_ge : x_conn ≤ (B_x0.card : ℝ) := by
        have h7_half : (Real.log n) ^ 7 ≤ n / 2 := by
          have h1 := hn_case2_ball
          -- Even simpler: x_conn = (log n)^7 ≤ (log n)^(10 k_exp) / 4 ≤ Δ ≤ degIn G S v_free ≤ n, wait:
          -- degIn G S v_free < n, so (log n)^7 ≤ (log n)^(10 k_exp) / 8 ≤ Δ / 2 ≤ n / 2!
          have hdeg_le_n : degIn G S v_free ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hΔ_le_n : (Δ : ℝ) ≤ n := by
            dsimp [n]
            exact_mod_cast ((Finset.mem_filter.mp (hVset_L hvfree_V)).2.trans hdeg_le_n)
          have h7_le_8 : 2 * (Real.log n) ^ 7 ≤ (Real.log n) ^ (10 * k_exp) / 4 := by
            have h10 : (Real.log n) ^ 10 = (Real.log n) ^ 7 * (Real.log n) ^ 3 := by ring
            have h3 : (8 : ℝ) ≤ (Real.log n) ^ 3 := by
              calc (8 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge100]
                _ = (Real.log n) ^ 1 := (pow_one _).symm
                _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
            have hle10 : (Real.log n) ^ 10 ≤ (Real.log n) ^ (10 * k_exp) :=
              pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
            have hmul := mul_le_mul_of_nonneg_left h3 (pow_nonneg hlogn_pos.le 7)
            linarith only [h10, hle10, hmul]
          linarith only [hΔ_ge, hΔ_le_n, h7_le_8]
        linarith only [hball_big, h7_half]
      have hU_conn : (U.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * x_conn := by
        have hmul := mul_le_mul_of_nonneg_right hU_card (pow_nonneg hlogn_pos.le 3)
        have h7 : (Real.log n) ^ 4 * (Real.log n) ^ 3 = x_conn := by dsimp [x_conn]; ring
        have hnn : 0 ≤ x_conn := by positivity
        linarith only [hmul, h7, hnn]
      obtain ⟨a0, ha0, b0, hb0, p_conn, hp_conn, hp_len, hp_sup⟩ :=
        hconn G S B_x0 B_free U d x_conn hd_d2 hd_le hx_conn_ge1 hexp hmindeg
          hBx0_sub hBfree_sub hU_sdiff_BB hBx0_ge hBfree_ge hU_conn
      -- Extend p_conn from x₀ to v_free!
      have ha0_ball : a0 ∈ ball G (S \ U) {x₀} (m_lim + 1) := by
        have heq : ball G (S \ U) {x₀} (1 + m_lim) = B_x0 := ball_add G (S \ U) {x₀} 1 m_lim
        rw [Nat.add_comm] at heq; rwa [heq]
      obtain ⟨c0, hc0, p_pref, _, hpref_len, hpref_sup⟩ :=
        (mem_ball_iff_exists_path G (S \ U) {x₀} (m_lim + 1) a0).mp ha0_ball
      have hc0eq : c0 = x₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hc0).1
      subst c0
      have hadj_b0 : G.Adj b0 v_free := (mem_nbrIn.mp (Finset.mem_sdiff.mp hb0).1).2.symm
      let p_full : G.Walk x₀ v_free := ((p_pref.append p_conn).concat hadj_b0).bypass
      have hpfull_len : p_full.length ≤ 3 * m := by
        have h1 : p_full.length ≤ p_pref.length + p_conn.length + 1 :=
          (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
        have h2 : p_conn.length ≤ m := Nat.le_floor hp_len
        omega
      have hpfull_sub : ∀ w ∈ p_full.support, w ∈ S \ U ∨ w = v_free := fun w hw => by
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
          SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with (h1 | h2) | rfl
        · exact Or.inl (hpref_sup w h1)
        · exact Or.inl (hp_sup w h2)
        · exact Or.inr rfl
      -- Insert p₀ into E to contradict maximality of |E| = szMax!
      let E' := insert p₀ E
      let v_of' (q : Fin k_vert × Fin k_vert) : V := if q = p₀ then v_free else v_of q
      let P_of' (q : Fin k_vert × Fin k_vert) : G.Walk (x q.1) (v_of' q) :=
        if h : q = p₀ then walkCast (by rw [h]) (by simp [v_of', h]) p_full
        else walkCast rfl (by simp [v_of', h]) (P_of q)
      have hE'_good : GoodP E' (∑ q ∈ E', (P_of' q).length) := by
        refine ⟨v_of', P_of', rfl, ?_, ?_⟩
        · intro q hq
          rw [Finset.mem_insert] at hq
          by_cases hqp₀ : q = p₀
          · subst hqp₀
            simp only [v_of', P_of', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
            refine ⟨hvfree_V, SimpleGraph.Walk.bypass_isPath _, hpfull_len, ?_, ?_⟩
            · intro w hw
              rcases hpfull_sub w hw with h1 | rfl
              · exact (Finset.mem_sdiff.mp h1).1
              · exact hVset_S hvfree_V
            · intro w hw hwx₀ hwvf hmem
              rcases hpfull_sub w hw with h1 | rfl
              · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hwx₀, by simp only [Finset.mem_union] at hmem ⊢; tauto⟩
                exact (Finset.mem_sdiff.mp h1).2 hwU
              · exact hwvf rfl
          · simp only [v_of', P_of', hqp₀, ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
            exact hP_prop q (hq.resolve_left hqp₀)
        · intro q₁ hq₁ q₂ hq₂ hne
          rw [Finset.mem_insert] at hq₁ hq₂
          by_cases h1 : q₁ = p₀ <;> by_cases h2 : q₂ = p₀
          · exact absurd (h1.trans h2.symm) hne
          · subst h1
            have hq₂E : q₂ ∈ E := hq₂.resolve_left h2
            simp only [v_of', P_of', ↓reduceIte, ↓reduceDIte, h2, walkCast_support]
            refine ⟨fun heq => hvfree_not (Finset.mem_image.mpr ⟨q₂, hq₂E, heq.symm⟩), ?_⟩
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton] at hw1 hw2
            rcases hpfull_sub w hw1.1 with hwSU | rfl
            · exact (Finset.mem_sdiff.mp hwSU).2 (Finset.mem_erase.mpr ⟨hw1.2,
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨q₂, hq₂E, List.mem_toFinset.mpr hw2.1⟩))⟩)
            · by_cases hvf : w = v_of q₂
              · exact hvfree_not (Finset.mem_image.mpr ⟨q₂, hq₂E, hvf.symm⟩)
              · exact (hP_prop q₂ hq₂E).2.2.2.2 w hw2.1 hw2.2 hvf (Finset.mem_union_right _ hvfree_V)
          · subst h2
            have hq₁E : q₁ ∈ E := hq₁.resolve_left h1
            simp only [v_of', P_of', ↓reduceIte, ↓reduceDIte, h1, walkCast_support]
            refine ⟨fun heq => hvfree_not (Finset.mem_image.mpr ⟨q₁, hq₁E, heq⟩), ?_⟩
            rw [Finset.disjoint_right]
            intro w hw2 hw1
            rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_singleton] at hw1 hw2
            rcases hpfull_sub w hw2.1 with hwSU | rfl
            · exact (Finset.mem_sdiff.mp hwSU).2 (Finset.mem_erase.mpr ⟨hw2.2,
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨q₁, hq₁E, List.mem_toFinset.mpr hw1.1⟩))⟩)
            · by_cases hvf : w = v_of q₁
              · exact hvfree_not (Finset.mem_image.mpr ⟨q₁, hq₁E, hvf.symm⟩)
              · exact (hP_prop q₁ hq₁E).2.2.2.2 w hw1.1 hw1.2 hvf (Finset.mem_union_right _ hvfree_V)
          · simp only [v_of', P_of', h1, h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
            exact hP_disj q₁ (hq₁.resolve_left h1) q₂ (hq₂.resolve_left h2) hne
      have hE'_card : E'.card = szMax + 1 := by
        dsimp [E']; rw [Finset.card_insert_of_notMem hp₀_notE, hE_card]
      have hsz1_le_r : szMax + 1 ≤ r := by
        rw [← hE'_card]
        have := Finset.card_le_univ E'
        simp only [Fintype.card_prod, Fintype.card_fin] at this; exact this
      have hmem : szMax + 1 ∈ validCard :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), E', _, hE'_card, hE'_good⟩
      have := hsz_max (szMax + 1) hmem
      simp at this
    -- Now E = Finset.univ! Greedily pick disjoint neighbor sets A_{i, j} around v_of (i, j)!
    subst hE_univ
    set Bad₀ : Finset V := Vset ∪ X ∪ C ∪ Finset.univ.biUnion (fun p : Fin k_vert × Fin k_vert => (P_of p).support.toFinset)
    have hBad₀_card : (Bad₀.card : ℝ) ≤ (Real.log n) ^ 4 := by
      have h1 : Bad₀.card ≤ Vset.card + X.card + C.card +
          (Finset.univ.biUnion (fun p : Fin k_vert × Fin k_vert => (P_of p).support.toFinset)).card := by
        have a := Finset.card_union_le (Vset ∪ X ∪ C) (Finset.univ.biUnion (fun p : Fin k_vert × Fin k_vert => (P_of p).support.toFinset))
        have b := Finset.card_union_le (Vset ∪ X) C
        have c' := Finset.card_union_le Vset X
        dsimp [Bad₀]; omega
      have hVP : (Finset.univ.biUnion (fun p : Fin k_vert × Fin k_vert => (P_of p).support.toFinset)).card ≤ r * (3 * m + 1) := by
        have hterm : ∀ p : Fin k_vert × Fin k_vert, ((P_of p).support.toFinset).card ≤ 3 * m + 1 := fun p => by
          have := List.toFinset_card_le (P_of p).support; rw [SimpleGraph.Walk.length_support] at this
          have := (hP_prop p (Finset.mem_univ p)).2.2.1; omega
        calc (Finset.univ.biUnion (fun p : Fin k_vert × Fin k_vert => (P_of p).support.toFinset)).card
            ≤ ∑ p : Fin k_vert × Fin k_vert, ((P_of p).support.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ _p : Fin k_vert × Fin k_vert, (3 * m + 1) := Finset.sum_le_sum fun p _ => hterm p
          _ = r * (3 * m + 1) := by simp [Finset.sum_const, r]
      have h1r : (Bad₀.card : ℝ) ≤ (r : ℝ) + (k_vert : ℝ) + (r : ℝ) * (3 * (m : ℝ) + 1) + (C.card : ℝ) := by
        rw [hVset_card, hX_card] at h1
        exact_mod_cast (show Bad₀.card ≤ r + k_vert + r * (3 * m + 1) + C.card by omega)
      have hm_le : (m : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
      have hr_le : (r : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast (show k_vert * k_vert ≤ k ^ 2 by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
      have hkv_le : (k_vert : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hkv_k : k_vert ≤ k := le_max_left _ _
        exact_mod_cast (show k_vert ≤ k ^ 2 by rw [sq]; nlinarith only [hk_v, hkv_k])
      have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by
        have h1' : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
        have h2' : (m_lim : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_lim_le_m
        linarith only [h1', hmlim_ge_log3, h2']
      have h3m1 : 3 * (m : ℝ) + 1 ≤ 4 * (40 / ε₁ * (Real.log n) ^ 3) := by linarith only [hm_le, h1_le_m]
      have hprod : (r : ℝ) * (3 * (m : ℝ) + 1) ≤ (k : ℝ) ^ 2 * (4 * (40 / ε₁ * (Real.log n) ^ 3)) :=
        mul_le_mul hr_le h3m1 (by linarith only [h1_le_m]) (sq_nonneg _)
      have h2r : (r : ℝ) + (k_vert : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by linarith only [hr_le, hkv_le]
      have h2k_le : 2 * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) ^ 2 * (40 / ε₁ * (Real.log n) ^ 3) := by
        have h1' : (1 : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := by linarith only [h1_le_m, hm_le]
        have hnn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [h1', hnn]
      linarith only [h1r, hprod, h2r, h2k_le, hC_card, hn_U4]
    -- Enumerate Fin k_vert × Fin k_vert via e : Fin r ≃ Fin k_vert × Fin k_vert and pick A_t greedily!
    let e_idx : Fin r ≃ Fin k_vert × Fin k_vert :=
      (finProdFinEquiv (m := k_vert) (n := k_vert)).symm
    have hex_A : ∀ (t : ℕ) (ht : t ≤ r), ∃ A_t : Fin t → Finset V,
        (∀ a : Fin t, A_t a ⊆ nbrIn G S (v_of (e_idx ⟨a.val, lt_of_lt_of_le a.isLt ht⟩)) \ Bad₀ ∧
          (A_t a).card = D) ∧
        (∀ a₁ a₂ : Fin t, a₁ ≠ a₂ → Disjoint (A_t a₁) (A_t a₂)) := by
      intro t ht
      induction t with
      | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
      | succ t ih =>
        obtain ⟨A_t, hAt_prop, hAt_disj⟩ := ih (by omega)
        let idx := e_idx ⟨t, by omega⟩
        let avail : Finset V := (nbrIn G S (v_of idx) \ Bad₀) \ Finset.univ.biUnion A_t
        have havail_ge : D ≤ avail.card := by
          have hdeg_v : Δ ≤ degIn G S (v_of idx) :=
            (Finset.mem_filter.mp (hVset_L (hP_prop idx (Finset.mem_univ _)).1)).2
          have h1 : degIn G S (v_of idx) ≤ avail.card + Bad₀.card + (Finset.univ.biUnion A_t).card := by
            have a := Finset.card_sdiff_add_card_inter (nbrIn G S (v_of idx) \ Bad₀) (Finset.univ.biUnion A_t)
            have b := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S (v_of idx) \ Bad₀) (s₂ := Finset.univ.biUnion A_t))
            have c' := Finset.card_sdiff_add_card_inter (nbrIn G S (v_of idx)) Bad₀
            have d' := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S (v_of idx)) (s₂ := Bad₀))
            dsimp [degIn, avail]; omega
          have h2 : (Finset.univ.biUnion A_t).card ≤ t * D := by
            calc (Finset.univ.biUnion A_t).card ≤ ∑ a : Fin t, (A_t a).card := Finset.card_biUnion_le
              _ = ∑ _a : Fin t, D := Finset.sum_congr rfl fun a _ => (hAt_prop a).2
              _ = t * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have h1r : (Δ : ℝ) ≤ (avail.card : ℝ) + (Bad₀.card : ℝ) + (t : ℝ) * (D : ℝ) := by
            exact_mod_cast (hdeg_v.trans (by omega : degIn G S (v_of idx) ≤ avail.card + Bad₀.card + t * D))
          have ht_le : (t : ℝ) ≤ (k : ℝ) ^ 2 := by
            exact_mod_cast (show t ≤ k ^ 2 by rw [sq]; have : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _); omega)
          have hsum_le : ((k : ℝ) ^ 2 + 1) * (D : ℝ) + (Bad₀.card : ℝ) ≤ (Δ : ℝ) := by
            have h1' : ((k : ℝ) ^ 2 + 1) * (D : ℝ) + (Bad₀.card : ℝ) ≤
                (2 * (k : ℝ) ^ 2 + 4) * (Real.log n) ^ (5 * k_exp) + (Real.log n) ^ 4 := by
              have hmul := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ (k : ℝ) ^ 2 + 1)
              have hnn1 : 0 ≤ (k : ℝ) ^ 2 * (Real.log n) ^ (5 * k_exp) := by positivity
              have hnn2 : 0 ≤ (Real.log n) ^ (5 * k_exp) := by positivity
              linarith only [hmul, hBad₀_card, hnn1, hnn2]
            linarith only [h1', hn_Delta, hΔ_ge]
          have hDt : (t : ℝ) * (D : ℝ) + (D : ℝ) ≤ ((k : ℝ) ^ 2 + 1) * (D : ℝ) := by
            have := mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg D)
            linarith only [this]
          have hDr : (D : ℝ) ≤ (avail.card : ℝ) := by linarith only [h1r, hsum_le, hDt]
          exact_mod_cast hDr
        obtain ⟨A_new, hAnew_sub, hAnew_card⟩ := Finset.exists_subset_card_eq havail_ge
        refine ⟨Fin.snoc A_t A_new, ?_, ?_⟩
        · intro a
          refine Fin.lastCases ?_ ?_ a
          · simp only [Fin.snoc_last]
            exact ⟨hAnew_sub.trans Finset.sdiff_subset, hAnew_card⟩
          · intro a'
            simp only [Fin.snoc_castSucc]
            exact hAt_prop a'
        · intro a₁ a₂
          refine Fin.lastCases ?_ ?_ a₁ <;> refine Fin.lastCases ?_ ?_ a₂
          · intro hne; exact absurd rfl hne
          · intro a₂' _; simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_left]; intro w hw1 hw2
            exact (Finset.mem_sdiff.mp (hAnew_sub hw1)).2 (Finset.mem_biUnion.mpr ⟨a₂', Finset.mem_univ _, hw2⟩)
          · intro a₁' _; simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]; intro w hw1 hw2
            exact (Finset.mem_sdiff.mp (hAnew_sub hw1)).2 (Finset.mem_biUnion.mpr ⟨a₁', Finset.mem_univ _, hw2⟩)
          · intro a₂' a₁' hne
            simp only [Fin.snoc_castSucc]
            exact hAt_disj a₁' a₂' (fun h => hne (by rw [h]))
    obtain ⟨A_arr, hA_prop, hA_disj⟩ := hex_A r le_rfl
    let A_ij (i j : Fin k_vert) : Finset V := A_arr (e_idx.symm (i, j))
    let F_big (i j : Fin k_vert) : Finset V := (P_of (i, j)).support.toFinset ∪ A_ij i j
    -- Each F_big i j is an expansion of x i of size ≥ D and radius ≤ 3 * m + 1 ≤ 5 * m!
    have hFbig_exp : ∀ i j : Fin k_vert, IsExpansion G S (F_big i j) (x i) (F_big i j).card (5 * m) := by
      intro i j
      have hp := hP_prop (i, j) (Finset.mem_univ _)
      have hA_nbr : A_ij i j ⊆ nbrIn G S (v_of (i, j)) := by
        have h1 := (hA_prop (e_idx.symm (i, j))).1
        have h2 : e_idx ⟨(e_idx.symm (i, j)).val, (e_idx.symm (i, j)).isLt⟩ = (i, j) := by
          simp
        rw [h2] at h1
        exact h1.trans Finset.sdiff_subset
      have hstar : IsExpansion G S (insert (v_of (i, j)) (A_ij i j)) (v_of (i, j))
          (insert (v_of (i, j)) (A_ij i j)).card 1 := by
        refine ⟨Finset.insert_subset (hVset_S hp.1) (hA_nbr.trans (Finset.filter_subset _ _)),
          Finset.mem_insert_self _ _, rfl, ?_⟩
        intro w hw
        rw [ball_succ, Finset.mem_union]
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hwA
        · exact Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩)
        · right
          have hadj := (mem_nbrIn.mp (hA_nbr hwA)).2
          refine mem_nbrSet.mpr ⟨Finset.mem_insert_of_mem hwA, ?_, v_of (i, j),
            Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩, hadj⟩
          simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
          rintro ⟨h, _⟩; exact hadj.ne' h
      have hpu := isExpansion_path_union (P_of (i, j)) hp.2.1 hp.2.2.2.1 hstar
      have heq_set : (P_of (i, j)).support.toFinset ∪ insert (v_of (i, j)) (A_ij i j) = F_big i j := by
        ext w; simp only [F_big, Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl (SimpleGraph.Walk.end_mem_support _)
          · exact Or.inr h
        · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      rw [heq_set] at hpu
      have hm1 : 1 ≤ m := by omega
      have hlen3m := hp.2.2.1
      exact isExpansion_mono hpu Subset.rfl (by omega)
    have hFbig_card : ∀ i j : Fin k_vert, D ≤ (F_big i j).card := fun i j => by
      dsimp [F_big, A_ij]
      rw [← (hA_prop (e_idx.symm (i, j))).2]
      exact Finset.card_le_card Finset.subset_union_right
    have hFbig_disjCX : ∀ i j : Fin k_vert, Disjoint (F_big i j \ {x i}) (C ∪ X) := by
      intro i j
      rw [Finset.disjoint_left]
      intro w hw hwCX
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at hw
      rcases hw.1 with hwP | hwA
      · rw [List.mem_toFinset] at hwP
        have hne_v : w ≠ v_of (i, j) := by
          rintro rfl
          rcases Finset.mem_union.mp hwCX with hwC | hwX
          · exact Finset.disjoint_left.mp hVset_disjC (hP_prop (i, j) (Finset.mem_univ _)).1 hwC
          · exact Finset.disjoint_left.mp hVset_disjX (hP_prop (i, j) (Finset.mem_univ _)).1 hwX
        exact (hP_prop (i, j) (Finset.mem_univ _)).2.2.2.2 w hwP hw.2 hne_v
          (Finset.mem_union_left _ hwCX)
      · have hnotBad := (Finset.mem_sdiff.mp ((hA_prop (e_idx.symm (i, j))).1 hwA)).2
        exact hnotBad (by simp only [Bad₀, Finset.mem_union] at hwCX ⊢; tauto)
    have hFbig_disj : ∀ i₁ j₁ i₂ j₂ : Fin k_vert, (i₁, j₁) ≠ (i₂, j₂) →
        Disjoint (F_big i₁ j₁ \ {x i₁}) (F_big i₂ j₂ \ {x i₂}) := by
      intro i₁ j₁ i₂ j₂ hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at hw1 hw2
      rcases hw1.1 with hwP1 | hwA1 <;> rcases hw2.1 with hwP2 | hwA2
      · exact Finset.disjoint_left.mp (hP_disj (i₁, j₁) (Finset.mem_univ _) (i₂, j₂) (Finset.mem_univ _) hne).2
          (Finset.mem_sdiff.mpr ⟨hwP1, Finset.mem_singleton.not.mpr hw1.2⟩)
          (Finset.mem_sdiff.mpr ⟨hwP2, Finset.mem_singleton.not.mpr hw2.2⟩)
      · have hnotBad := (Finset.mem_sdiff.mp ((hA_prop (e_idx.symm (i₂, j₂))).1 hwA2)).2
        exact hnotBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₁, j₁), Finset.mem_univ _, hwP1⟩))
      · have hnotBad := (Finset.mem_sdiff.mp ((hA_prop (e_idx.symm (i₁, j₁))).1 hwA1)).2
        exact hnotBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₂, j₂), Finset.mem_univ _, hwP2⟩))
      · exact Finset.disjoint_left.mp (hA_disj _ _ (fun h => hne (e_idx.symm.injective h))) hwA1 hwA2
    have htrim : ∀ i j : Fin k_vert, ∃ Fij ⊆ F_big i j, IsExpansion G S Fij (x i) D (5 * m) :=
      fun i j => prop_trimming G S (F_big i j) (x i) (hFbig_exp i j) hD_ge1 (hFbig_card i j)
    exact ⟨fun i j => Classical.choose (htrim i j),
      fun i j => (Classical.choose_spec (htrim i j)).2,
      fun i j => (hFbig_disjCX i j).mono_left (Finset.sdiff_subset_sdiff (Classical.choose_spec (htrim i j)).1 Subset.rfl),
      fun i₁ j₁ i₂ j₂ hne => (hFbig_disj i₁ j₁ i₂ j₂ hne).mono
        (Finset.sdiff_subset_sdiff (Classical.choose_spec (htrim i₁ j₁)).1 Subset.rfl)
        (Finset.sdiff_subset_sdiff (Classical.choose_spec (htrim i₂ j₂)).1 Subset.rfl)⟩
  · -- ========================================================================
    -- CASE II: Few high-degree vertices outside C (|(L \ C)| < 2 * r)
    -- ========================================================================
    push Not at hcase1
    set S' : Finset V := S \ L
    set X_lo_idx : Finset (Fin k_vert) := Finset.univ.filter (fun i => x i ∉ L)
    set r' : ℕ := X_lo_idx.card * k_vert
    set L0 : ℕ := ℓ₀_lim + 1
    -- Every vertex in S' has degree < Δ inside S, hence ≤ Δ inside S'!
    have hmax_S' : ∀ v ∈ S', degIn G S' v ≤ Δ := by
      intro v hv
      have h1 : degIn G S' v ≤ degIn G S v :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      have h2 : ¬ (Δ ≤ degIn G S v) := fun h =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
      omega
    have hS'_card_ge : n / 2 ≤ (S'.card : ℝ) := by
      have hL_le : L.card ≤ (L \ C).card + C.card := by
        have := Finset.card_sdiff_add_card_inter L C
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := L) (s₂ := C))
        omega
      have hS'_eq : S.card ≤ S'.card + L.card := by
        have := Finset.card_sdiff_add_card_inter S L
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := L))
        dsimp [S']; omega
      have h1r : n ≤ (S'.card : ℝ) + ((L \ C).card : ℝ) + (C.card : ℝ) := by
        dsimp [n]
        exact_mod_cast (show S.card ≤ S'.card + (L \ C).card + C.card by omega)
      have h2r_le : ((L \ C).card : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
        have h1 : (L \ C).card ≤ 2 * (k ^ 2) := by
          have : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
          rw [sq]; omega
        exact_mod_cast h1
      linarith only [h1r, h2r_le, hC_card, hn_S'_half]
    -- Step II.1: Pick r' vertices w : Fin r' → V in S' whose (5 * L0)-balls in S' are
    -- pairwise disjoint and disjoint from X ∪ C!
    have hex_w : ∀ s ≤ r', ∃ w : Fin s → V,
        (∀ a : Fin s, w a ∈ S' ∧ Disjoint (ball G S' {w a} (5 * L0)) (X ∪ C)) ∧
        (∀ a₁ a₂ : Fin s, a₁ ≠ a₂ → Disjoint (ball G S' {w a₁} (5 * L0)) (ball G S' {w a₂} (5 * L0))) := by
      intro s hs
      induction s with
      | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
      | succ s ih =>
        obtain ⟨w, hw_prop, hw_disj⟩ := ih (by omega)
        let Seed : Finset V := (Finset.univ.image w ∪ X ∪ C) ∩ S'
        let Covered : Finset V := ball G S' Seed (10 * L0)
        have hCov_lt : (Covered.card : ℝ) < n / 2 := by
          have h1 : Covered.card ≤ Seed.card * (Δ + 1) ^ (10 * L0) := card_ball_le_pow_maxDeg hmax_S' (10 * L0)
          have hSeed : (Seed.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 + 2 * Real.log n := by
            have ha : Seed.card ≤ (Finset.univ.image w).card + X.card + C.card := by
              have hsub : Seed ⊆ Finset.univ.image w ∪ X ∪ C := Finset.inter_subset_left
              have b := Finset.card_le_card hsub
              have c' := Finset.card_union_le (Finset.univ.image w ∪ X) C
              have d' := Finset.card_union_le (Finset.univ.image w) X
              omega
            have hb : (Finset.univ.image w).card ≤ s := Finset.card_image_le.trans (by simp)
            have hc : s + k_vert ≤ 4 * (k ^ 2) := by
              have : r' ≤ r := Nat.mul_le_mul_right k_vert (Finset.card_le_univ X_lo_idx |>.trans (by simp))
              have : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
              have hkv_k : k_vert ≤ k := le_max_left _ _
              have : k_vert ≤ k * k := by nlinarith only [hk_v, hkv_k]
              rw [sq]; omega
            have h1r : (Seed.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 + (C.card : ℝ) := by
              rw [hX_card] at ha
              exact_mod_cast (show Seed.card ≤ 4 * k ^ 2 + C.card by omega)
            linarith only [h1r, hC_card]
          have hpow_le : (((Δ + 1 : ℕ) : ℝ) ^ (10 * L0)) ≤
              Real.exp ((200 * (k_exp : ℝ) + 200) * (Real.log (Real.log n)) ^ 6) := by
            have hΔ1 : ((Δ + 1 : ℕ) : ℝ) ≤ (Real.log n) ^ (10 * k_exp + 1) := by
              push_cast
              have h1' : (1 : ℝ) ≤ (Real.log n) ^ (10 * k_exp) := one_le_pow₀ (by linarith only [hlogn_ge100])
              have h2' : (Real.log n) ^ (10 * k_exp) * 2 ≤ (Real.log n) ^ (10 * k_exp + 1) := by
                rw [pow_succ]
                exact mul_le_mul_of_nonneg_left (by linarith only [hlogn_ge100]) (by positivity)
              linarith only [hΔ_le, h1', h2']
            have hlog_Δ1 : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ ((10 * k_exp + 1 : ℕ) : ℝ) * Real.log (Real.log n) := by
              have h := Real.log_le_log (by positivity) hΔ1
              rwa [Real.log_pow] at h
            have hll_ge4 : (4 : ℝ) ≤ Real.log (Real.log n) := by
              have : Real.exp 4 ≤ Real.log n := by
                have h1' : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
                have h2' : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
                have h3' := pow_lt_pow_left₀ h1' (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
                norm_num at h3'; linarith only [h2', h3', hlogn_ge100]
              exact (Real.le_log_iff_exp_le hlogn_pos).mpr this
            have h10L0 : ((10 * L0 : ℕ) : ℝ) ≤ 10 * (Real.log (Real.log n)) ^ 5 + 10 := by
              have hfl : (ℓ₀_lim : ℝ) ≤ (Real.log (Real.log n)) ^ 5 := Nat.floor_le (by positivity)
              dsimp [L0]; push_cast; linarith only [hfl]
            rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
            have h1' : ((10 * L0 : ℕ) : ℝ) * Real.log ((Δ + 1 : ℕ) : ℝ) ≤
                (10 * (Real.log (Real.log n)) ^ 5 + 10) * (((10 * k_exp + 1 : ℕ) : ℝ) * Real.log (Real.log n)) :=
              mul_le_mul h10L0 hlog_Δ1 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Δ + 1 by omega))) (by positivity)
            -- Note: 10 * (10 k_exp + 1) = 100 k_exp + 10... wait: hn_case2_ball had (10 k_exp + 2) * (log log n)^6!
            -- WAIT A SECOND! 10 * L0 * (10 k_exp + 1) ≈ 100 * k_exp * (log log n)^6, NOT (10 k_exp + 2) * (log log n)^6!!
            -- Good catch!! Let's bump (10 * k_exp + 2) in ha4 to (200 * k_exp + 200)!
            have h6_big : (10 * (Real.log (Real.log n)) ^ 5 + 10) * (((10 * k_exp + 1 : ℕ) : ℝ) * Real.log (Real.log n)) ≤
                (200 * (k_exp : ℝ) + 200) * (Real.log (Real.log n)) ^ 6 := by
              have h5 : (1 : ℝ) ≤ (Real.log (Real.log n)) ^ 5 := one_le_pow₀ (by linarith only [hll_ge4])
              have h6 : (Real.log (Real.log n)) ^ 6 = (Real.log (Real.log n)) ^ 5 * Real.log (Real.log n) := by ring
              have hll_pos : 0 < Real.log (Real.log n) := by linarith only [hll_ge4]
              have hA : 10 * (Real.log (Real.log n)) ^ 5 + 10 ≤ 20 * (Real.log (Real.log n)) ^ 5 := by linarith only [h5]
              have hB : 20 * ((10 * k_exp + 1 : ℕ) : ℝ) ≤ 200 * (k_exp : ℝ) + 200 := by
                push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k_exp]
              have hmul1 : (10 * (Real.log (Real.log n)) ^ 5 + 10) * (((10 * k_exp + 1 : ℕ) : ℝ) * Real.log (Real.log n)) ≤
                  (20 * (Real.log (Real.log n)) ^ 5) * (((10 * k_exp + 1 : ℕ) : ℝ) * Real.log (Real.log n)) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
              have hmul2 : (20 * ((10 * k_exp + 1 : ℕ) : ℝ)) * (Real.log (Real.log n)) ^ 6 ≤
                  (200 * (k_exp : ℝ) + 200) * (Real.log (Real.log n)) ^ 6 :=
                mul_le_mul_of_nonneg_right hB (by positivity)
              have heq : (20 * (Real.log (Real.log n)) ^ 5) * (((10 * k_exp + 1 : ℕ) : ℝ) * Real.log (Real.log n)) =
                  (20 * ((10 * k_exp + 1 : ℕ) : ℝ)) * (Real.log (Real.log n)) ^ 6 := by rw [h6]; ring
              linarith only [hmul1, hmul2, heq]
            exact h1'.trans h6_big
          have h1r : (Covered.card : ℝ) ≤ (Seed.card : ℝ) * (((Δ + 1 : ℕ) : ℝ) ^ (10 * L0)) := by exact_mod_cast h1
          have hprod := mul_le_mul hSeed hpow_le (by positivity) (by positivity)
          exact lt_of_le_of_lt (h1r.trans hprod) hn_case2_ball
        have hex_u : ∃ u ∈ S', u ∉ Covered := by
          by_contra hnone; push Not at hnone
          have hle : (S'.card : ℝ) ≤ (Covered.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hnone)
          linarith only [hS'_card_ge, hCov_lt, hle]
        obtain ⟨u, huS', hu_notCov⟩ := hex_u
        -- Since u ∉ ball G S' Seed (10 * L0), ball G S' {u} (5 * L0) is disjoint from X ∪ C and from ball G S' {w a} (5 * L0)!
        have hu_disj_XC : Disjoint (ball G S' {u} (5 * L0)) (X ∪ C) := by
          rw [Finset.disjoint_left]
          intro z hzu hzXC
          have hzS' : z ∈ S' := ball_subset_S G S' {u} (5 * L0) hzu
          have hzSeed : z ∈ Seed := by
            refine Finset.mem_inter.mpr ⟨?_, hzS'⟩
            rcases Finset.mem_union.mp hzXC with hzX | hzC
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzX)
            · exact Finset.mem_union_right _ hzC
          obtain ⟨a, ha, p, hp, hplen, hpsup⟩ := (mem_ball_iff_exists_path G S' {u} (5 * L0) z).mp hzu
          have hau : a = u := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
          subst a
          apply hu_notCov
          rw [mem_ball_iff_exists_path]
          exact ⟨z, Finset.mem_inter.mpr ⟨hzSeed, hzS'⟩, p.reverse, hp.reverse, by simp; omega,
            fun y hy => hpsup y (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy)⟩
        have hu_disj_w : ∀ a : Fin s, Disjoint (ball G S' {u} (5 * L0)) (ball G S' {w a} (5 * L0)) := by
          intro a
          rw [Finset.disjoint_left]
          intro z hzu hzw
          obtain ⟨a1, ha1, p1, _, hlen1, hsup1⟩ := (mem_ball_iff_exists_path G S' {u} (5 * L0) z).mp hzu
          obtain ⟨a2, ha2, p2, _, hlen2, hsup2⟩ := (mem_ball_iff_exists_path G S' {w a} (5 * L0) z).mp hzw
          have ha1eq : a1 = u := Finset.mem_singleton.mp (Finset.mem_inter.mp ha1).1
          have ha2eq : a2 = w a := Finset.mem_singleton.mp (Finset.mem_inter.mp ha2).1
          subst a1; subst a2
          let q := (p2.append p1.reverse).bypass
          apply hu_notCov
          rw [mem_ball_iff_exists_path]
          refine ⟨w a, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)), (hw_prop a).1⟩, (hw_prop a).1⟩,
            q, SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
          · calc q.length ≤ (p2.append p1.reverse).length := SimpleGraph.Walk.length_bypass_le_length _
              _ = p2.length + p1.length := by simp
              _ ≤ 5 * L0 + 5 * L0 := Nat.add_le_add hlen2 hlen1
              _ = 10 * L0 := by omega
          · intro y hy
            have hy' := SimpleGraph.Walk.support_bypass_subset_support _ hy
            rw [SimpleGraph.Walk.mem_support_append_iff] at hy'
            rcases hy' with h1 | h2
            · exact hsup2 y h1
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact hsup1 y h2
        refine ⟨Fin.snoc w u, ?_, ?_⟩
        · intro a
          refine Fin.lastCases ?_ ?_ a
          · simp only [Fin.snoc_last]; exact ⟨huS', hu_disj_XC⟩
          · intro a'; simp only [Fin.snoc_castSucc]; exact hw_prop a'
        · intro a₁ a₂
          refine Fin.lastCases ?_ ?_ a₁ <;> refine Fin.lastCases ?_ ?_ a₂
          · intro hne; exact absurd rfl hne
          · intro a₂' _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hu_disj_w a₂'
          · intro a₁' _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact (hu_disj_w a₁').symm
          · intro a₂' a₁' hne; simp only [Fin.snoc_castSucc]; exact hw_disj a₁' a₂' (fun h => hne (by rw [h]))
    obtain ⟨w, hw_prop, hw_disj⟩ := hex_w r' le_rfl
    -- Step II.2: Expand each w a inside S' \ C using limit_contact + prop_trimming to get (Δ, L0)-expansion F_w a!
    have hex_Fw : ∀ a : Fin r', ∃ Fa ⊆ ball G (S' \ C) {w a} L0, IsExpansion G (S' \ C) Fa (w a) Δ L0 := by
      intro a
      set Aw : Finset V := ball G (S' \ C) {w a} 1
      have hwa_S' : w a ∈ S' := (hw_prop a).1
      have hwa_S : w a ∈ S := (Finset.mem_sdiff.mp hwa_S').1
      have hwa_notC : w a ∉ C := fun hC =>
        Finset.disjoint_left.mp (hw_prop a).2
          (ball_mono_radius G S' {w a} (Nat.zero_le _) (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hwa_S'⟩))
          (Finset.mem_union_right _ hC)
      have hAw_card : d / 2 ≤ (Aw.card : ℝ) := by
        have hsub : nbrIn G S (w a) \ ((L \ C) ∪ (nbrIn G S (w a) ∩ C)) ⊆ Aw := by
          intro u hu
          rw [Finset.mem_sdiff, mem_nbrIn, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hu
          dsimp [Aw]; rw [ball_succ, Finset.mem_union]; right
          rw [mem_nbrSet]
          have hu_notC : u ∉ C := fun hC => hu.2 (Or.inr ⟨mem_nbrIn.mpr hu.1, hC⟩)
          have hu_notL : u ∉ L := fun hL => hu.2 (Or.inl ⟨hL, hu_notC⟩)
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu.1.1, hu_notL⟩, hu_notC⟩, ?_, w a,
            Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨hwa_S', hwa_notC⟩⟩, hu.1.2⟩
          simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
          rintro ⟨h, _⟩; exact hu.1.2.ne' h
        have hC_nbr : (nbrIn G S (w a) ∩ C).card ≤ 5 := by
          have hsub' : nbrIn G S (w a) ∩ C ⊆ ball G S {w a} 1 ∩ C := by
            intro u hu; rw [Finset.mem_inter, mem_nbrIn] at hu
            refine Finset.mem_inter.mpr ⟨?_, hu.2⟩
            rw [ball_succ, Finset.mem_union]; right
            refine mem_nbrSet.mpr ⟨hu.1.1, ?_, w a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hwa_S⟩, hu.1.2⟩
            simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
            rintro ⟨h, _⟩; exact hu.1.2.ne' h
          exact (Finset.card_le_card hsub').trans (card_ball_inter_shortest_cycle hmin_c (w a) 1)
        have h1 : degIn G S (w a) ≤ Aw.card + (L \ C).card + 5 := by
          have hA1 := Finset.card_sdiff_add_card_inter (nbrIn G S (w a)) ((L \ C) ∪ (nbrIn G S (w a) ∩ C))
          have hA2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S (w a)) (s₂ := (L \ C) ∪ (nbrIn G S (w a) ∩ C)))
          have hA3 := Finset.card_union_le (L \ C) (nbrIn G S (w a) ∩ C)
          have hA4 := Finset.card_le_card hsub
          dsimp [degIn]; omega
        have hLC_le : (L \ C).card ≤ 2 * (k ^ 2) := by
          have : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
          rw [sq]; omega
        have h1r : (degIn G S (w a) : ℝ) ≤ (Aw.card : ℝ) + 2 * (k : ℝ) ^ 2 + 5 := by
          exact_mod_cast (show degIn G S (w a) ≤ Aw.card + 2 * k ^ 2 + 5 by omega)
        have hdeg_wa := hmindeg (w a) hwa_S
        have hk2_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
        linarith only [h1r, hdeg_wa, hd_k2, hk2_nn]
      have hAw_t2 : ε₂ * d / 2 ≤ (Aw.card : ℝ) := by nlinarith only [hAw_card, hε₂_lt, hd_pos]
      have hAw_lim : HasLimitedContact G S Aw C K_lim := by
        intro i hi
        have hsub : nbrSet G S (ball G (S \ C) Aw (i - 1)) ∩ C ⊆ ball G S {w a} (i + 1) ∩ C := by
          intro u hu
          rw [Finset.mem_inter, mem_nbrSet] at hu
          refine Finset.mem_inter.mpr ⟨?_, hu.2⟩
          rcases hu.1 with ⟨huS, _, z, hz, hadj⟩
          have hz1 : z ∈ ball G S (ball G S {w a} 1) (i - 1) :=
            (ball_mono_S Finset.sdiff_subset (i - 1)
              (ball_mono_A (ball_mono_S (Finset.sdiff_subset.trans Finset.sdiff_subset) 1) (i - 1) hz))
          rw [← ball_add, show 1 + (i - 1) = i by omega] at hz1
          rw [ball_succ, Finset.mem_union]
          by_cases hmem : u ∈ ball G S {w a} i
          · exact Or.inl hmem
          · exact Or.inr (mem_nbrSet.mpr ⟨huS, hmem, z, hz1, hadj⟩)
        have h1 := (Finset.card_le_card hsub).trans (card_ball_inter_shortest_cycle hmin_c (w a) (i + 1))
        have hK10 : 10 ≤ K_lim := by dsimp [K_lim]; nlinarith only [hk_ge1]
        nlinarith only [h1, hK10, hi]
      have hLC_sub : L \ C ⊆ S \ Aw := by
        intro u hu
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨(Finset.filter_subset _ S) hu.1, fun hAw => ?_⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (ball_subset_S G (S' \ C) {w a} 1 hAw)).1).2 hu.1
      have hC_sub : C ⊆ S \ Aw := by
        intro u hu
        rw [Finset.mem_sdiff]
        exact ⟨hmin_c.2.1 u (List.mem_toFinset.mp hu), fun hAw =>
          (Finset.mem_sdiff.mp (ball_subset_S G (S' \ C) {w a} 1 hAw)).2 hu⟩
      have hLC_rho : ((L \ C).card : ℝ) ≤ (Aw.card : ℝ) * rho (Aw.card : ℝ) ε₁ (ε₂ * d) / 4 := by
        have h15_t : 15 ≤ ε₂ * d := by have := (div_le_iff₀ hε₂).mp hd_15; linarith only [this]
        have ht_pos : 0 < ε₂ * d := mul_pos hε₂ hd_pos
        have hAw_le_n : (Aw.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card ((ball_subset_S G _ _ 1).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
        have hrho_n : ε₁ / (Real.log n) ^ 2 ≤ rho n ε₁ (ε₂ * d) := by
          dsimp [rho]; rw [if_neg (by nlinarith only [hd_le, hε₂_lt, hd_pos])]
          have harg : 15 * n / (ε₂ * d) ≤ n := by rw [div_le_iff₀ ht_pos]; nlinarith only [h15_t, hn_pos]
          have hlog_pos : 0 < Real.log (15 * n / (ε₂ * d)) := by
            have h3 : (3 : ℝ) ≤ 15 * n / (ε₂ * d) := by rw [le_div_iff₀ ht_pos]; nlinarith only [hd_le, hε₂_lt, hd_pos]
            exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
          exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
            (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) harg) 2)
        have hrho_Aw : ε₁ / (Real.log n) ^ 2 ≤ rho (Aw.card : ℝ) ε₁ (ε₂ * d) :=
          hrho_n.trans (rho_anti hε₁ ht_pos (by linarith only [hAw_t2, ht_pos]) hAw_le_n)
        have hLC_le : ((L \ C).card : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
          have : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
          exact_mod_cast (show (L \ C).card ≤ 2 * k ^ 2 by rw [sq]; omega)
        have h1 : 2 * (k : ℝ) ^ 2 ≤ ε₁ * (n / 2) / (4 * (Real.log n) ^ 2) := hn_L_rho
        -- Wait: we need (d / 2) instead of (n / 2)! Good catch — hn_L_rho holds for d too since d ≥ d₀!
        have hd_L_rho : 2 * (k : ℝ) ^ 2 ≤ ε₁ * (d / 2) / (4 * (Real.log d) ^ 2) := (hd₀_prop d hd_d₀).2.2.2.2.2.2.2.2.2.2.2
        -- Wait: we have (log n)^2 in denominator, not (log d)^2!
        -- Actually Aw.card ≥ d / 2, so rho(Aw.card) ≥ ε₁ / (log (15 * Aw.card / (ε₂ * d)))^2 ≥ ε₁ / (log (15 * n / (ε₂ * d)))^2!
        -- Wait: if Aw.card is much smaller than n (say d ≪ n), then |Aw| * rho(|Aw|) is AT LEAST (d/2) * rho(d/2)!!
        -- YES!! By `mul_rho_mono`, `x ↦ x * rho x` is INCREASING on `[t / 2, ∞)`!
        -- So `(Aw.card) * rho(Aw.card) ≥ (d / 2) * rho(d / 2)`!
        -- And `rho(d / 2) = ε₁ / (log (15 * (d / 2) / (ε₂ * d)))^2 = ε₁ / (log (15 / (2 * ε₂)))^2`, which is a CONSTANT depending ONLY on ε₁, ε₂!
        -- Wait: `15 * (d / 2) / (ε₂ * d) = 15 / (2 * ε₂) ≤ d` (since `15 / ε₂ ≤ d`!), so `rho(d / 2) ≥ ε₁ / (log d)^2`!!
        -- BOOM!! `(Aw.card) * rho(Aw.card) / 4 ≥ (d / 2) * rho(d / 2) / 4 ≥ (d / 2) * (ε₁ / (log d)^2) / 4 ≥ 2 * k^2`!!
        have hmono := mul_rho_mono hε₁ ht_pos (by nlinarith only [hε₂_lt, hd_pos] : ε₂ * d / 2 ≤ d / 2) hAw_card
        have hrho_d2 : ε₁ / (Real.log d) ^ 2 ≤ rho (d / 2) ε₁ (ε₂ * d) := by
          dsimp [rho]; rw [if_neg (by nlinarith only [hε₂_lt, hd_pos])]
          have harg : 15 * (d / 2) / (ε₂ * d) ≤ d := by rw [div_le_iff₀ ht_pos]; nlinarith only [h15_t, hd_pos]
          have hlog_pos : 0 < Real.log (15 * (d / 2) / (ε₂ * d)) := by
            have h3 : (3 : ℝ) ≤ 15 * (d / 2) / (ε₂ * d) := by rw [le_div_iff₀ ht_pos]; nlinarith only [hε₂_lt, hd_pos]
            exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
          exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
            (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) harg) 2)
        have h2 : ε₁ * (d / 2) / (4 * (Real.log d) ^ 2) ≤ (d / 2) * rho (d / 2) ε₁ (ε₂ * d) / 4 := by
          have hmul := mul_le_mul_of_nonneg_left hrho_d2 (by positivity : (0 : ℝ) ≤ d / 2)
          have heq : d / 2 * (ε₁ / (Real.log d) ^ 2) / 4 = ε₁ * (d / 2) / (4 * (Real.log d) ^ 2) := by ring
          linarith only [hmul, heq]
        linarith only [hLC_le, hd_L_rho, h2, hmono]
      have hbig_w := (hlim_K G S Aw (L \ C) ∅ C d hd_d1 hd_le hexp
        ((ball_subset_S G _ _ 1).trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
        hLC_sub (Finset.empty_subset _) hC_sub hAw_t2 hLC_rho
        (Finset.disjoint_empty_right _) (by simp) hAw_lim).1
      have hset_eq : S \ (L \ C ∪ ∅ ∪ C) = S' \ C := by
        ext u; simp only [S', Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty, or_false]; tauto
      rw [hset_eq] at hbig_w
      have hball_eq : ball G (S' \ C) Aw ℓ₀_lim = ball G (S' \ C) {w a} L0 := by
        dsimp [Aw, L0]; rw [← ball_add, Nat.add_comm]
      rw [hball_eq] at hbig_w
      have hΔ_le_ball : Δ ≤ (ball G (S' \ C) {w a} L0).card := by
        have hm_pow : (Δ : ℝ) ≤ (m_lim : ℝ) ^ (400 * K_lim) := by
          have h1 : (Real.log n) ^ (10 * k_exp) ≤ ((Real.log n) ^ 3) ^ (400 * K_lim) := by
            rw [← pow_mul]
            apply pow_le_pow_right₀ (by linarith only [hlogn_ge100])
            have : k_exp ≤ k := le_max_right _ _
            dsimp [K_lim]; nlinarith only [this, hk_ge1]
          exact hΔ_le.trans (h1.trans (pow_le_pow_left₀ (by positivity) hmlim_ge_log3 _))
        exact_mod_cast (hm_pow.trans hbig_w.le)
      have hΔ_ge1 : 1 ≤ Δ := by dsimp [Δ]; nlinarith only [hD_ge1]
      exact prop_trimming G (S' \ C) (ball G (S' \ C) {w a} L0) (w a)
        (isExpansion_of_ball G (S' \ C) (Finset.mem_sdiff.mpr ⟨hwa_S', hwa_notC⟩) L0) hΔ_ge1 hΔ_le_ball
    let F_w (a : Fin r') : Finset V := Classical.choose (hex_Fw a)
    have hFw_sub : ∀ a : Fin r', F_w a ⊆ ball G (S' \ C) {w a} L0 := fun a => (Classical.choose_spec (hex_Fw a)).1
    have hFw_exp : ∀ a : Fin r', IsExpansion G (S' \ C) (F_w a) (w a) Δ L0 := fun a => (Classical.choose_spec (hex_Fw a)).2
    have hFw_disj : ∀ a₁ a₂ : Fin r', a₁ ≠ a₂ → Disjoint (F_w a₁) (F_w a₂) := fun a₁ a₂ hne =>
      (hw_disj a₁ a₂ hne).mono
        ((hFw_sub a₁).trans ((ball_mono_S Finset.sdiff_subset L0).trans (ball_mono_radius G S' {w a₁} (by omega))))
        ((hFw_sub a₂).trans ((ball_mono_S Finset.sdiff_subset L0).trans (ball_mono_radius G S' {w a₂} (by omega))))
    set VF : Finset V := Finset.univ.biUnion F_w
    -- Step II.3: Maximal path collection E ⊆ X_lo_idx × Fin k_vert from x p.1 to F_w (a_of p)!
    set Dom : Finset (Fin k_vert × Fin k_vert) := X_lo_idx ×ˢ Finset.univ
    have hDom_card : Dom.card = r' := by
      dsimp [Dom, r']; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    let GoodP2 (E : Finset (Fin k_vert × Fin k_vert)) (sumLen : ℕ) : Prop :=
      E ⊆ Dom ∧
      ∃ (a_of : Fin k_vert × Fin k_vert → Fin r') (v_of : Fin k_vert × Fin k_vert → V)
        (P_of : ∀ p, G.Walk (x p.1) (v_of p)),
        (∑ p ∈ E, (P_of p).length = sumLen) ∧
        (∀ p ∈ E, v_of p ∈ F_w (a_of p) ∧ (P_of p).IsPath ∧ (P_of p).length ≤ 3 * m ∧
          (∀ w ∈ (P_of p).support, w ∈ S') ∧
          (∀ w ∈ (P_of p).support, w ≠ x p.1 → w ≠ v_of p → w ∉ C ∪ X ∪ VF)) ∧
        (∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁ ≠ p₂ →
          a_of p₁ ≠ a_of p₂ ∧
          Disjoint ((P_of p₁).support.toFinset \ {x p₁.1}) ((P_of p₂).support.toFinset \ {x p₂.1}))
    -- Note: if r' = 0 (i.e. X_lo_idx = ∅, every x i ∈ L!), we don't even need a_of when E = ∅!
    -- Handle r' = 0 cleanly by splitting on X_lo_idx.Nonempty!
    have hex_lo : ∃ F_lo : ∀ i : Fin k_vert, i ∈ X_lo_idx → Fin k_vert → Finset V,
        (∀ i hi j, IsExpansion G S' (F_lo i hi j) (x i) D (5 * m)) ∧
        (∀ i hi j, Disjoint (F_lo i hi j \ {x i}) (C ∪ X)) ∧
        (∀ i₁ hi₁ j₁ i₂ hi₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
          Disjoint (F_lo i₁ hi₁ j₁ \ {x i₁}) (F_lo i₂ hi₂ j₂ \ {x i₂})) := by
      by_cases hr'0 : r' = 0
      · have hXlo_e : X_lo_idx = ∅ := by
          rw [← Finset.card_eq_zero]
          dsimp [r'] at hr'0
          rcases Nat.mul_eq_zero.mp hr'0 with h | h
          · exact h
          · omega
        exact ⟨fun i hi _ => absurd (hXlo_e ▸ hi) (Finset.notMem_empty i),
          fun i hi _ => absurd (hXlo_e ▸ hi) (Finset.notMem_empty i),
          fun i hi _ => absurd (hXlo_e ▸ hi) (Finset.notMem_empty i),
          fun i₁ hi₁ _ _ _ _ _ => absurd (hXlo_e ▸ hi₁) (Finset.notMem_empty i₁)⟩
      have hr'_pos : 0 < r' := Nat.pos_of_ne_zero hr'0
      have hGoodP2_empty : GoodP2 ∅ 0 :=
        ⟨Finset.empty_subset _, fun _ => ⟨0, hr'_pos⟩, fun p => x p.1, fun _ => .nil,
          by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
      let validCard2 := (Finset.range (r' + 1)).filter (fun sz => ∃ E sumLen, E.card = sz ∧ GoodP2 E sumLen)
      have hvc2_ne : validCard2.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ∅, 0, Finset.card_empty, hGoodP2_empty⟩⟩
      obtain ⟨szMax, hsz_mem, hsz_max⟩ := Finset.exists_max_image validCard2 id hvc2_ne
      have hsz_ex : ∃ sumLen, ∃ E, E.card = szMax ∧ GoodP2 E sumLen := by
        rcases (Finset.mem_filter.mp hsz_mem).2 with ⟨E, sL, hEc, hG⟩; exact ⟨sL, E, hEc, hG⟩
      let minLen := Nat.find hsz_ex
      obtain ⟨E, hE_card, hE_sub_Dom, a_of, v_of, P_of, hsumLen, hP_prop, hP_disj⟩ := Nat.find_spec hsz_ex
      -- Prove E = Dom!
      have hE_Dom : E = Dom := by
        by_contra hE_ne
        have hex_p0 : ∃ p₀ ∈ Dom, p₀ ∉ E := by
          by_contra hnone; push Not at hnone
          exact hE_ne (Finset.Subset.antisymm hE_sub_Dom hnone)
        obtain ⟨p₀, hp₀_Dom, hp₀_notE⟩ := hex_p0
        set x₀ : V := x p₀.1
        have hx₀_notL : x₀ ∉ L := (Finset.mem_filter.mp (Finset.mem_product.mp hp₀_Dom).1).2
        have hx₀_S : x₀ ∈ S := hx_S p₀.1
        have hx₀_S' : x₀ ∈ S' := Finset.mem_sdiff.mpr ⟨hx₀_S, hx₀_notL⟩
        set VP : Finset V := E.biUnion (fun p => (P_of p).support.toFinset)
        set U : Finset V := (L ∪ X ∪ VP ∪ C).erase x₀
        have hU_sub_S : U ⊆ S := by
          refine (Finset.erase_subset _ _).trans (Finset.union_subset (Finset.union_subset (Finset.union_subset
            (Finset.filter_subset _ S)
            (by intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact hx_S i))
            (Finset.biUnion_subset.mpr fun p hp => fun z hz => (Finset.mem_sdiff.mp ((hP_prop p hp).2.2.2.1 z (List.mem_toFinset.mp hz))).1))
            (fun z hz => hmin_c.2.1 z (List.mem_toFinset.mp hz)))
        have hx₀_notU : x₀ ∉ U := Finset.notMem_erase x₀ _
        have hL_sub_U : L ⊆ U := fun v hv => Finset.mem_erase.mpr
          ⟨fun h => hx₀_notL (h ▸ hv), Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))⟩
        have hSU_sub_S' : S \ U ⊆ S' := fun v hv =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun hL => (Finset.mem_sdiff.mp hv).2 (hL_sub_U hL)⟩
        have hVF_sub_S' : VF ⊆ S' := Finset.biUnion_subset.mpr fun a _ =>
          ((hFw_exp a).1).trans Finset.sdiff_subset
        have hVF_sub_S : VF ⊆ S := hVF_sub_S'.trans Finset.sdiff_subset
        have hVF_disj_XC : Disjoint VF (X ∪ C) := by
          rw [Finset.disjoint_left]
          intro v hvF hvXC
          rcases Finset.mem_biUnion.mp hvF with ⟨a, _, hva⟩
          exact Finset.disjoint_left.mp (hw_prop a).2
            (ball_mono_radius G S' {w a} (by omega) (ball_mono_S Finset.sdiff_subset L0 (hFw_sub a hva))) hvXC
        have hx₀_notVF : x₀ ∉ VF := fun h =>
          Finset.disjoint_left.mp hVF_disj_XC h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, rfl⟩))
        have hball_x0_disj_VF : Disjoint (ball G (S \ U) {x₀} L0) VF := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_biUnion.mp hz2 with ⟨a, _, hza⟩
          have hz_x0 : z ∈ ball G S' {x₀} L0 := ball_mono_S hSU_sub_S' L0 hz1
          have hz_wa : z ∈ ball G S' {w a} L0 := ball_mono_S Finset.sdiff_subset L0 (hFw_sub a hza)
          obtain ⟨a1, ha1, p1, _, hlen1, hsup1⟩ := (mem_ball_iff_exists_path G S' {x₀} L0 z).mp hz_x0
          obtain ⟨a2, ha2, p2, _, hlen2, hsup2⟩ := (mem_ball_iff_exists_path G S' {w a} L0 z).mp hz_wa
          have ha1eq : a1 = x₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha1).1
          have ha2eq : a2 = w a := Finset.mem_singleton.mp (Finset.mem_inter.mp ha2).1
          subst a1; subst a2
          let q := (p2.append p1.reverse).bypass
          have hx0_in : x₀ ∈ ball G S' {w a} (5 * L0) := by
            rw [mem_ball_iff_exists_path]
            refine ⟨w a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, (hw_prop a).1⟩,
              q, SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
            · calc q.length ≤ (p2.append p1.reverse).length := SimpleGraph.Walk.length_bypass_le_length _
                _ = p2.length + p1.length := by simp
                _ ≤ L0 + L0 := Nat.add_le_add hlen2 hlen1
                _ ≤ 5 * L0 := by omega
            · intro y hy
              have hy' := SimpleGraph.Walk.support_bypass_subset_support _ hy
              rw [SimpleGraph.Walk.mem_support_append_iff] at hy'
              rcases hy' with h1 | h2
              · exact hsup2 y h1
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact hsup1 y h2
          exact Finset.disjoint_left.mp (hw_prop a).2 hx0_in
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, rfl⟩))
        -- Swap argument inside S \ (U ∪ VF): for every p ∈ E and ℓ ≥ 1,
        -- |N_S(B^{ℓ-1}_{S \ (U ∪ VF)}(x₀)) ∩ V(P_of p)| ≤ ℓ + 1!
        have hcontact_P : ∀ p ∈ E, ∀ ℓ ≥ 1,
            (nbrSet G S (ball G (S \ (U ∪ VF)) {x₀} (ℓ - 1)) ∩ (P_of p).support.toFinset).card ≤ ℓ + 1 := by
          intro p hp ℓ hℓ
          apply card_filter_support_le_of_takeUntil_le (P_of p) (nbrSet G S (ball G (S \ (U ∪ VF)) {x₀} (ℓ - 1))) ℓ
          intro z hzP hzNbr
          by_contra hgt; push Not at hgt
          rw [mem_nbrSet] at hzNbr
          rcases hzNbr with ⟨hzS, _, u, hu_ball, hadj_uz⟩
          obtain ⟨a, ha, Q, hQp, hQlen, hQsup⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ VF)) {x₀} (ℓ - 1) u).mp hu_ball
          have hax₀ : a = x₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
          subst a
          let Qz : G.Walk x₀ z := Q.concat hadj_uz
          let Q_new : G.Walk x₀ (v_of p) := (Qz.append ((P_of p).dropUntil z hzP)).bypass
          have hQnew_lt : Q_new.length < (P_of p).length := by
            have hspec := SimpleGraph.Walk.take_spec (P_of p) hzP
            have hsum : ((P_of p).takeUntil z hzP).length + ((P_of p).dropUntil z hzP).length = (P_of p).length := by
              rw [← SimpleGraph.Walk.length_append, hspec]
            have h1 : Q_new.length ≤ Qz.length + ((P_of p).dropUntil z hzP).length :=
              (SimpleGraph.Walk.length_bypass_le_length _).trans (by rw [SimpleGraph.Walk.length_append])
            have h2 : Qz.length ≤ ℓ := by simp only [Qz, SimpleGraph.Walk.length_concat]; omega
            omega
          have hQnew_sub : ∀ y ∈ Q_new.support, y ∈ Q.support ∨ y ∈ ((P_of p).dropUntil z hzP).support := by
            intro y hy
            have hy' := SimpleGraph.Walk.support_bypass_subset_support _ hy
            rw [SimpleGraph.Walk.mem_support_append_iff] at hy'
            rcases hy' with hyQz | hyD
            · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hyQz
              rcases hyQz with hyQ | rfl
              · exact Or.inl hyQ
              · exact Or.inr (SimpleGraph.Walk.start_mem_support _)
            · exact Or.inr hyD
          have hxp_not_drop : x p.1 ∉ ((P_of p).dropUntil z hzP).support := by
            intro hmem
            have hnd := (hP_prop p hp).2.1.support_nodup
            have hspec := SimpleGraph.Walk.take_spec (P_of p) hzP
            have hsup_eq : (P_of p).support = ((P_of p).takeUntil z hzP).support ++ ((P_of p).dropUntil z hzP).support.tail := by
              conv_lhs => rw [← hspec]; exact SimpleGraph.Walk.support_append _ _
            have hzx : z ≠ x p.1 := by
              rintro rfl
              have h0 := takeUntil_start_length (P_of p) hzP
              omega
            have htail : x p.1 ∈ ((P_of p).dropUntil z hzP).support.tail := by
              cases hd : ((P_of p).dropUntil z hzP).support with
              | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
              | cons b tl =>
                have hb : b = z := by have := SimpleGraph.Walk.head_support ((P_of p).dropUntil z hzP); simp [hd] at this; exact this
                rw [hd, List.mem_cons] at hmem
                rcases hmem with h1' | h2'
                · exact absurd (h1'.trans hb).symm hzx
                · exact h2'
            rw [hsup_eq, List.nodup_append] at hnd
            exact hnd.2.2 (x p.1) (SimpleGraph.Walk.start_mem_support _) (x p.1) htail rfl
          let E' : Finset (Fin k_vert × Fin k_vert) := insert p₀ (E.erase p)
          have hp₀_not_erase : p₀ ∉ E.erase p := fun h => hp₀_notE (Finset.mem_of_mem_erase h)
          have hE'_card : E'.card = szMax := by
            rw [Finset.card_insert_of_notMem hp₀_not_erase, Finset.card_erase_of_mem hp]
            have : 1 ≤ E.card := Finset.card_pos.mpr ⟨p, hp⟩
            omega
          let a_of' : Fin k_vert × Fin k_vert → Fin r' := fun q => if q = p₀ then a_of p else a_of q
          let v_of' : Fin k_vert × Fin k_vert → V := fun q => if q = p₀ then v_of p else v_of q
          let P_of' : ∀ q, G.Walk (x q.1) (v_of' q) := fun q =>
            if hq : q = p₀ then walkCast (by rw [hq]) (by simp [v_of', hq]) Q_new
            else walkCast rfl (by simp [v_of', hq]) (P_of q)
          have hE'_sum : ∑ q ∈ E', (P_of' q).length < minLen := by
            rw [Finset.sum_insert hp₀_not_erase]
            have h1 : (P_of' p₀).length = Q_new.length := by simp [P_of']
            have h2 : ∑ q ∈ E.erase p, (P_of' q).length = ∑ q ∈ E.erase p, (P_of q).length := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hne : q ≠ p₀ := fun h => hp₀_not_erase (h ▸ hq)
              simp [P_of', hne]
            have h3 : (P_of p).length + ∑ q ∈ E.erase p, (P_of q).length = minLen := by
              dsimp [minLen]
              rw [← hsumLen]
              exact Finset.add_sum_erase E (fun q => (P_of q).length) hp
            omega
          have hE'_good : GoodP2 E' (∑ q ∈ E', (P_of' q).length) := by
            refine ⟨Finset.insert_subset hp₀_Dom ((Finset.erase_subset p E).trans hE_sub_Dom),
              a_of', v_of', P_of', rfl, ?_, ?_⟩
            · intro q hq
              by_cases hqp0 : q = p₀
              · subst hqp0
                simp only [a_of', v_of', P_of', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
                refine ⟨(hP_prop p hp).1, SimpleGraph.Walk.bypass_isPath _,
                  le_trans (le_of_lt hQnew_lt) (hP_prop p hp).2.2.1, ?_, ?_⟩
                · intro y hy
                  rcases hQnew_sub y hy with hyQ | hyD
                  · have hy' := Finset.mem_sdiff.mp (hQsup y hyQ)
                    exact hSU_sub_S' (Finset.mem_sdiff.mpr ⟨hy'.1, fun hU => hy'.2 (Finset.mem_union_left _ hU)⟩)
                  · exact (hP_prop p hp).2.2.2.1 y (SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hyD)
                · intro y hy hyx hyv
                  rcases hQnew_sub y hy with hyQ | hyD
                  · have hy' := Finset.mem_sdiff.mp (hQsup y hyQ)
                    simp only [Finset.mem_union]
                    rintro ((hyC | hyX) | hyVF)
                    · exact hy'.2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right _ hyC⟩))
                    · exact hy'.2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx,
                        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hyX))⟩))
                    · exact hy'.2 (Finset.mem_union_right _ hyVF)
                  · exact (hP_prop p hp).2.2.2.2 y
                      (SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hyD)
                      (fun h => hxp_not_drop (h ▸ hyD)) hyv
              · have hqE : q ∈ E := Finset.mem_of_mem_erase (Finset.mem_insert.mp hq |>.resolve_left hqp0)
                simp only [a_of', v_of', P_of', hqp0, ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
                exact hP_prop q hqE
            · intro q₁ hq₁ q₂ hq₂ hne
              rw [Finset.mem_insert] at hq₁ hq₂
              by_cases h1 : q₁ = p₀ <;> by_cases h2 : q₂ = p₀
              · exact absurd (h1.trans h2.symm) hne
              · subst h1
                have hq₂_er := hq₂.resolve_left h2
                have hq₂E : q₂ ∈ E := Finset.mem_of_mem_erase hq₂_er
                have hq₂_ne_p : p ≠ q₂ := (Finset.ne_of_mem_erase hq₂_er).symm
                simp only [a_of', v_of', P_of', h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
                refine ⟨(hP_disj p hp q₂ hq₂E hq₂_ne_p).1, ?_⟩
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hw1 hw2
                rcases hQnew_sub w hw1.1 with hwQ | hwD
                · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hw1.2,
                    Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨q₂, hq₂E, List.mem_toFinset.mpr hw2.1⟩))⟩
                  exact (Finset.mem_sdiff.mp (hQsup w hwQ)).2 (Finset.mem_union_left _ hwU)
                · exact Finset.disjoint_left.mp (hP_disj p hp q₂ hq₂E hq₂_ne_p).2
                    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hwD),
                      Finset.mem_singleton.not.mpr (fun h => hxp_not_drop (h ▸ hwD))⟩)
                    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw2.1, Finset.mem_singleton.not.mpr hw2.2⟩)
              · subst h2
                have hq₁_er := hq₁.resolve_left h1
                have hq₁E : q₁ ∈ E := Finset.mem_of_mem_erase hq₁_er
                have hq₁_ne_p : q₁ ≠ p := Finset.ne_of_mem_erase hq₁_er
                simp only [a_of', v_of', P_of', h1, ↓reduceIte, ↓reduceDIte, walkCast_support]
                refine ⟨(hP_disj q₁ hq₁E p hp hq₁_ne_p).1, ?_⟩
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hw1 hw2
                rcases hQnew_sub w hw2.1 with hwQ | hwD
                · have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hw2.2,
                    Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨q₁, hq₁E, List.mem_toFinset.mpr hw1.1⟩))⟩
                  exact (Finset.mem_sdiff.mp (hQsup w hwQ)).2 (Finset.mem_union_left _ hwU)
                · exact Finset.disjoint_left.mp (hP_disj q₁ hq₁E p hp hq₁_ne_p).2
                    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw1.1, Finset.mem_singleton.not.mpr hw1.2⟩)
                    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.support_dropUntil_subset_support _ hzP hwD),
                      Finset.mem_singleton.not.mpr (fun h => hxp_not_drop (h ▸ hwD))⟩)
              · have hq₁E : q₁ ∈ E := Finset.mem_of_mem_erase (hq₁.resolve_left h1)
                have hq₂E : q₂ ∈ E := Finset.mem_of_mem_erase (hq₂.resolve_left h2)
                simp only [a_of', v_of', P_of', h1, h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
                exact hP_disj q₁ hq₁E q₂ hq₂E hne
          exact Nat.find_min hsz_ex hE'_sum ⟨E', hE'_card, hE'_good⟩
        -- Limited contact of {x₀} with U inside S \ (U ∪ VF):
        have hlim_x0_av : ∀ ℓ ≥ 1,
            (nbrSet G S (ball G (S \ (U ∪ VF)) {x₀} (ℓ - 1)) ∩ U).card ≤ (20 * k * k) * ℓ := by
          intro ℓ hℓ
          set Nset := nbrSet G S (ball G (S \ (U ∪ VF)) {x₀} (ℓ - 1))
          have hcov : Nset ∩ U ⊆ (L \ C) ∪ X ∪ E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset) ∪ (Nset ∩ C) := by
            intro w hw
            rw [Finset.mem_inter] at hw
            have hw' := Finset.mem_of_mem_erase hw.2
            dsimp [VP] at hw'
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff] at hw' ⊢
            rcases hw' with ((hL | hX) | ⟨p, hp, hwP⟩) | hC
            · by_cases hwC : w ∈ C
              · exact Or.inr ⟨hw.1, hwC⟩
              · exact Or.inl (Or.inl (Or.inl ⟨hL, hwC⟩))
            · exact Or.inl (Or.inl (Or.inr hX))
            · exact Or.inl (Or.inr ⟨p, hp, hw.1, hwP⟩)
            · exact Or.inr ⟨hw.1, hC⟩
          have h1 : (Nset ∩ U).card ≤ (L \ C).card + X.card +
              (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)).card + (Nset ∩ C).card := by
            have a := Finset.card_le_card hcov
            have b := Finset.card_union_le ((L \ C) ∪ X ∪ E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)) (Nset ∩ C)
            have c' := Finset.card_union_le ((L \ C) ∪ X) (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset))
            have d' := Finset.card_union_le (L \ C) X
            omega
          have hE_le_r : E.card ≤ r := by
            have := Finset.card_le_univ E
            simp only [Fintype.card_prod, Fintype.card_fin] at this; exact this
          have hP_sum : (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)).card ≤ r * (ℓ + 1) := by
            calc (E.biUnion (fun p => Nset ∩ (P_of p).support.toFinset)).card
                ≤ ∑ p ∈ E, (Nset ∩ (P_of p).support.toFinset).card := Finset.card_biUnion_le
              _ ≤ ∑ _p ∈ E, (ℓ + 1) := Finset.sum_le_sum fun p hp => hcontact_P p hp ℓ hℓ
              _ = E.card * (ℓ + 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ r * (ℓ + 1) := Nat.mul_le_mul_right _ hE_le_r
          have hC_5 : (Nset ∩ C).card ≤ 5 * ℓ := card_nbrSet_ball_inter_cycle_le hmin_c x₀ ℓ hℓ
          have hr_le_kk : r ≤ k * k := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
          have hkv_k : k_vert ≤ k := le_max_left _ _
          have hkv_le_kk : k_vert ≤ k * k := by nlinarith only [hk_v, hkv_k]
          have hkk_ge1 : 1 ≤ k * k := by nlinarith only [hk_ge1]
          rw [hX_card] at h1
          nlinarith only [h1, hcase1, hP_sum, hC_5, hr_le_kk, hkv_le_kk, hkk_ge1, hℓ]
        -- Apply limit_contact_avoid to A₀ := ball G (S \ (U ∪ VF)) {x₀} 1 with (X = ∅, Y = VF, Z = U)!
        set A₀ : Finset V := ball G (S \ (U ∪ VF)) {x₀} 1
        have hA₀_sub_S : A₀ ⊆ S := (ball_subset_S G _ _ 1).trans Finset.sdiff_subset
        have hA₀_eq_SU : A₀ = ball G (S \ U) {x₀} 1 := by
          have hsub1 : A₀ ⊆ ball G (S \ U) {x₀} 1 :=
            ball_mono_S (fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun hU => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hU)⟩) 1
          have hsub2 : ball G (S \ U) {x₀} 1 ⊆ A₀ := by
            have hdisj1 : Disjoint (ball G (S \ U) {x₀} 1) VF :=
              hball_x0_disj_VF.mono_left (ball_mono_radius G (S \ U) {x₀} (by dsimp [L0]; omega))
            have heq := ball_sdiff_union_eq_of_disjoint G S {x₀} ∅ VF U 1 (by simpa using hdisj1)
            have hs1 : S \ (∅ ∪ VF ∪ U) = S \ (U ∪ VF) := by ext z; simp; tauto
            have hs2 : S \ (∅ ∪ U) = S \ U := by simp
            rw [hs1, hs2] at heq
            exact heq.symm.subset
          exact Finset.Subset.antisymm hsub1 hsub2
        have hA₀_card : ε₂ * d / 2 ≤ (A₀.card : ℝ) := by
          have hnbr_sub : nbrIn G S x₀ \ U ⊆ ball G (S \ U) {x₀} 1 := by
            intro w hw
            rw [Finset.mem_sdiff, mem_nbrIn] at hw
            rw [ball_succ, Finset.mem_union]; right; rw [mem_nbrSet]
            refine ⟨Finset.mem_sdiff.mpr ⟨hw.1.1, hw.2⟩, ?_, x₀,
              Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, Finset.mem_sdiff.mpr ⟨hx₀_S, hx₀_notU⟩⟩, hw.1.2⟩
            simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
            rintro ⟨h, _⟩; exact hw.1.2.ne' h
          have hU_nbr : (nbrIn G S x₀ ∩ U).card ≤ 20 * k * k := by
            have h1 := hlim_x0_av 1 le_rfl
            have hsub : nbrIn G S x₀ ∩ U ⊆ nbrSet G S (ball G (S \ (U ∪ VF)) {x₀} 0) ∩ U := by
              intro w hw
              rw [Finset.mem_inter, mem_nbrIn] at hw
              refine Finset.mem_inter.mpr ⟨mem_nbrSet.mpr ⟨hw.1.1, ?_, x₀,
                Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x₀, Finset.mem_sdiff.mpr ⟨hx₀_S, by
                  rw [Finset.mem_union]; rintro (h | h); exact hx₀_notU h; exact hx₀_notVF h⟩⟩, hw.1.2⟩, hw.2⟩
              simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
              rintro ⟨h, _⟩; exact hw.1.2.ne' h
            exact (Finset.card_le_card hsub).trans (by simpa using h1)
          have h1 : degIn G S x₀ ≤ A₀.card + 20 * k * k := by
            rw [hA₀_eq_SU]
            have a := Finset.card_sdiff_add_card_inter (nbrIn G S x₀) U
            have b := Finset.card_le_card hnbr_sub
            dsimp [degIn]; omega
          have h1r : (degIn G S x₀ : ℝ) ≤ (A₀.card : ℝ) + 20 * (k : ℝ) ^ 2 := by
            have : degIn G S x₀ ≤ A₀.card + 20 * k ^ 2 := by simpa [sq, mul_assoc] using h1
            exact_mod_cast this
          have hdeg0 := hmindeg x₀ hx₀_S
          nlinarith only [h1r, hdeg0, hd_k2, hε₂_lt, hd_pos]
        have hVF_sdiff_A₀ : VF ⊆ S \ A₀ := fun z hz =>
          Finset.mem_sdiff.mpr ⟨hVF_sub_S hz, fun h => (Finset.mem_sdiff.mp (ball_subset_S G _ _ 1 h)).2 (Finset.mem_union_right _ hz)⟩
        have hU_sdiff_A₀ : U ⊆ S \ A₀ := fun z hz =>
          Finset.mem_sdiff.mpr ⟨hU_sub_S hz, fun h => (Finset.mem_sdiff.mp (ball_subset_S G _ _ 1 h)).2 (Finset.mem_union_left _ hz)⟩
        have hdisj_A0_VF : Disjoint (ball G (S \ (∅ ∪ U)) A₀ ℓ₀_lim) VF := by
          have hs : S \ (∅ ∪ U) = S \ U := by simp
          rw [hs, hA₀_eq_SU, ← ball_add, show 1 + ℓ₀_lim = L0 by dsimp [L0]; omega]
          exact hball_x0_disj_VF
        have hVF_card_le : (VF.card : ℝ) ≤ (m_lim : ℝ) ^ (300 * K_lim) := by
          have h1 : VF.card ≤ r' * Δ := by
            calc VF.card ≤ ∑ a : Fin r', (F_w a).card := Finset.card_biUnion_le
              _ = ∑ _a : Fin r', Δ := Finset.sum_congr rfl fun a _ => (hFw_exp a).2.2.1
              _ = r' * Δ := by simp
          have hr'_le : r' ≤ k * k := by
            have h1' : X_lo_idx.card ≤ k_vert := (Finset.card_le_univ _).trans (by simp)
            exact (Nat.mul_le_mul_right k_vert h1').trans (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
          have h1r : (VF.card : ℝ) ≤ (k : ℝ) ^ 2 * (Δ : ℝ) := by
            exact_mod_cast (h1.trans (Nat.mul_le_mul_right Δ (by simpa [sq] using hr'_le)))
          have hk2_le : (k : ℝ) ^ 2 ≤ Real.log n := by
            have : 0 < 100 / ε₁ + 100 := by positivity
            have : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
            linarith only [hn_log, ‹0 < 100 / ε₁ + 100›, ‹0 ≤ (k : ℝ) ^ 2›]
          have h2 : (k : ℝ) ^ 2 * (Δ : ℝ) ≤ (Real.log n) ^ (10 * k_exp + 1) := by
            rw [pow_succ' (Real.log n)]
            exact mul_le_mul hk2_le hΔ_le (Nat.cast_nonneg Δ) hlogn_pos.le
          have h3 : (Real.log n) ^ (10 * k_exp + 1) ≤ ((Real.log n) ^ 3) ^ (300 * K_lim) := by
            rw [← pow_mul]
            apply pow_le_pow_right₀ (by linarith only [hlogn_ge100])
            have : k_exp ≤ k := le_max_right _ _
            dsimp [K_lim]; nlinarith only [this, hk_ge1]
          exact h1r.trans (h2.trans (h3.trans (pow_le_pow_left₀ (by positivity) hmlim_ge_log3 _)))
        have hA₀_lim_av : ∀ i : ℕ, 1 ≤ i →
            (nbrSet G S (ball G (S \ (∅ ∪ VF ∪ U)) A₀ (i - 1)) ∩ U).card ≤ K_lim * i := by
          intro i hi
          have hs : S \ (∅ ∪ VF ∪ U) = S \ (U ∪ VF) := by ext z; simp; tauto
          rw [hs]
          have hb : ball G (S \ (U ∪ VF)) A₀ (i - 1) = ball G (S \ (U ∪ VF)) {x₀} i := by
            dsimp [A₀]; rw [← ball_add]; congr 1; omega
          rw [hb]
          have h2 := hlim_x0_av (i + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h2
          calc (nbrSet G S (ball G (S \ (U ∪ VF)) {x₀} i) ∩ U).card ≤ (20 * k * k) * (i + 1) := h2
            _ ≤ (20 * k * k) * (2 * i) := Nat.mul_le_mul_left _ (by omega)
            _ = K_lim * i := by dsimp [K_lim]; ring
        have hB1_big := (hlim_av G S A₀ ∅ VF U d hd_d1' hd_le hexp hA₀_sub_S
          (Finset.empty_subset _) hVF_sdiff_A₀ hU_sdiff_A₀ hA₀_card
          (by simp only [Finset.card_empty, Nat.cast_zero]; dsimp [rho]; split_ifs <;> positivity)
          hdisj_A0_VF hVF_card_le hA₀_lim_av).2
        have hs_B1 : S \ (∅ ∪ VF ∪ U) = S \ (U ∪ VF) := by ext z; simp; tauto
        rw [hs_B1] at hB1_big
        -- Now pick a free a₀ : Fin r' not in E.image a_of!
        have hex_a0 : ∃ a₀ : Fin r', a₀ ∉ E.image a_of := by
          by_contra hnone; push Not at hnone
          have hsub : (Finset.univ : Finset (Fin r')) ⊆ E.image a_of := fun a _ => hnone a
          have h1 : r' ≤ (E.image a_of).card := by simpa using Finset.card_le_card hsub
          have h2 := Finset.card_image_le (f := a_of) (s := E)
          have hE_lt : E.card < r' := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE_sub_Dom, hE_ne⟩)
            omega
          omega
        obtain ⟨a₀, ha₀_free⟩ := hex_a0
        -- Apply limit_contact to F_w a₀ with (X = U, Y = VF \ F_w a₀, Z = ∅)!
        have hFwa0_sub_S : F_w a₀ ⊆ S := ((hFw_exp a₀).1).trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
        have hU_disj_Fwa0 : Disjoint U (F_w a₀) := by
          rw [Finset.disjoint_left]
          intro z hzU hzF
          have hz' := Finset.mem_of_mem_erase hzU
          dsimp [VP] at hz'
          simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hz'
          rcases hz' with ((hzL | hzX) | ⟨p, hp, hzP⟩) | hzC
          · exact (Finset.mem_sdiff.mp (hVF_sub_S' (Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, hzF⟩))).2 hzL
          · exact Finset.disjoint_left.mp hVF_disj_XC (Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, hzF⟩)
              (Finset.mem_union_left _ hzX)
          · by_cases hzx : z = x p.1
            · exact Finset.disjoint_left.mp hVF_disj_XC (Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, hzF⟩)
                (Finset.mem_union_left _ (hzx ▸ Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩))
            · by_cases hzv : z = v_of p
              · have hne_a : a_of p ≠ a₀ := fun h => ha₀_free (Finset.mem_image.mpr ⟨p, hp, h⟩)
                exact Finset.disjoint_left.mp (hFw_disj (a_of p) a₀ hne_a) (hzv ▸ (hP_prop p hp).1) hzF
              · exact (hP_prop p hp).2.2.2.2 z hzP hzx hzv
                  (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, hzF⟩))
          · exact Finset.disjoint_left.mp hVF_disj_XC (Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, hzF⟩)
              (Finset.mem_union_right _ hzC)
        have hU_sdiff_Fa0 : U ⊆ S \ F_w a₀ := fun z hz =>
          Finset.mem_sdiff.mpr ⟨hU_sub_S hz, Finset.disjoint_left.mp hU_disj_Fwa0 hz⟩
        have hY2_sdiff : VF \ F_w a₀ ⊆ S \ F_w a₀ := Finset.sdiff_subset_sdiff hVF_sub_S Subset.rfl
        have hΔ_ge_t2 : ε₂ * d / 2 ≤ ((F_w a₀).card : ℝ) := by
          rw [(hFw_exp a₀).2.2.1]
          have hdeg_x0 := hmindeg x₀ hx₀_S
          have hlt_Δ : degIn G S x₀ < Δ := by
            by_contra hge; push Not at hge
            exact hx₀_notL (Finset.mem_filter.mpr ⟨hx₀_S, hge⟩)
          have hlt_r : (degIn G S x₀ : ℝ) < (Δ : ℝ) := by exact_mod_cast hlt_Δ
          nlinarith only [hdeg_x0, hlt_r, hε₂_lt, hd_pos, hd_100]
        have hU_card2 : (U.card : ℝ) ≤ (Real.log n) ^ 4 := by
          have h1 : U.card ≤ (L \ C).card + X.card + VP.card + C.card := by
            have hcov : U ⊆ (L \ C) ∪ X ∪ VP ∪ C := by
              intro z hz
              have hz' := Finset.mem_of_mem_erase hz
              simp only [Finset.mem_union, Finset.mem_sdiff] at hz' ⊢
              tauto
            have a := Finset.card_le_card hcov
            have b := Finset.card_union_le ((L \ C) ∪ X ∪ VP) C
            have c' := Finset.card_union_le ((L \ C) ∪ X) VP
            have d' := Finset.card_union_le (L \ C) X
            omega
          have hVP : VP.card ≤ r * (3 * m + 1) := by
            have hE_le : E.card ≤ r := by
              have := Finset.card_le_univ E
              simp only [Fintype.card_prod, Fintype.card_fin] at this; exact this
            have hterm : ∀ p ∈ E, ((P_of p).support.toFinset).card ≤ 3 * m + 1 := fun p hp => by
              have := List.toFinset_card_le (P_of p).support; rw [SimpleGraph.Walk.length_support] at this
              have := (hP_prop p hp).2.2.1; omega
            calc VP.card ≤ ∑ p ∈ E, ((P_of p).support.toFinset).card := Finset.card_biUnion_le
              _ ≤ ∑ _p ∈ E, (3 * m + 1) := Finset.sum_le_sum hterm
              _ = E.card * (3 * m + 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ r * (3 * m + 1) := Nat.mul_le_mul_right _ hE_le
          have h1r : (U.card : ℝ) ≤ 2 * (r : ℝ) + (k_vert : ℝ) + (r : ℝ) * (3 * (m : ℝ) + 1) + (C.card : ℝ) := by
            rw [hX_card] at h1
            exact_mod_cast (show U.card ≤ 2 * r + k_vert + r * (3 * m + 1) + C.card by omega)
          have hm_le : (m : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
          have hr_le : (r : ℝ) ≤ (k : ℝ) ^ 2 := by
            exact_mod_cast (show k_vert * k_vert ≤ k ^ 2 by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
          have hkv_le : (k_vert : ℝ) ≤ (k : ℝ) ^ 2 := by
            have hkv_k : k_vert ≤ k := le_max_left _ _
            exact_mod_cast (show k_vert ≤ k ^ 2 by rw [sq]; nlinarith only [hk_v, hkv_k])
          have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by
            have h1' : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
            have h2' : (m_lim : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_lim_le_m
            linarith only [h1', hmlim_ge_log3, h2']
          have h3m1 : 3 * (m : ℝ) + 1 ≤ 4 * (40 / ε₁ * (Real.log n) ^ 3) := by linarith only [hm_le, h1_le_m]
          have hprod : (r : ℝ) * (3 * (m : ℝ) + 1) ≤ (k : ℝ) ^ 2 * (4 * (40 / ε₁ * (Real.log n) ^ 3)) :=
            mul_le_mul hr_le h3m1 (by linarith only [h1_le_m]) (sq_nonneg _)
          have h3r : 2 * (r : ℝ) + (k_vert : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by linarith only [hr_le, hkv_le]
          have h3k_le : 3 * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) ^ 2 * (40 / ε₁ * (Real.log n) ^ 3) := by
            have h1' : (1 : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := by linarith only [h1_le_m, hm_le]
            have hnn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
            nlinarith only [h1', hnn]
          linarith only [h1r, hprod, h3r, h3k_le, hC_card, hn_U4]
        have hU_rho_Fa0 : (U.card : ℝ) ≤ ((F_w a₀).card : ℝ) * rho ((F_w a₀).card : ℝ) ε₁ (ε₂ * d) / 4 := by
          have ht_pos : 0 < ε₂ * d := mul_pos hε₂ hd_pos
          have h15_t : 15 ≤ ε₂ * d := by have := (div_le_iff₀ hε₂).mp hd_15; linarith only [this]
          have hFa_le_n : ((F_w a₀).card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hFwa0_sub_S)
          have hrho_n : ε₁ / (Real.log n) ^ 2 ≤ rho n ε₁ (ε₂ * d) := by
            dsimp [rho]; rw [if_neg (by nlinarith only [hd_le, hε₂_lt, hd_pos])]
            have harg : 15 * n / (ε₂ * d) ≤ n := by rw [div_le_iff₀ ht_pos]; nlinarith only [h15_t, hn_pos]
            have hlog_pos : 0 < Real.log (15 * n / (ε₂ * d)) := by
              have h3 : (3 : ℝ) ≤ 15 * n / (ε₂ * d) := by rw [le_div_iff₀ ht_pos]; nlinarith only [hd_le, hε₂_lt, hd_pos]
              exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
            exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
              (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) harg) 2)
          have hrho_Fa : ε₁ / (Real.log n) ^ 2 ≤ rho ((F_w a₀).card : ℝ) ε₁ (ε₂ * d) :=
            hrho_n.trans (rho_anti hε₁ ht_pos (by linarith only [hΔ_ge_t2, ht_pos]) hFa_le_n)
          have hFa_ge : (Real.log n) ^ (10 * k_exp) / 4 ≤ ((F_w a₀).card : ℝ) := by
            rw [(hFw_exp a₀).2.2.1]; exact hΔ_ge
          have hprod : ((Real.log n) ^ (10 * k_exp) / 4) * (ε₁ / (Real.log n) ^ 2) / 4 ≤
              ((F_w a₀).card : ℝ) * rho ((F_w a₀).card : ℝ) ε₁ (ε₂ * d) / 4 := by
            have := mul_le_mul hFa_ge hrho_Fa (by positivity) (Nat.cast_nonneg _)
            linarith only [this]
          have hlog4_le : (Real.log n) ^ 4 ≤ ((Real.log n) ^ (10 * k_exp) / 4) * (ε₁ / (Real.log n) ^ 2) / 4 := by
            have h16 : 16 / ε₁ ≤ Real.log n := by
              have : 100 / ε₁ ≤ Real.log n := by
                have : 0 ≤ 100 * (k : ℝ) ^ 2 + 100 := by positivity
                linarith only [hn_log, this]
              have h16' : 16 / ε₁ ≤ 100 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
              linarith only [this, h16']
            have h16m : 16 ≤ Real.log n * ε₁ := (div_le_iff₀ hε₁).mp h16
            have hpow : (Real.log n) ^ 7 ≤ (Real.log n) ^ (10 * k_exp) :=
              pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
            have h7 : (Real.log n) ^ 4 * 16 ≤ (Real.log n) ^ 5 * ε₁ := by
              have heq : (Real.log n) ^ 5 = (Real.log n) ^ 4 * Real.log n := by ring
              rw [heq, mul_assoc]
              exact mul_le_mul_of_nonneg_left h16m (by positivity)
            have h57 : (Real.log n) ^ 5 * ε₁ ≤ (Real.log n) ^ (10 * k_exp) * (ε₁ / (Real.log n) ^ 2) := by
              have heq : (Real.log n) ^ 5 * ε₁ = (Real.log n) ^ 7 * (ε₁ / (Real.log n) ^ 2) := by
                field_simp [hlogn_pos.ne']
              rw [heq]
              exact mul_le_mul_of_nonneg_right hpow (by positivity)
            linarith only [h7, h57]
          linarith only [hU_card2, hlog4_le, hprod]
        have hdisj_Fa0_Y2 : Disjoint (ball G (S \ (U ∪ ∅)) (F_w a₀) ℓ₀_lim) (VF \ F_w a₀) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hz_b : z ∈ ball G S' {w a₀} (5 * L0) := by
            have h1 : z ∈ ball G S' (F_w a₀) ℓ₀_lim :=
              ball_mono_S (by intro y hy; exact hSU_sub_S' (by simpa using hy)) ℓ₀_lim hz1
            have h2 : z ∈ ball G S' (ball G S' {w a₀} L0) ℓ₀_lim :=
              ball_mono_A ((hFw_sub a₀).trans (ball_mono_S Finset.sdiff_subset L0)) ℓ₀_lim h1
            rw [← ball_add] at h2
            exact ball_mono_radius G S' {w a₀} (by dsimp [L0]; omega) h2
          rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz2).1 with ⟨b, _, hzb⟩
          have hne_ba : a₀ ≠ b := by rintro rfl; exact (Finset.mem_sdiff.mp hz2).2 hzb
          have hz_wb : z ∈ ball G S' {w b} (5 * L0) :=
            ball_mono_radius G S' {w b} (by omega) (ball_mono_S Finset.sdiff_subset L0 (hFw_sub b hzb))
          exact Finset.disjoint_left.mp (hw_disj a₀ b hne_ba) hz_b hz_wb
        have hY2_card : ((VF \ F_w a₀).card : ℝ) ≤ (m_lim : ℝ) ^ (300 * K_lim) :=
          (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hVF_card_le
        have hB2_big := (hlim_K G S (F_w a₀) U (VF \ F_w a₀) ∅ d hd_d1 hd_le hexp
          hFwa0_sub_S hU_sdiff_Fa0 hY2_sdiff (Finset.empty_subset _) hΔ_ge_t2 hU_rho_Fa0
          hdisj_Fa0_Y2 hY2_card (hasLimitedContact_empty G S (F_w a₀) K_lim)).2
        have hs_B2 : S \ (U ∪ (VF \ F_w a₀) ∪ ∅) = S \ (U ∪ (VF \ F_w a₀)) := by simp
        rw [hs_B2] at hB2_big
        -- Intersect the two > n/2 balls inside S!
        set B₁ := ball G (S \ (U ∪ VF)) A₀ m_lim
        set B₂ := ball G (S \ (U ∪ (VF \ F_w a₀))) (F_w a₀) m_lim
        have hB1B2_inter : (B₁ ∩ B₂).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hsub : B₁ ∪ B₂ ⊆ S := Finset.union_subset
            ((ball_subset_S G _ _ _).trans Finset.sdiff_subset)
            ((ball_subset_S G _ _ _).trans Finset.sdiff_subset)
          have hcard := Finset.card_le_card hsub
          have hunion := Finset.card_union_add_card_inter B₁ B₂
          rw [hempty, Finset.card_empty, add_zero] at hunion
          have hr : (B₁.card : ℝ) + (B₂.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (hunion ▸ hcard)
          linarith only [hB1_big, hB2_big, hr]
        obtain ⟨z_mid, hz_mid⟩ := hB1B2_inter
        rw [Finset.mem_inter] at hz_mid
        have hz_B1 : z_mid ∈ ball G (S \ (U ∪ VF)) {x₀} (m_lim + 1) := by
          have : B₁ = ball G (S \ (U ∪ VF)) {x₀} (m_lim + 1) := by
            dsimp [B₁, A₀]; rw [← ball_add, Nat.add_comm]
          have h1 := hz_mid.1
          rwa [this] at h1
        obtain ⟨a1, ha1, P₁, _, hlen1, hsup1⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ VF)) {x₀} (m_lim + 1) z_mid).mp hz_B1
        obtain ⟨v₁, hv₁, P₂, _, hlen2, hsup2⟩ := (mem_ball_iff_exists_path G (S \ (U ∪ (VF \ F_w a₀))) (F_w a₀) m_lim z_mid).mp hz_mid.2
        have ha1eq : a1 = x₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha1).1
        subst a1
        have hv₁_Fa0 : v₁ ∈ F_w a₀ := (Finset.mem_inter.mp hv₁).1
        let P_raw : G.Walk x₀ v₁ := (P₁.append P₂.reverse).bypass
        have hPraw_len : P_raw.length ≤ 3 * m := by
          have h1 : P_raw.length ≤ P₁.length + P₂.length :=
            (SimpleGraph.Walk.length_bypass_le_length _).trans (by simp)
          omega
        have hPraw_sup : ∀ y ∈ P_raw.support, y ∈ S \ (U ∪ (VF \ F_w a₀)) := by
          intro y hy
          have hy' := SimpleGraph.Walk.support_bypass_subset_support _ hy
          rw [SimpleGraph.Walk.mem_support_append_iff] at hy'
          rcases hy' with h1 | h2
          · have hy1 := Finset.mem_sdiff.mp (hsup1 y h1)
            exact Finset.mem_sdiff.mpr ⟨hy1.1, by
              rw [Finset.mem_union, Finset.mem_sdiff]
              rintro (hU | ⟨hVF, _⟩)
              · exact hy1.2 (Finset.mem_union_left _ hU)
              · exact hy1.2 (Finset.mem_union_right _ hVF)⟩
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
            exact hsup2 y h2
        -- Minimize P_raw between {x₀} and F_w a₀ so internal vertices avoid F_w a₀!
        obtain ⟨a_fin, ha_fin, v_fin, hv_fin, P_fin, hPfin_path, hPfin_len, hPfin_sup, _, hPfin_B⟩ :=
          exists_minimal_path_between (S := S \ (U ∪ (VF \ F_w a₀))) (A := {x₀}) (B := F_w a₀)
            (Finset.mem_singleton_self x₀) hv₁_Fa0 P_raw (SimpleGraph.Walk.bypass_isPath _) hPraw_sup
        have hafin_eq : a_fin = x₀ := Finset.mem_singleton.mp ha_fin
        subst a_fin
        -- Extend E by p₀ ↦ (a₀, v_fin, P_fin), contradicting hsz_max!
        let E' : Finset (Fin k_vert × Fin k_vert) := insert p₀ E
        let a_of' : Fin k_vert × Fin k_vert → Fin r' := fun q => if q = p₀ then a₀ else a_of q
        let v_of' : Fin k_vert × Fin k_vert → V := fun q => if q = p₀ then v_fin else v_of q
        let P_of' : ∀ q, G.Walk (x q.1) (v_of' q) := fun q =>
          if hq : q = p₀ then walkCast (by rw [hq]) (by simp [v_of', hq]) P_fin
          else walkCast rfl (by simp [v_of', hq]) (P_of q)
        have hE'_good : GoodP2 E' (∑ q ∈ E', (P_of' q).length) := by
          refine ⟨Finset.insert_subset hp₀_Dom hE_sub_Dom, a_of', v_of', P_of', rfl, ?_, ?_⟩
          · intro q hq
            by_cases hqp0 : q = p₀
            · subst hqp0
              simp only [a_of', v_of', P_of', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
              refine ⟨hv_fin, hPfin_path, hPfin_len.trans hPraw_len, ?_, ?_⟩
              · intro y hy
                have hy' := Finset.mem_sdiff.mp (hPfin_sup y hy)
                exact hSU_sub_S' (Finset.mem_sdiff.mpr ⟨hy'.1, fun hU => hy'.2 (Finset.mem_union_left _ hU)⟩)
              · intro y hy hyx hyv
                have hy' := Finset.mem_sdiff.mp (hPfin_sup y hy)
                have hy_notFa0 : y ∉ F_w a₀ := fun h => hyv (hPfin_B y hy h)
                simp only [Finset.mem_union]
                rintro ((hyC | hyX) | hyVF)
                · exact hy'.2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_right _ hyC⟩))
                · exact hy'.2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyx,
                    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hyX))⟩))
                · exact hy'.2 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyVF, hy_notFa0⟩))
            · have hqE : q ∈ E := (Finset.mem_insert.mp hq).resolve_left hqp0
              simp only [a_of', v_of', P_of', hqp0, ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
              exact hP_prop q hqE
          · intro q₁ hq₁ q₂ hq₂ hne
            rw [Finset.mem_insert] at hq₁ hq₂
            by_cases h1 : q₁ = p₀ <;> by_cases h2 : q₂ = p₀
            · exact absurd (h1.trans h2.symm) hne
            · subst h1
              have hq₂E : q₂ ∈ E := hq₂.resolve_left h2
              simp only [a_of', v_of', P_of', h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
              refine ⟨fun h => ha₀_free (Finset.mem_image.mpr ⟨q₂, hq₂E, h.symm⟩), ?_⟩
              rw [Finset.disjoint_left]
              intro y hy1 hy2
              simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hy1 hy2
              have hy' := Finset.mem_sdiff.mp (hPfin_sup y hy1.1)
              exact hy'.2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy1.2,
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨q₂, hq₂E, List.mem_toFinset.mpr hy2.1⟩))⟩))
            · subst h2
              have hq₁E : q₁ ∈ E := hq₁.resolve_left h1
              simp only [a_of', v_of', P_of', h1, ↓reduceIte, ↓reduceDIte, walkCast_support]
              refine ⟨fun h => ha₀_free (Finset.mem_image.mpr ⟨q₁, hq₁E, h⟩), ?_⟩
              rw [Finset.disjoint_left]
              intro y hy1 hy2
              simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hy1 hy2
              have hy' := Finset.mem_sdiff.mp (hPfin_sup y hy2.1)
              exact hy'.2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy2.2,
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨q₁, hq₁E, List.mem_toFinset.mpr hy1.1⟩))⟩))
            · have hq₁E : q₁ ∈ E := hq₁.resolve_left h1
              have hq₂E : q₂ ∈ E := hq₂.resolve_left h2
              simp only [a_of', v_of', P_of', h1, h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
              exact hP_disj q₁ hq₁E q₂ hq₂E hne
        have hE'_card : E'.card = szMax + 1 := by
          rw [Finset.card_insert_of_notMem hp₀_notE, hE_card]
        have hE'_le_r' : szMax + 1 ≤ r' := by
          rw [← hE'_card, ← hDom_card]
          exact Finset.card_le_card (Finset.insert_subset hp₀_Dom hE_sub_Dom)
        have hmem_vc : szMax + 1 ∈ validCard2 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), E', ∑ q ∈ E', (P_of' q).length, hE'_card, hE'_good⟩
        have hle := hsz_max (szMax + 1) hmem_vc
        simp only [id] at hle; omega
      -- Now E = Dom! Build (D, 5 * m)-expansions for every (i, j) ∈ Dom by combining P_of (i, j) and F_w (a_of (i, j))!
      subst hE_Dom
      have hFbig_ex : ∀ i (hi : i ∈ X_lo_idx) (j : Fin k_vert),
          ∃ Fij ⊆ (P_of (i, j)).support.toFinset ∪ F_w (a_of (i, j)),
            IsExpansion G S' Fij (x i) D (5 * m) := by
        intro i hi j
        have hp : (i, j) ∈ Dom := Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩
        have hprop := hP_prop (i, j) hp
        have hFw_rec : IsExpansion G S' (F_w (a_of (i, j))) (v_of (i, j)) Δ (2 * L0) :=
          isExpansion_mono (isExpansion_recenter (hFw_exp (a_of (i, j))) hprop.1) Finset.sdiff_subset le_rfl
        have hexp_u := isExpansion_path_union (P_of (i, j)) hprop.2.1 hprop.2.2.2.1 hFw_rec
        have hrad_le : (P_of (i, j)).length + 2 * L0 ≤ 5 * m := by
          have := hprop.2.2.1; dsimp [L0]; omega
        have hexp_5m := isExpansion_mono hexp_u Subset.rfl hrad_le
        have hD_le_big : D ≤ ((P_of (i, j)).support.toFinset ∪ F_w (a_of (i, j))).card := by
          have h1 : Δ ≤ ((P_of (i, j)).support.toFinset ∪ F_w (a_of (i, j))).card := by
            rw [← (hFw_exp (a_of (i, j))).2.2.1]
            exact Finset.card_le_card Finset.subset_union_right
          have h2 : D ≤ Δ := by dsimp [Δ]; nlinarith only [hD_ge1]
          exact h2.trans h1
        exact prop_trimming G S' _ (x i) hexp_5m hD_ge1 hD_le_big
      let F_lo : ∀ i : Fin k_vert, i ∈ X_lo_idx → Fin k_vert → Finset V :=
        fun i hi j => Classical.choose (hFbig_ex i hi j)
      have hFlo_sub : ∀ i hi j, F_lo i hi j ⊆ (P_of (i, j)).support.toFinset ∪ F_w (a_of (i, j)) :=
        fun i hi j => (Classical.choose_spec (hFbig_ex i hi j)).1
      have hFlo_exp : ∀ i hi j, IsExpansion G S' (F_lo i hi j) (x i) D (5 * m) :=
        fun i hi j => (Classical.choose_spec (hFbig_ex i hi j)).2
      refine ⟨F_lo, hFlo_exp, ?_, ?_⟩
      · intro i hi j
        have hp : (i, j) ∈ Dom := Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩
        rw [Finset.disjoint_left]
        intro z hz1 hzCX
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hz1
        rcases Finset.mem_union.mp (hFlo_sub i hi j hz1.1) with hzP | hzF
        · by_cases hzv : z = v_of (i, j)
          · exact Finset.disjoint_left.mp (hw_prop (a_of (i, j))).2
              (ball_mono_radius G S' {w (a_of (i, j))} (by omega)
                (ball_mono_S Finset.sdiff_subset L0 (hFw_sub (a_of (i, j)) (hzv ▸ (hP_prop (i, j) hp).1))))
              (by simpa [Finset.union_comm] using hzCX)
          · exact (hP_prop (i, j) hp).2.2.2.2 z (List.mem_toFinset.mp hzP) hz1.2 hzv
              (Finset.mem_union_left _ hzCX)
        · exact Finset.disjoint_left.mp (hw_prop (a_of (i, j))).2
            (ball_mono_radius G S' {w (a_of (i, j))} (by omega)
              (ball_mono_S Finset.sdiff_subset L0 (hFw_sub (a_of (i, j)) hzF)))
            (by simpa [Finset.union_comm] using hzCX)
      · intro i₁ hi₁ j₁ i₂ hi₂ j₂ hne
        have hp₁ : (i₁, j₁) ∈ Dom := Finset.mem_product.mpr ⟨hi₁, Finset.mem_univ j₁⟩
        have hp₂ : (i₂, j₂) ∈ Dom := Finset.mem_product.mpr ⟨hi₂, Finset.mem_univ j₂⟩
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hw1 hw2
        rcases Finset.mem_union.mp (hFlo_sub i₁ hi₁ j₁ hw1.1) with hwP1 | hwF1 <;>
          rcases Finset.mem_union.mp (hFlo_sub i₂ hi₂ j₂ hw2.1) with hwP2 | hwF2
        · exact Finset.disjoint_left.mp (hP_disj (i₁, j₁) hp₁ (i₂, j₂) hp₂ hne).2
            (Finset.mem_sdiff.mpr ⟨hwP1, Finset.mem_singleton.not.mpr hw1.2⟩)
            (Finset.mem_sdiff.mpr ⟨hwP2, Finset.mem_singleton.not.mpr hw2.2⟩)
        · by_cases hwv : w = v_of (i₁, j₁)
          · exact Finset.disjoint_left.mp (hFw_disj _ _ (hP_disj (i₁, j₁) hp₁ (i₂, j₂) hp₂ hne).1)
              (hwv ▸ (hP_prop (i₁, j₁) hp₁).1) hwF2
          · exact (hP_prop (i₁, j₁) hp₁).2.2.2.2 w (List.mem_toFinset.mp hwP1) hw1.2 hwv
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a_of (i₂, j₂), Finset.mem_univ _, hwF2⟩))
        · by_cases hwv : w = v_of (i₂, j₂)
          · exact Finset.disjoint_left.mp (hFw_disj _ _ (hP_disj (i₁, j₁) hp₁ (i₂, j₂) hp₂ hne).1)
              hwF1 (hwv ▸ (hP_prop (i₂, j₂) hp₂).1)
          · exact (hP_prop (i₂, j₂) hp₂).2.2.2.2 w (List.mem_toFinset.mp hwP2) hw2.2 hwv
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a_of (i₁, j₁), Finset.mem_univ _, hwF1⟩))
        · exact Finset.disjoint_left.mp (hFw_disj _ _ (hP_disj (i₁, j₁) hp₁ (i₂, j₂) hp₂ hne).1) hwF1 hwF2
    obtain ⟨F_lo, hFlo_exp, hFlo_disjCX, hFlo_disj⟩ := hex_lo
    -- Step II.4: Now greedily pick disjoint (D - 1)-neighbor sets for each (i, j) with i ∉ X_lo_idx (x i ∈ L)!
    set UsedLo : Finset V := Finset.univ.biUnion (fun p : Fin k_vert × Fin k_vert =>
      if hp : p.1 ∈ X_lo_idx then F_lo p.1 hp p.2 else ∅)
    have hUsedLo_card : UsedLo.card ≤ r * D := by
      have hterm : ∀ p : Fin k_vert × Fin k_vert,
          (if hp : p.1 ∈ X_lo_idx then F_lo p.1 hp p.2 else ∅).card ≤ D := by
        intro p; split_ifs with hp
        · exact (hFlo_exp p.1 hp p.2).2.2.1.le
        · simp
      calc UsedLo.card ≤ ∑ p : Fin k_vert × Fin k_vert, (if hp : p.1 ∈ X_lo_idx then F_lo p.1 hp p.2 else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin k_vert × Fin k_vert, D := Finset.sum_le_sum fun p _ => hterm p
        _ = r * D := by simp [r]
    set X_hi_dom : Finset (Fin k_vert × Fin k_vert) := Finset.univ.filter (fun p => p.1 ∉ X_lo_idx)
    set r_hi : ℕ := X_hi_dom.card
    let e_hi : Fin r_hi ≃ {p : Fin k_vert × Fin k_vert // p ∈ X_hi_dom} :=
      (Fintype.equivFinOfCardEq (by simp [r_hi])).symm
    have hdeg_hi : ∀ q : Fin r_hi, Δ ≤ degIn G S (x (e_hi q).1.1) := by
      intro q
      have hnot := (Finset.mem_filter.mp (e_hi q).2).2
      have hxL : x (e_hi q).1.1 ∈ L := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact (Finset.mem_filter.mp hxL).2
    have hBad_hi : ∀ (s : ℕ) (hs : s ≤ r_hi), ∃ N : Fin s → Finset V,
        (∀ q : Fin s, N q ⊆ nbrIn G S (x (e_hi ⟨q.1, lt_of_lt_of_le q.isLt hs⟩).1.1) \ (C ∪ X ∪ UsedLo) ∧ (N q).card = D - 1) ∧
        (∀ q₁ q₂ : Fin s, q₁ ≠ q₂ → Disjoint (N q₁) (N q₂)) := by
      intro s hs
      induction s with
      | zero => exact ⟨Fin.elim0, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩
      | succ s ih =>
        obtain ⟨N, hN_prop, hN_disj⟩ := ih (by omega)
        set Prev : Finset V := Finset.univ.biUnion N
        set q_new : Fin r_hi := ⟨s, by omega⟩
        set Avail : Finset V := (nbrIn G S (x (e_hi q_new).1.1) \ (C ∪ X ∪ UsedLo)) \ Prev
        have hAvail_card : D - 1 ≤ Avail.card := by
          have hPrev : Prev.card ≤ r * D := by
            have hr_hi_le : r_hi ≤ r := (Finset.card_le_univ X_hi_dom).trans (by simp [r])
            calc Prev.card ≤ ∑ q : Fin s, (N q).card := Finset.card_biUnion_le
              _ = ∑ _q : Fin s, (D - 1) := Finset.sum_congr rfl fun q _ => (hN_prop q).2
              _ = s * (D - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ r * D := Nat.mul_le_mul (by omega) (Nat.sub_le D 1)
          have h1 : degIn G S (x (e_hi q_new).1.1) ≤ Avail.card + C.card + X.card + UsedLo.card + Prev.card := by
            have hsub : nbrIn G S (x (e_hi q_new).1.1) ⊆ Avail ∪ (C ∪ X ∪ UsedLo) ∪ Prev := by
              intro z hz
              simp only [Avail, Finset.mem_union, Finset.mem_sdiff]; tauto
            have a := Finset.card_le_card hsub
            have b := Finset.card_union_le (Avail ∪ (C ∪ X ∪ UsedLo)) Prev
            have c' := Finset.card_union_le Avail (C ∪ X ∪ UsedLo)
            have d' := Finset.card_union_le (C ∪ X) UsedLo
            have e' := Finset.card_union_le C X
            dsimp [degIn]; omega
          have hdeg_q := hdeg_hi q_new
          have hr_le : (r : ℝ) ≤ (k : ℝ) ^ 2 := by
            exact_mod_cast (show k_vert * k_vert ≤ k ^ 2 by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
          have hCX_le : (C.card : ℝ) + (X.card : ℝ) ≤ (Real.log n) ^ 4 := by
            rw [hX_card]
            have hkv_le : (k_vert : ℝ) ≤ (k : ℝ) ^ 2 := by
              have hkv_k : k_vert ≤ k := le_max_left _ _
              exact_mod_cast (show k_vert ≤ k ^ 2 by rw [sq]; nlinarith only [hk_v, hkv_k])
            have h1' : (k : ℝ) ^ 2 + 2 * Real.log n ≤ (Real.log n) ^ 4 := by
              have h4 : (Real.log n) ^ 4 = Real.log n * (Real.log n) ^ 3 := by ring
              have h3 : (3 : ℝ) ≤ (Real.log n) ^ 3 := by
                calc (3 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge100]
                  _ = (Real.log n) ^ 1 := (pow_one _).symm
                  _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
              have hk2 : (k : ℝ) ^ 2 ≤ Real.log n := by
                have : 0 < 100 / ε₁ + 100 := by positivity
                have : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
                linarith only [hn_log, ‹0 < 100 / ε₁ + 100›, ‹0 ≤ (k : ℝ) ^ 2›]
              nlinarith only [h4, h3, hk2, hlogn_pos]
            linarith only [hC_card, hkv_le, h1']
          have h2rD : (2 * (r : ℝ) + 1) * (D : ℝ) ≤ (2 * (k : ℝ) ^ 2 + 4) * (Real.log n) ^ (5 * k_exp) :=
            mul_le_mul (by linarith only [hr_le]) hD_le (Nat.cast_nonneg _) (by positivity)
          have h1r : (Δ : ℝ) ≤ (Avail.card : ℝ) + (C.card : ℝ) + (X.card : ℝ) + 2 * (r : ℝ) * (D : ℝ) := by
            have h2r : 2 * r * D = r * D + r * D := by ring
            have hle_nat : Δ ≤ Avail.card + C.card + X.card + 2 * r * D := by omega
            exact_mod_cast hle_nat
          have hD_le_av : (D : ℝ) ≤ (Avail.card : ℝ) := by
            linarith only [h1r, hΔ_ge, hCX_le, h2rD, hn_Delta]
          have hD_le_nat : D ≤ Avail.card := by exact_mod_cast hD_le_av
          omega
        obtain ⟨N_new, hNnew_sub, hNnew_card⟩ := Finset.exists_subset_card_eq hAvail_card
        refine ⟨Fin.snoc N N_new, ?_, ?_⟩
        · intro q
          refine Fin.lastCases ?_ ?_ q
          · simp only [Fin.snoc_last]
            exact ⟨hNnew_sub.trans Finset.sdiff_subset, hNnew_card⟩
          · intro q'
            simp only [Fin.snoc_castSucc]
            exact hN_prop q'
        · intro q₁ q₂
          refine Fin.lastCases ?_ ?_ q₁ <;> refine Fin.lastCases ?_ ?_ q₂
          · intro hne; exact absurd rfl hne
          · intro q₂' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (hNnew_sub hz1)).2 (Finset.mem_biUnion.mpr ⟨q₂', Finset.mem_univ _, hz2⟩)
          · intro q₁' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (hNnew_sub hz1)).2 (Finset.mem_biUnion.mpr ⟨q₁', Finset.mem_univ _, hz2⟩)
          · intro q₂' q₁' hne
            simp only [Fin.snoc_castSucc]
            exact hN_disj q₁' q₂' (fun h => hne (by rw [h]))
    obtain ⟨N_hi, hNhi_prop, hNhi_disj⟩ := hBad_hi r_hi le_rfl
    let F_all : Fin k_vert → Fin k_vert → Finset V := fun i j =>
      if hi : i ∈ X_lo_idx then F_lo i hi j
      else insert (x i) (N_hi (e_hi.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩))
    have h1_le_5m : 1 ≤ 5 * m := by
      have h1' : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
      have h2' : (m_lim : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_lim_le_m
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith only [h1', hmlim_ge_log3, h2']
      have : 1 ≤ m := by exact_mod_cast hm_ge1
      omega
    refine ⟨F_all, ?_, ?_, ?_⟩
    · intro i j
      dsimp [F_all]
      split_ifs with hi
      · exact isExpansion_mono (hFlo_exp i hi j) Finset.sdiff_subset le_rfl
      · set q := e_hi.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        have hq_eq : (e_hi q).1 = (i, j) := by simp [q]
        have hNq := hNhi_prop q
        rw [hq_eq] at hNq
        have hxi_not_Nq : x i ∉ N_hi q := fun h =>
          (Finset.mem_sdiff.mp (hNq.1 h)).2
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
        have hexp1 : IsExpansion G S (insert (x i) (N_hi q)) (x i) D 1 := by
          refine ⟨Finset.insert_subset (hx_S i) (fun z hz => (mem_nbrIn.mp (Finset.mem_sdiff.mp (hNq.1 hz)).1).1),
            Finset.mem_insert_self _ _, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hxi_not_Nq, hNq.2]; omega
          · intro z hz
            rw [Finset.mem_insert] at hz
            rcases hz with rfl | hzN
            · exact ball_mono_radius G _ _ (Nat.zero_le 1)
                (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩)
            · rw [ball_succ, Finset.mem_union]; right
              refine mem_nbrSet.mpr ⟨Finset.mem_insert_of_mem hzN, ?_, x i,
                Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, Finset.mem_insert_self _ _⟩,
                (mem_nbrIn.mp (Finset.mem_sdiff.mp (hNq.1 hzN)).1).2⟩
              simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
              rintro ⟨rfl, _⟩; exact hxi_not_Nq hzN
        exact isExpansion_mono hexp1 Subset.rfl h1_le_5m
    · intro i j
      dsimp [F_all]
      split_ifs with hi
      · exact hFlo_disjCX i hi j
      · set q := e_hi.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        have hq_eq : (e_hi q).1 = (i, j) := by simp [q]
        have hNq := hNhi_prop q
        rw [hq_eq] at hNq
        rw [Finset.disjoint_left]
        intro w hw1 hwCX
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hw1
        have hwN : w ∈ N_hi q := hw1.1.resolve_left hw1.2
        exact (Finset.mem_sdiff.mp (hNq.1 hwN)).2 (Finset.mem_union_left _ hwCX)
    · intro i₁ j₁ i₂ j₂ hne
      dsimp [F_all]
      split_ifs with h1 h2 h2
      · exact hFlo_disj i₁ h1 j₁ i₂ h2 j₂ hne
      · set q₂ := e_hi.symm ⟨(i₂, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        have hq₂_eq : (e_hi q₂).1 = (i₂, j₂) := by simp [q₂]
        have hNq₂ := hNhi_prop q₂
        rw [hq₂_eq] at hNq₂
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hw2
        have hwN : w ∈ N_hi q₂ := hw2.1.resolve_left hw2.2
        have hwUsed : w ∈ UsedLo := Finset.mem_biUnion.mpr ⟨(i₁, j₁), Finset.mem_univ _, by
          simp only [h1, ↓reduceDIte]; exact (Finset.mem_sdiff.mp hw1).1⟩
        exact (Finset.mem_sdiff.mp (hNq₂.1 hwN)).2 (Finset.mem_union_right _ hwUsed)
      · set q₁ := e_hi.symm ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        have hq₁_eq : (e_hi q₁).1 = (i₁, j₁) := by simp [q₁]
        have hNq₁ := hNhi_prop q₁
        rw [hq₁_eq] at hNq₁
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hw1
        have hwN : w ∈ N_hi q₁ := hw1.1.resolve_left hw1.2
        have hwUsed : w ∈ UsedLo := Finset.mem_biUnion.mpr ⟨(i₂, j₂), Finset.mem_univ _, by
          simp only [h2, ↓reduceDIte]; exact (Finset.mem_sdiff.mp hw2).1⟩
        exact (Finset.mem_sdiff.mp (hNq₁.1 hwN)).2 (Finset.mem_union_right _ hwUsed)
      · set q₁ := e_hi.symm ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        set q₂ := e_hi.symm ⟨(i₂, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        have hq_ne : q₁ ≠ q₂ := fun h => by
          have := congrArg (fun q => (e_hi q).1) h
          simp [q₁, q₂] at this
          exact hne (Prod.ext this.1 this.2)
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hw1 hw2
        exact Finset.disjoint_left.mp (hNhi_disj q₁ q₂ hq_ne)
          (hw1.1.resolve_left hw1.2) (hw2.1.resolve_left hw2.2)

end LemExpansion

end Jsp0083
