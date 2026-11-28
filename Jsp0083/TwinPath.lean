import Jsp0083.FindExpansions

/-!
# JSP-000083: Bipartite Parity, Path Gluing, and Twin Paths (Lemma 4.2)
(Liu–Montgomery 2023, Lemma 4.2)

Proves unconditionally:
- `IsBipartiteOn`: proper 2-coloring of `G[S]`.
- `walk_parity_of_bipartite` and `cycle_even_of_bipartite`.
- `isPath_append_of_inter_eq_mid`: gluing two paths sharing only their common endpoint.
- `isAdjuster_mono`: monotonicity of `IsAdjuster` in vertex set and radius.
- `lem_twin_path` (Lemma 4.2): finding a `(D, m, 1)`-adjuster `(x₁, F₁, x₂, F₂, A)` containing a
  shortest cycle `C ⊆ A` in a bipartite sublinear expander with `δ ≥ d - 1`.
-/

open Finset Function Filter

namespace Jsp0083

section BipartiteAndPathGluing

variable {V : Type*} [DecidableEq V]

/-- `G[S]` is bipartite (admits a proper 2-coloring `col : V → Bool` on `S`). -/
def IsBipartiteOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ col : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v

omit [DecidableEq V] in
lemma isBipartiteOn_mono {G : SimpleGraph V} {S' S : Finset V} (h : IsBipartiteOn G S)
    (hsub : S' ⊆ S) : IsBipartiteOn G S' := by
  rcases h with ⟨col, hcol⟩
  exact ⟨col, fun u hu v hv hadj => hcol u (hsub hu) v (hsub hv) hadj⟩

omit [DecidableEq V] in
lemma isBipartiteOn_cutGraph (G : SimpleGraph V) (c : V → Bool) (S : Finset V) :
    IsBipartiteOn (cutGraph G c) S :=
  ⟨c, fun _ _ _ _ hadj => hadj.2⟩

omit [DecidableEq V] in
/-- Along any walk in a properly 2-colored induced subgraph `G[S]`, the color alternates
at every step, so `col u = col v ↔ Even p.length`. -/
lemma walk_parity_of_bipartite {G : SimpleGraph V} {S : Finset V} {col : V → Bool}
    (hcol : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v)
    {u v : V} (p : G.Walk u v) (hsup : ∀ w ∈ p.support, w ∈ S) :
    (col u = col v) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p' ih =>
    have haS : a ∈ S := hsup a (SimpleGraph.Walk.start_mem_support _)
    have hbS : b ∈ S := hsup b (by simp)
    have hsup' : ∀ w ∈ p'.support, w ∈ S := fun w hw => hsup w (by simp [hw])
    have hab : col a ≠ col b := hcol a haS b hbS hadj
    have hih := ih hsup'
    simp only [SimpleGraph.Walk.length_cons]
    have hflip : (col a = col c) ↔ ¬ (col b = col c) := by
      cases hca : col a <;> cases hcb : col b <;> cases hcc : col c <;> simp_all
    rw [hflip, hih, Nat.even_add_one]

omit [DecidableEq V] in
/-- Every cycle in a bipartite induced subgraph `G[S]` has even length. -/
lemma cycle_even_of_bipartite {G : SimpleGraph V} {S : Finset V}
    (hbip : IsBipartiteOn G S) {v₀ : V} {c : G.Walk v₀ v₀}
    (hsup : ∀ w ∈ c.support, w ∈ S) : Even c.length := by
  rcases hbip with ⟨col, hcol⟩
  exact (walk_parity_of_bipartite hcol c hsup).mp rfl

omit [DecidableEq V] in
/-- Gluing two paths `p : a → b` and `q : b → c` whose supports intersect only at `b`
produces a path `p.append q`. -/
lemma isPath_append_of_inter_eq_mid {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ w ∈ p.support, w ∈ q.support → w = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  have hq_nd : q.support.Nodup := hq.support_nodup
  cases hqs : q.support with
  | nil => exact absurd hqs (SimpleGraph.Walk.support_ne_nil q)
  | cons hd tl =>
    have hhd : hd = b := by
      have := SimpleGraph.Walk.head_support q
      simp [hqs] at this; exact this
    rw [hqs] at hq_nd
    simp only [List.tail_cons, List.nodup_append]
    refine ⟨hp.support_nodup, (List.nodup_cons.mp hq_nd).2, ?_⟩
    intro x hxp y hytl hxy
    subst hxy
    have hx_q : x ∈ q.support := by rw [hqs]; exact List.mem_cons_of_mem _ hytl
    have hxb : x = b := hinter x hxp hx_q
    rw [hxb, ← hhd] at hytl
    exact (List.nodup_cons.mp hq_nd).1 hytl

/-- Monotonicity of `IsAdjuster` in ambient vertex set `S` and expansion radius `m`. -/
def isAdjuster_mono {G : SimpleGraph V} {S' S : Finset V} {D m m' k : ℕ}
    (adj : IsAdjuster G S' D m k) (hsub : S' ⊆ S) (hm : m ≤ m') :
    IsAdjuster G S D m' k where
  v₁ := adj.v₁
  F₁ := adj.F₁
  v₂ := adj.v₂
  F₂ := adj.F₂
  A := adj.A
  hF₁_sub := adj.hF₁_sub.trans hsub
  hF₂_sub := adj.hF₂_sub.trans hsub
  hA_sub := adj.hA_sub.trans hsub
  hdisj₁₂ := adj.hdisj₁₂
  hdisj₁A := adj.hdisj₁A
  hdisj₂A := adj.hdisj₂A
  hexp₁ := isExpansion_mono adj.hexp₁ hsub hm
  hexp₂ := isExpansion_mono adj.hexp₂ hsub hm
  hA_card := adj.hA_card.trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 10 hm))
  baseLen := adj.baseLen
  hpaths := adj.hpaths

end BipartiteAndPathGluing

section LemTwinPath

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1200000 in
/-- Lemma 4.2 of Liu–Montgomery (2023) (`lem-twin-path`):
In an `n`-vertex bipartite `(ε₁, ε₂ * d)`-expander `G[S]` with `δ(G[S]) ≥ d - 1`,
given a shortest cycle `c` in `S`, distinct vertices `x₁, x₂ ∈ S \ V(c)`,
`m = ⌊(200 / ε₁) * (log n)^3⌋`, and `1 ≤ D ≤ (log n)^(5 * k)`, there exists a
`(D, m, 1)`-adjuster `(x₁, F₁, x₂, F₂, A)` in `G[S]` with `c.support.toFinset ⊆ A`. -/
theorem lem_twin_path (ε₁ ε₂ : ℝ) (k : ℕ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 5) (hk : 1 ≤ k) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S : Finset V) (d : ℝ)
      (v₀ : V) (c : G.Walk v₀ v₀) (x₁ x₂ : V) (D : ℕ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsBipartiteOn G S →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d - 1 ≤ (degIn G S v : ℝ)) →
      IsShortestCycleIn G S v₀ c →
      x₁ ∈ S → x₂ ∈ S → x₁ ≠ x₂ →
      x₁ ∉ c.support.toFinset → x₂ ∉ c.support.toFinset →
      1 ≤ D → (D : ℝ) ≤ (Real.log (S.card : ℝ)) ^ (5 * k) →
      let m : ℕ := Nat.floor (200 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)
      ∃ adj : IsAdjuster G S D m 1,
        adj.v₁ = x₁ ∧ adj.v₂ = x₂ ∧ c.support.toFinset ⊆ adj.A := by
  classical
  have hε₂_lt1 : ε₂ < 1 := by linarith only [hε₂_lt]
  set k_exp : ℕ := 3 * k + 1
  have hk_exp : 1 ≤ k_exp := by omega
  obtain ⟨d₁, _, hexp_lem⟩ := lem_expansion (V := V) ε₁ ε₂ 4 k_exp hε₁ hε₁_lt hε₂ hε₂_lt1 (by omega) hk_exp
  obtain ⟨d₂, _, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt1
  have hev : ∀ᶠ x : ℝ in atTop,
      d₁ ≤ x ∧ d₂ ≤ x ∧
      200 / ε₁ + 100 ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop d₁, eventually_ge_atTop d₂,
      eventually_log_ge (200 / ε₁ + 100)] with x a b c
    exact ⟨a, b, c⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S d v₀ c x₁ x₂ D hd_ge hd_le hbip hexp hmindeg hmin_c hx₁S hx₂S hx₁₂ hx₁C hx₂C hD1 hD_le m
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_d1, hd_d2, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, _, hn_log⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_100 : (100 : ℝ) ≤ d := (le_max_right d₀ 100).trans hd_ge
  have hd_pos : 0 < d := by linarith only [hd_100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge100 : (100 : ℝ) ≤ Real.log n := by
    have : 0 < 200 / ε₁ := by positivity
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge100]
  set C : Finset V := c.support.toFinset
  -- Step 1: Cycle c has even length 2 * ℓ₀ ≤ 2 * log n; split into R₁, R₂ between x₃, x₄ ∈ C!
  have hc_even : Even c.length := cycle_even_of_bipartite hbip hmin_c.2.1
  rcases hc_even with ⟨ℓ₀, hℓ₀_eq⟩
  have hlen_2l0 : c.length = 2 * ℓ₀ := by omega
  obtain ⟨x₃, hx₃_c, x₄, hx₄_c, hx₃₄, R₁, R₂, hR1p, hR2p, hR1len, hR2len, hR1sup, hR2sup, hR12_int⟩ :=
    cycSplit_even hmin_c.1 hlen_2l0
  have hx₃C : x₃ ∈ C := List.mem_toFinset.mpr hx₃_c
  have hx₄C : x₄ ∈ C := List.mem_toFinset.mpr hx₄_c
  have hx₃S : x₃ ∈ S := hmin_c.2.1 x₃ hx₃_c
  have hx₄S : x₄ ∈ S := hmin_c.2.1 x₄ hx₄_c
  have hC_card : (C.card : ℝ) ≤ 2 * Real.log n := by
    have hsub : C ⊆ (Finset.range c.length).image c.getVert := by
      intro w hw
      obtain ⟨idx, hidx, rfl⟩ := (mem_cycle_support_iff hmin_c.1).mp (List.mem_toFinset.mp hw)
      exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩
    have h1 : C.card ≤ c.length := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    exact (Nat.cast_le.mpr h1).trans (shortest_cycle_length_le_two_log hd_100 hmindeg hmin_c)
  -- Bounds on m:
  have hm_ge_log3 : (Real.log n) ^ 3 ≤ (m : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (200 / ε₁ * (Real.log n) ^ 3)
    have h200 : (200 : ℝ) ≤ 200 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h1 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
    nlinarith only [hfl, h200, h1]
  have hm_le_log4 : (m : ℝ) ≤ (Real.log n) ^ 4 := by
    have hfl : (m : ℝ) ≤ 200 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
    have h200 : 200 / ε₁ ≤ Real.log n := by linarith only [hn_log]
    have hmul := mul_le_mul_of_nonneg_right h200 (pow_nonneg hlogn_pos.le 3)
    have heq : Real.log n * (Real.log n) ^ 3 = (Real.log n) ^ 4 := by ring
    linarith only [hfl, hmul, heq]
  have hm_ge100 : 100 ≤ m := by
    have h1 : (100 : ℝ) ≤ (Real.log n) ^ 3 := by
      calc (100 : ℝ) ≤ Real.log n := hlogn_ge100
        _ = (Real.log n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by omega)
    exact_mod_cast (h1.trans hm_ge_log3)
  have hrad_le_m : 5 * Nat.floor (40 / ε₁ * (Real.log n) ^ 3) ≤ m := by
    dsimp [m]
    apply Nat.le_floor
    have hfl : (Nat.floor (40 / ε₁ * (Real.log n) ^ 3) : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 :=
      Nat.floor_le (by positivity)
    have heq : 5 * (40 / ε₁ * (Real.log n) ^ 3) = 200 / ε₁ * (Real.log n) ^ 3 := by ring
    push_cast
    linarith only [hfl, heq]
  have hconn_len_m : 40 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (200 / ε₁ * (Real.log n) ^ 3)
    have h1 : (1 : ℝ) ≤ 160 / ε₁ * (Real.log n) ^ 3 := by
      have ha : (160 : ℝ) ≤ 160 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have hb : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
      nlinarith only [ha, hb]
    have heq : 40 / ε₁ * (Real.log n) ^ 3 + 160 / ε₁ * (Real.log n) ^ 3 = 200 / ε₁ * (Real.log n) ^ 3 := by ring
    linarith only [hfl, h1, heq]
  -- Step 2: Apply lem_expansion to ![x₁, x₂, x₃, x₄] with D_mat!
  let x_vec : Fin 4 → V := ![x₁, x₂, x₃, x₄]
  have hx_inj : Function.Injective x_vec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x_vec] at hij ⊢
    all_goals first
      | exact absurd hij hx₁₂
      | exact absurd hij.symm hx₁₂
      | exact absurd hij hx₃₄
      | exact absurd hij.symm hx₃₄
      | (rw [hij] at hx₁C; exact hx₁C hx₃C)
      | (rw [← hij] at hx₁C; exact hx₁C hx₃C)
      | (rw [hij] at hx₁C; exact hx₁C hx₄C)
      | (rw [← hij] at hx₁C; exact hx₁C hx₄C)
      | (rw [hij] at hx₂C; exact hx₂C hx₃C)
      | (rw [← hij] at hx₂C; exact hx₂C hx₃C)
      | (rw [hij] at hx₂C; exact hx₂C hx₄C)
      | (rw [← hij] at hx₂C; exact hx₂C hx₄C)
  have hx_inS : ∀ i : Fin 4, x_vec i ∈ S := by
    intro i; fin_cases i <;> simp [x_vec, hx₁S, hx₂S, hx₃S, hx₄S]
  let D_mat : Fin 4 → Fin 4 → ℕ := fun i j =>
    match i.1, j.1 with
    | 0, 0 => D
    | 1, 0 => D
    | 0, 1 => m ^ 3 * D
    | 2, 0 => m ^ 3 * D
    | 1, 1 => m ^ 2 * D
    | 3, 0 => m ^ 2 * D
    | _, _ => 1
  have hm3D_le : ((m ^ 3 * D : ℕ) : ℝ) ≤ (Real.log n) ^ (5 * k_exp) := by
    have h1 : (m : ℝ) ^ 3 ≤ (Real.log n) ^ 12 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_log4 3
      have heq : ((Real.log n) ^ 4) ^ 3 = (Real.log n) ^ 12 := by ring
      linarith only [this, heq]
    have h2 : (m : ℝ) ^ 3 * (D : ℝ) ≤ (Real.log n) ^ (12 + 5 * k) := by
      rw [pow_add]
      exact mul_le_mul h1 hD_le (Nat.cast_nonneg D) (pow_nonneg hlogn_pos.le 12)
    have h3 : (Real.log n) ^ (12 + 5 * k) ≤ (Real.log n) ^ (5 * k_exp) :=
      pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by dsimp [k_exp]; omega)
    push_cast
    exact h2.trans h3
  have hm2D_le : ((m ^ 2 * D : ℕ) : ℝ) ≤ (Real.log n) ^ (5 * k_exp) := by
    have : m ^ 2 * D ≤ m ^ 3 * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.cast_le.mpr this).trans hm3D_le
  have hD_le_exp : (D : ℝ) ≤ (Real.log n) ^ (5 * k_exp) :=
    hD_le.trans (pow_le_pow_right₀ (by linarith only [hlogn_ge100]) (by dsimp [k_exp]; omega))
  have h1_le_exp : (1 : ℝ) ≤ (Real.log n) ^ (5 * k_exp) :=
    one_le_pow₀ (by linarith only [hlogn_ge100])
  have hD_mat_ok : ∀ i j : Fin 4, 1 ≤ D_mat i j ∧ (D_mat i j : ℝ) ≤ (Real.log n) ^ (5 * k_exp) := by
    have hm3_ge1 : 1 ≤ m ^ 3 := one_le_pow₀ (by omega)
    have hm2_ge1 : 1 ≤ m ^ 2 := one_le_pow₀ (by omega)
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [D_mat]
    all_goals first
      | exact ⟨hD1, hD_le_exp⟩
      | exact ⟨by nlinarith only [hD1, hm3_ge1], hm3D_le⟩
      | exact ⟨by nlinarith only [hD1, hm2_ge1], hm2D_le⟩
      | exact ⟨le_rfl, by simpa using h1_le_exp⟩
  obtain ⟨F_raw, hFraw_exp, hFraw_disjCX, hFraw_disj⟩ :=
    hexp_lem G S d v₀ c x_vec D_mat hd_d1 hd_le hexp hmindeg hmin_c hx_inj hx_inS hD_mat_ok
  have hF_exp : ∀ i j : Fin 4, IsExpansion G S (F_raw i j) (x_vec i) (D_mat i j) m :=
    fun i j => isExpansion_mono (hFraw_exp i j) Subset.rfl hrad_le_m
  -- Shorthands for the 6 expansions:
  set F11 := F_raw 0 0
  set F12 := F_raw 0 1
  set F21 := F_raw 1 0
  set F22 := F_raw 1 1
  set F31 := F_raw 2 0
  set F41 := F_raw 3 0
  have hF11 : IsExpansion G S F11 x₁ D m := hF_exp 0 0
  have hF12 : IsExpansion G S F12 x₁ (m ^ 3 * D) m := hF_exp 0 1
  have hF21 : IsExpansion G S F21 x₂ D m := hF_exp 1 0
  have hF22 : IsExpansion G S F22 x₂ (m ^ 2 * D) m := hF_exp 1 1
  have hF31 : IsExpansion G S F31 x₃ (m ^ 3 * D) m := hF_exp 2 0
  have hF41 : IsExpansion G S F41 x₄ (m ^ 2 * D) m := hF_exp 3 0
  have hCX_eq : ∀ i j : Fin 4, Disjoint (F_raw i j \ {x_vec i}) (C ∪ Finset.univ.image x_vec) := hFraw_disjCX
  have hdisj_all : ∀ i₁ j₁ i₂ j₂ : Fin 4, i₁ ≠ i₂ → Disjoint (F_raw i₁ j₁) (F_raw i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    by_cases h1 : w = x_vec i₁
    · subst h1
      have hne2 : x_vec i₁ ≠ x_vec i₂ := fun h => hne (hx_inj h)
      exact Finset.disjoint_left.mp (hCX_eq i₂ j₂)
        (Finset.mem_sdiff.mpr ⟨hw2, Finset.mem_singleton.not.mpr hne2⟩)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩))
    · by_cases h2 : w = x_vec i₂
      · subst h2
        exact Finset.disjoint_left.mp (hCX_eq i₁ j₁)
          (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr h1⟩)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩))
      · exact Finset.disjoint_left.mp (hFraw_disj i₁ j₁ i₂ j₂ (fun h => hne (congrArg Prod.fst h)))
          (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr h1⟩)
          (Finset.mem_sdiff.mpr ⟨hw2, Finset.mem_singleton.not.mpr h2⟩)
  -- Step 3: Connect F12 to F31 avoiding W₁ := (C ∪ F11 ∪ F21 ∪ F22 ∪ F41) \ {x₁, x₃}!
  set W₁ : Finset V := (C ∪ F11 ∪ F21 ∪ F22 ∪ F41) \ {x₁, x₃}
  have hW₁_sub : W₁ ⊆ S \ (F12 ∪ F31) := by
    intro w hw
    rw [Finset.mem_sdiff] at hw ⊢
    have hne13 : w ≠ x₁ ∧ w ≠ x₃ := by
      have := hw.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_union] at hw
      rcases hw.1 with (((hC | h1) | h2) | h3) | h4
      · exact hmin_c.2.1 w (List.mem_toFinset.mp hC)
      · exact hF11.1 h1
      · exact hF21.1 h2
      · exact hF22.1 h3
      · exact hF41.1 h4
    · rw [Finset.mem_union]
      rintro (h12 | h31)
      · simp only [Finset.mem_union] at hw
        rcases hw.1 with (((hC | h1) | h2) | h3) | h4
        · exact Finset.disjoint_left.mp (hCX_eq 0 1)
            (Finset.mem_sdiff.mpr ⟨h12, Finset.mem_singleton.not.mpr hne13.1⟩) (Finset.mem_union_left _ hC)
        · exact Finset.disjoint_left.mp (hFraw_disj 0 1 0 0 (by decide))
            (Finset.mem_sdiff.mpr ⟨h12, Finset.mem_singleton.not.mpr hne13.1⟩)
            (Finset.mem_sdiff.mpr ⟨h1, Finset.mem_singleton.not.mpr hne13.1⟩)
        · exact Finset.disjoint_left.mp (hdisj_all 0 1 1 0 (by decide)) h12 h2
        · exact Finset.disjoint_left.mp (hdisj_all 0 1 1 1 (by decide)) h12 h3
        · exact Finset.disjoint_left.mp (hdisj_all 0 1 3 0 (by decide)) h12 h4
      · simp only [Finset.mem_union] at hw
        rcases hw.1 with (((hC | h1) | h2) | h3) | h4
        · exact Finset.disjoint_left.mp (hCX_eq 2 0)
            (Finset.mem_sdiff.mpr ⟨h31, Finset.mem_singleton.not.mpr hne13.2⟩) (Finset.mem_union_left _ hC)
        · exact Finset.disjoint_left.mp (hdisj_all 2 0 0 0 (by decide)) h31 h1
        · exact Finset.disjoint_left.mp (hdisj_all 2 0 1 0 (by decide)) h31 h2
        · exact Finset.disjoint_left.mp (hdisj_all 2 0 1 1 (by decide)) h31 h3
        · exact Finset.disjoint_left.mp (hdisj_all 2 0 3 0 (by decide)) h31 h4
  have hW₁_card : (W₁.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * ((m ^ 3 * D : ℕ) : ℝ) := by
    have h1 : W₁.card ≤ C.card + F11.card + F21.card + F22.card + F41.card := by
      have a := Finset.card_le_card (Finset.sdiff_subset (s := C ∪ F11 ∪ F21 ∪ F22 ∪ F41) (t := {x₁, x₃}))
      have b := Finset.card_union_le (C ∪ F11 ∪ F21 ∪ F22) F41
      have c' := Finset.card_union_le (C ∪ F11 ∪ F21) F22
      have d' := Finset.card_union_le (C ∪ F11) F21
      have e' := Finset.card_union_le C F11
      dsimp [W₁]; omega
    rw [hF11.2.2.1, hF21.2.2.1, hF22.2.2.1, hF41.2.2.1] at h1
    have hC_m : (C.card : ℝ) ≤ (m : ℝ) := by
      have h1' : 2 * Real.log n ≤ (Real.log n) ^ 3 := by
        have h3 : (Real.log n) ^ 3 = Real.log n * (Real.log n) ^ 2 := by ring
        have hsq : (2 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_ge100]
        nlinarith only [h3, hsq, hlogn_pos]
      linarith only [hC_card, h1', hm_ge_log3]
    have hW1_le : (W₁.card : ℝ) ≤ 5 * (m : ℝ) ^ 2 * (D : ℝ) := by
      have h1r : (W₁.card : ℝ) ≤ (C.card : ℝ) + (D : ℝ) + (D : ℝ) + (m : ℝ) ^ 2 * (D : ℝ) + (m : ℝ) ^ 2 * (D : ℝ) := by
        exact_mod_cast h1
      have hD_ge1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hm_ge1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge1r]
      have hm_le_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 * (D : ℝ) := by
        have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge1r]
        nlinarith only [this, hD_ge1r, hm2_ge1]
      have hD_le_m2 : (D : ℝ) ≤ (m : ℝ) ^ 2 * (D : ℝ) := by nlinarith only [hm2_ge1, hD_ge1r]
      linarith only [h1r, hC_m, hm_le_m2, hD_le_m2]
    have hmul := mul_le_mul hW1_le hm_ge_log3 (by positivity) (by positivity)
    have heq : 5 * (m : ℝ) ^ 2 * (D : ℝ) * (m : ℝ) = 5 * (m : ℝ) ^ 3 * (D : ℝ) := by ring
    have hnn : 0 ≤ (m : ℝ) ^ 3 * (D : ℝ) := by positivity
    push_cast
    linarith only [hmul, heq, hnn]
  have hm3D_ge1 : (1 : ℝ) ≤ ((m ^ 3 * D : ℕ) : ℝ) := by
    have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ (by omega)
    exact_mod_cast (show 1 ≤ m ^ 3 * D by nlinarith only [hD1, hm3])
  obtain ⟨u₁, hu₁, u₃, hu₃, P', hP'p, hP'len, hP'sup⟩ :=
    hconn G S F12 F31 W₁ d ((m ^ 3 * D : ℕ) : ℝ) hd_d2 hd_le hm3D_ge1 hexp hmindeg
      hF12.1 hF31.1 hW₁_sub (by rw [hF12.2.2.1]) (by rw [hF31.2.2.1]) hW₁_card
  obtain ⟨P, hPp, hPlen, hPsub⟩ := extend_path_in_expansions hF12 hF31 hu₁ hu₃ P'
  have hP'len_m : P'.length ≤ m := by exact_mod_cast (hP'len.trans hconn_len_m)
  have hPlen_3m : P.length ≤ 3 * m := by omega
  have hPsup_S : ∀ w ∈ P.support, w ∈ S := fun w hw => by
    rcases hPsub w hw with h | h | h
    · exact hF12.1 h
    · exact (Finset.mem_sdiff.mp (hP'sup w h)).1
    · exact hF31.1 h
  have hP_avoid_W1 : ∀ w ∈ P.support, w ∉ W₁ := fun w hw hwW => by
    rcases hPsub w hw with h | h | h
    · exact (Finset.mem_sdiff.mp (hW₁_sub hwW)).2 (Finset.mem_union_left _ h)
    · exact (Finset.mem_sdiff.mp (hP'sup w h)).2 hwW
    · exact (Finset.mem_sdiff.mp (hW₁_sub hwW)).2 (Finset.mem_union_right _ h)
  -- Step 4: Connect F22 to F41 avoiding W₂ := (C ∪ P.support.toFinset ∪ F11 ∪ F21) \ {x₂, x₄}!
  set W₂ : Finset V := (C ∪ P.support.toFinset ∪ F11 ∪ F21) \ {x₂, x₄}
  have hW₂_sub : W₂ ⊆ S \ (F22 ∪ F41) := by
    intro w hw
    rw [Finset.mem_sdiff] at hw ⊢
    have hne24 : w ≠ x₂ ∧ w ≠ x₄ := by
      have := hw.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_union, List.mem_toFinset] at hw
      rcases hw.1 with ((hC | hP) | h1) | h2
      · exact hmin_c.2.1 w (List.mem_toFinset.mp hC)
      · exact hPsup_S w hP
      · exact hF11.1 h1
      · exact hF21.1 h2
    · rw [Finset.mem_union]
      rintro (h22 | h41)
      · simp only [Finset.mem_union, List.mem_toFinset] at hw
        rcases hw.1 with ((hC | hP) | h1) | h2
        · exact Finset.disjoint_left.mp (hCX_eq 1 1)
            (Finset.mem_sdiff.mpr ⟨h22, Finset.mem_singleton.not.mpr hne24.1⟩) (Finset.mem_union_left _ hC)
        · have hwW1 : w ∈ W₁ := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h22), by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => Finset.disjoint_left.mp (hdisj_all 0 0 1 1 (by decide)) (h ▸ hF11.2.1) h22,
                     fun h => Finset.disjoint_left.mp (hdisj_all 2 0 1 1 (by decide)) (h ▸ hF31.2.1) h22⟩⟩
          exact hP_avoid_W1 w hP hwW1
        · exact Finset.disjoint_left.mp (hdisj_all 1 1 0 0 (by decide)) h22 h1
        · exact Finset.disjoint_left.mp (hFraw_disj 1 1 1 0 (by decide))
            (Finset.mem_sdiff.mpr ⟨h22, Finset.mem_singleton.not.mpr hne24.1⟩)
            (Finset.mem_sdiff.mpr ⟨h2, Finset.mem_singleton.not.mpr hne24.1⟩)
      · simp only [Finset.mem_union, List.mem_toFinset] at hw
        rcases hw.1 with ((hC | hP) | h1) | h2
        · exact Finset.disjoint_left.mp (hCX_eq 3 0)
            (Finset.mem_sdiff.mpr ⟨h41, Finset.mem_singleton.not.mpr hne24.2⟩) (Finset.mem_union_left _ hC)
        · have hwW1 : w ∈ W₁ := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ h41, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => Finset.disjoint_left.mp (hdisj_all 0 0 3 0 (by decide)) (h ▸ hF11.2.1) h41,
                     fun h => Finset.disjoint_left.mp (hdisj_all 2 0 3 0 (by decide)) (h ▸ hF31.2.1) h41⟩⟩
          exact hP_avoid_W1 w hP hwW1
        · exact Finset.disjoint_left.mp (hdisj_all 3 0 0 0 (by decide)) h41 h1
        · exact Finset.disjoint_left.mp (hdisj_all 3 0 1 0 (by decide)) h41 h2
  have hW₂_card : (W₂.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * ((m ^ 2 * D : ℕ) : ℝ) := by
    have hPcard : P.support.toFinset.card ≤ 3 * m + 1 := by
      have := List.toFinset_card_le P.support; rw [SimpleGraph.Walk.length_support] at this; omega
    have h1 : W₂.card ≤ C.card + (3 * m + 1) + F11.card + F21.card := by
      have a := Finset.card_le_card (Finset.sdiff_subset (s := C ∪ P.support.toFinset ∪ F11 ∪ F21) (t := {x₂, x₄}))
      have b := Finset.card_union_le (C ∪ P.support.toFinset ∪ F11) F21
      have c' := Finset.card_union_le (C ∪ P.support.toFinset) F11
      have d' := Finset.card_union_le C P.support.toFinset
      dsimp [W₂]; omega
    rw [hF11.2.2.1, hF21.2.2.1] at h1
    have hC_m : (C.card : ℝ) ≤ (m : ℝ) := by
      have h1' : 2 * Real.log n ≤ (Real.log n) ^ 3 := by
        have h3 : (Real.log n) ^ 3 = Real.log n * (Real.log n) ^ 2 := by ring
        have hsq : (2 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_ge100]
        nlinarith only [h3, hsq, hlogn_pos]
      linarith only [hC_card, h1', hm_ge_log3]
    have hW2_le : (W₂.card : ℝ) ≤ 8 * (m : ℝ) * (D : ℝ) := by
      have h1r : (W₂.card : ℝ) ≤ (C.card : ℝ) + 3 * (m : ℝ) + 1 + (D : ℝ) + (D : ℝ) := by exact_mod_cast h1
      have hD_ge1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hm_ge1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith only [h1r, hC_m, hD_ge1r, hm_ge1r]
    have hmul := mul_le_mul hW2_le hm_ge_log3 (by positivity) (by positivity)
    push_cast
    nlinarith only [hmul]
  have hm2D_ge1 : (1 : ℝ) ≤ ((m ^ 2 * D : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m ^ 2 * D by nlinarith only [hD1, hm_ge100])
  obtain ⟨u₂, hu₂, u₄, hu₄, Q', hQ'p, hQ'len, hQ'sup⟩ :=
    hconn G S F22 F41 W₂ d ((m ^ 2 * D : ℕ) : ℝ) hd_d2 hd_le hm2D_ge1 hexp hmindeg
      hF22.1 hF41.1 hW₂_sub (by rw [hF22.2.2.1]) (by rw [hF41.2.2.1]) hW₂_card
  obtain ⟨Q, hQp, hQlen, hQsub⟩ := extend_path_in_expansions hF22 hF41 hu₂ hu₄ Q'
  have hQ'len_m : Q'.length ≤ m := by exact_mod_cast (hQ'len.trans hconn_len_m)
  have hQlen_3m : Q.length ≤ 3 * m := by omega
  have hQsup_S : ∀ w ∈ Q.support, w ∈ S := fun w hw => by
    rcases hQsub w hw with h | h | h
    · exact hF22.1 h
    · exact (Finset.mem_sdiff.mp (hQ'sup w h)).1
    · exact hF41.1 h
  have hQ_avoid_W2 : ∀ w ∈ Q.support, w ∉ W₂ := fun w hw hwW => by
    rcases hQsub w hw with h | h | h
    · exact (Finset.mem_sdiff.mp (hW₂_sub hwW)).2 (Finset.mem_union_left _ h)
    · exact (Finset.mem_sdiff.mp (hQ'sup w h)).2 hwW
    · exact (Finset.mem_sdiff.mp (hW₂_sub hwW)).2 (Finset.mem_union_right _ h)
  -- Step 5: Assemble the (D, m, 1)-adjuster (x₁, F11, x₂, F21, A)!
  set A : Finset V := (P.support.toFinset ∪ Q.support.toFinset ∪ C) \ {x₁, x₂}
  have hA_sub : A ⊆ S := by
    intro w hw
    have hw' := (Finset.mem_sdiff.mp hw).1
    simp only [Finset.mem_union, List.mem_toFinset] at hw'
    rcases hw' with (hP | hQ) | hC
    · exact hPsup_S w hP
    · exact hQsup_S w hQ
    · exact hmin_c.2.1 w (List.mem_toFinset.mp hC)
  have hA_disj1 : Disjoint F11 A := by
    rw [Finset.disjoint_left]
    intro w hw1 hwA
    rw [Finset.mem_sdiff] at hwA
    have hne1 : w ≠ x₁ := fun h => hwA.2 (by simp [h])
    have hne3 : w ≠ x₃ := fun h => Finset.disjoint_left.mp (hCX_eq 0 0)
      (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr hne1⟩) (Finset.mem_union_left _ (h ▸ hx₃C))
    have hne2 : w ≠ x₂ := fun h => hwA.2 (by simp [h])
    have hne4 : w ≠ x₄ := fun h => Finset.disjoint_left.mp (hCX_eq 0 0)
      (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr hne1⟩) (Finset.mem_union_left _ (h ▸ hx₄C))
    simp only [Finset.mem_union, List.mem_toFinset] at hwA
    rcases hwA.1 with (hP | hQ) | hC
    · exact hP_avoid_W1 w hP (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw1))),
         by simp [hne1, hne3]⟩)
    · exact hQ_avoid_W2 w hQ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hw1), by simp [hne2, hne4]⟩)
    · exact Finset.disjoint_left.mp (hCX_eq 0 0)
        (Finset.mem_sdiff.mpr ⟨hw1, Finset.mem_singleton.not.mpr hne1⟩) (Finset.mem_union_left _ hC)
  have hA_disj2 : Disjoint F21 A := by
    rw [Finset.disjoint_left]
    intro w hw2 hwA
    rw [Finset.mem_sdiff] at hwA
    have hne1 : w ≠ x₁ := fun h => hwA.2 (by simp [h])
    have hne2 : w ≠ x₂ := fun h => hwA.2 (by simp [h])
    have hne3 : w ≠ x₃ := fun h => Finset.disjoint_left.mp (hCX_eq 1 0)
      (Finset.mem_sdiff.mpr ⟨hw2, Finset.mem_singleton.not.mpr hne2⟩) (Finset.mem_union_left _ (h ▸ hx₃C))
    have hne4 : w ≠ x₄ := fun h => Finset.disjoint_left.mp (hCX_eq 1 0)
      (Finset.mem_sdiff.mpr ⟨hw2, Finset.mem_singleton.not.mpr hne2⟩) (Finset.mem_union_left _ (h ▸ hx₄C))
    simp only [Finset.mem_union, List.mem_toFinset] at hwA
    rcases hwA.1 with (hP | hQ) | hC
    · exact hP_avoid_W1 w hP (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw2)),
         by simp [hne1, hne3]⟩)
    · exact hQ_avoid_W2 w hQ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw2, by simp [hne2, hne4]⟩)
    · exact Finset.disjoint_left.mp (hCX_eq 1 0)
        (Finset.mem_sdiff.mpr ⟨hw2, Finset.mem_singleton.not.mpr hne2⟩) (Finset.mem_union_left _ hC)
  have hA_card : A.card ≤ 10 * m * 1 := by
    have hPcard : P.support.toFinset.card ≤ 3 * m + 1 := by
      have := List.toFinset_card_le P.support; rw [SimpleGraph.Walk.length_support] at this; omega
    have hQcard : Q.support.toFinset.card ≤ 3 * m + 1 := by
      have := List.toFinset_card_le Q.support; rw [SimpleGraph.Walk.length_support] at this; omega
    have hC_le_m : C.card ≤ m := by
      have h1' : 2 * Real.log n ≤ (Real.log n) ^ 3 := by
        have h3 : (Real.log n) ^ 3 = Real.log n * (Real.log n) ^ 2 := by ring
        have hsq : (2 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_ge100]
        nlinarith only [h3, hsq, hlogn_pos]
      exact_mod_cast (hC_card.trans (h1'.trans hm_ge_log3))
    have h1 : A.card ≤ P.support.toFinset.card + Q.support.toFinset.card + C.card := by
      have a := Finset.card_le_card (Finset.sdiff_subset (s := P.support.toFinset ∪ Q.support.toFinset ∪ C) (t := {x₁, x₂}))
      have b := Finset.card_union_le (P.support.toFinset ∪ Q.support.toFinset) C
      have c' := Finset.card_union_le P.support.toFinset Q.support.toFinset
      dsimp [A]; omega
    omega
  -- Disjointness properties between P, Q, and C:
  have hP_inter_C : ∀ w ∈ P.support, w ∈ C → w = x₃ := by
    intro w hwP hwC
    by_contra hne3
    have hne1 : w ≠ x₁ := fun h => hx₁C (h ▸ hwC)
    exact hP_avoid_W1 w hwP (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwC))),
       by simp [hne1, hne3]⟩)
  have hQ_inter_C : ∀ w ∈ Q.support, w ∈ C → w = x₄ := by
    intro w hwQ hwC
    by_contra hne4
    have hne2 : w ≠ x₂ := fun h => hx₂C (h ▸ hwC)
    exact hQ_avoid_W2 w hwQ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwC)),
       by simp [hne2, hne4]⟩)
  have hP_disj_Q : ∀ w ∈ P.support, w ∉ Q.support := by
    intro w hwP hwQ
    have hx₂₃ : x₂ ≠ x₃ := fun heq => hx₂C (heq ▸ hx₃C)
    have hne2 : w ≠ x₂ := fun h => hP_avoid_W1 w hwP (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hF21.2.1))),
       by simp [h, hx₁₂.symm, hx₂₃]⟩)
    have hne4 : w ≠ x₄ := fun h => hx₃₄.symm (hP_inter_C w hwP (h ▸ hx₄C) |>.symm.trans h |>.symm)
    exact hQ_avoid_W2 w hwQ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwP))),
       by simp [hne2, hne4]⟩)
  -- Glue P ++ R_b ++ Q.reverse for both R₁ (length ℓ₀ - 1) and R₂ (length ℓ₀ + 1)!
  have hglue : ∀ (R : G.Walk x₃ x₄), R.IsPath → (∀ z ∈ R.support, z ∈ c.support) →
      (P.append (R.append Q.reverse)).IsPath ∧
      (P.append (R.append Q.reverse)).length = P.length + R.length + Q.length ∧
      ∀ w ∈ (P.append (R.append Q.reverse)).support, w ∈ A ∪ {x₁, x₂} := by
    intro R hRp hRsup
    have hRQ : (R.append Q.reverse).IsPath := by
      apply isPath_append_of_inter_eq_mid R Q.reverse hRp hQp.reverse
      intro w hwR hwQr
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQr
      exact hQ_inter_C w hwQr (List.mem_toFinset.mpr (hRsup w hwR))
    have hPRQ : (P.append (R.append Q.reverse)).IsPath := by
      apply isPath_append_of_inter_eq_mid P (R.append Q.reverse) hPp hRQ
      intro w hwP hwRQ
      rw [SimpleGraph.Walk.mem_support_append_iff] at hwRQ
      rcases hwRQ with hwR | hwQr
      · exact hP_inter_C w hwP (List.mem_toFinset.mpr (hRsup w hwR))
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQr
        exact absurd hwQr (hP_disj_Q w hwP)
    refine ⟨hPRQ, by simp; omega, ?_⟩
    intro w hw
    by_cases h12 : w ∈ ({x₁, x₂} : Finset V)
    · exact Finset.mem_union_right _ h12
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨?_, h12⟩
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw
      simp only [Finset.mem_union, List.mem_toFinset]
      rcases hw with hwP | (hwR | hwQr)
      · exact Or.inl (Or.inl hwP)
      · exact Or.inr (List.mem_toFinset.mpr (hRsup w hwR))
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQr
        exact Or.inl (Or.inr hwQr)
  have hpath0 := hglue R₁ hR1p hR1sup
  have hpath1 := hglue R₂ hR2p hR2sup
  have hℓ₀_ge1 : 1 ≤ ℓ₀ := by have := hmin_c.1.three_le_length; omega
  let adj : IsAdjuster G S D m 1 := {
    v₁ := x₁
    F₁ := F11
    v₂ := x₂
    F₂ := F21
    A := A
    hF₁_sub := hF11.1
    hF₂_sub := hF21.1
    hA_sub := hA_sub
    hdisj₁₂ := hdisj_all 0 0 1 0 (by decide)
    hdisj₁A := hA_disj1
    hdisj₂A := hA_disj2
    hexp₁ := hF11
    hexp₂ := hF21
    hA_card := hA_card
    baseLen := P.length + (ℓ₀ - 1) + Q.length
    hpaths := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        exact ⟨P.append (R₁.append Q.reverse), hpath0.1, by rw [hpath0.2.1, hR1len]; omega, hpath0.2.2⟩
      · have hi1 : i = 1 := by omega
        subst hi1
        exact ⟨P.append (R₂.append Q.reverse), hpath1.1, by rw [hpath1.2.1, hR2len]; omega, hpath1.2.2⟩
  }
  refine ⟨adj, rfl, rfl, ?_⟩
  intro w hwC
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hwC, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => hx₁C (h ▸ hwC), fun h => hx₂C (h ▸ hwC)⟩

end LemTwinPath

end Jsp0083
