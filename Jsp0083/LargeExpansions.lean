import Jsp0083.ExpanderConnect

/-!
# JSP-000083: Enlarging Vertex Expansions & Long Paths Between Expansions
(Liu–Montgomery 2023, Lemmas 3.12, 3.13, 3.14 & Corollary 3.15; MMPS26 Lemmas A.8, A.9)

Proves unconditionally (without requiring bipartiteness):
- `isExpansion_of_ball`: `ball G S {v} r` is a `(|ball G S {v} r|, r)`-expansion of `v` inside `S`.
- `isExpansion_of_ball_any_center`: any vertex `w ∈ ball G S {v} r` makes `ball G S {v} r` an expansion of radius `2 * r` around `w`.
- `cl_egg` (Lemma 3.12 / A.8): finding a set `B ⊆ S \ W` of size `≥ n / 25` and radius `≤ (50 / ε₁) (log n)^3`.
- `lem_large_exp` (Lemma 3.13): enlarging 4 disjoint `(D, m)`-expansions to `(⌊n / m^2⌋, 3m)`-expansions.
- `lem_conexp` (Lemma 3.14): finding a `v₁, v₂`-path in `S \ W` of length in `[ℓ, ℓ + 5m]`.
- `longconnect4` (Corollary 3.15 / A.9): finding two disjoint paths connecting `{v₁, v₂}` to `{v₃, v₄}` with combined length in `[ℓ, ℓ + 22m]`.
-/

open Finset Function Filter

namespace Jsp0083

section BallExpansionHelpers

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Transport a walk across endpoint equalities without leaving dependent casts in proof goals. -/
def walkCast {G : SimpleGraph V} {a b a' b' : V} (ha : a = a') (hb : b = b') (w : G.Walk a b) :
    G.Walk a' b' := ha ▸ hb ▸ w

omit [DecidableEq V] in
@[simp] lemma walkCast_isPath {G : SimpleGraph V} {a b a' b' : V} (ha : a = a') (hb : b = b')
    (w : G.Walk a b) : (walkCast ha hb w).IsPath ↔ w.IsPath := by subst ha; subst hb; rfl

omit [DecidableEq V] in
@[simp] lemma walkCast_length {G : SimpleGraph V} {a b a' b' : V} (ha : a = a') (hb : b = b')
    (w : G.Walk a b) : (walkCast ha hb w).length = w.length := by subst ha; subst hb; rfl

omit [DecidableEq V] in
@[simp] lemma walkCast_support {G : SimpleGraph V} {a b a' b' : V} (ha : a = a') (hb : b = b')
    (w : G.Walk a b) : (walkCast ha hb w).support = w.support := by subst ha; subst hb; rfl

/-- Every vertex in `ball G S A r` is reachable from `A ∩ S` via a path staying inside `ball G S A r`. -/
lemma ball_subset_ball_self (G : SimpleGraph V) (S A : Finset V) (r : ℕ) :
    ball G S A r ⊆ ball G (ball G S A r) A r := by
  intro w hw
  obtain ⟨u, hu, p, hp, hlen, hsup⟩ := (mem_ball_iff_exists_path G S A r w).mp hw
  have hu_ball : u ∈ ball G S A r :=
    ball_mono_radius G S A (Nat.zero_le r) hu
  rw [mem_ball_iff_exists_path]
  refine ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hu_ball⟩, p, hp, hlen, ?_⟩
  intro z hz
  rw [mem_ball_iff_exists_path]
  exact ⟨u, hu, p.takeUntil z hz, hp.takeUntil hz,
    (SimpleGraph.Walk.length_takeUntil_le_length p hz).trans hlen,
    fun y hy => hsup y (SimpleGraph.Walk.support_takeUntil_subset_support p hz hy)⟩

/-- For any `v ∈ S` and radius `r`, `ball G S {v} r` is a `(|ball G S {v} r|, r)`-expansion of `v`. -/
lemma isExpansion_of_ball (G : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S) (r : ℕ) :
    IsExpansion G S (ball G S {v} r) v (ball G S {v} r).card r := by
  refine ⟨ball_subset_S G S {v} r, ?_, rfl, ball_subset_ball_self G S {v} r⟩
  exact ball_mono_radius G S {v} (Nat.zero_le r) (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hv⟩)

/-- A `(D, r)`-expansion of `v` is also a `(D, 2 * r)`-expansion of any `w ∈ F`. -/
lemma isExpansion_recenter {G : SimpleGraph V} {S F : Finset V} {v w : V} {D r : ℕ}
    (hexp : IsExpansion G S F v D r) (hw : w ∈ F) :
    IsExpansion G S F w D (2 * r) := by
  rcases hexp with ⟨hFS, _, hcard, hball⟩
  refine ⟨hFS, hw, hcard, ?_⟩
  intro u hu
  obtain ⟨x₁, hx₁, p₁, _, hlen₁, hsup₁⟩ := (mem_ball_iff_exists_path G F {v} r w).mp (hball hw)
  obtain ⟨x₂, hx₂, p₂, _, hlen₂, hsup₂⟩ := (mem_ball_iff_exists_path G F {v} r u).mp (hball hu)
  have hx₁v : x₁ = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx₁).1
  have hx₂v : x₂ = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hx₂).1
  subst x₁; subst x₂
  let q := (p₁.reverse.append p₂).bypass
  rw [mem_ball_iff_exists_path]
  refine ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self w, hw⟩, q,
    SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
  · calc q.length ≤ (p₁.reverse.append p₂).length := SimpleGraph.Walk.length_bypass_le_length _
      _ = p₁.length + p₂.length := by simp
      _ ≤ r + r := Nat.add_le_add hlen₁ hlen₂
      _ = 2 * r := by omega
  · intro z hz
    have hz' := SimpleGraph.Walk.support_bypass_subset_support _ hz
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz'
    rcases hz' with hz1 | hz2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
      exact hsup₁ z hz1
    · exact hsup₂ z hz2

/-- Monotonicity of `IsExpansion` in the radius and ambient set. -/
lemma isExpansion_mono {G : SimpleGraph V} {S₁ S₂ F : Finset V} {v : V} {D m₁ m₂ : ℕ}
    (hexp : IsExpansion G S₁ F v D m₁) (hS : S₁ ⊆ S₂) (hm : m₁ ≤ m₂) :
    IsExpansion G S₂ F v D m₂ :=
  ⟨hexp.1.trans hS, hexp.2.1, hexp.2.2.1, hexp.2.2.2.trans (ball_mono_radius G F {v} hm)⟩

/-- Union of a path `p : G.Walk v u` (inside `S`) and an expansion `F` around `u` (radius `r`)
is an expansion around `v` of radius `p.length + r` and size `|(p.support.toFinset) ∪ F|`. -/
lemma isExpansion_path_union {G : SimpleGraph V} {S F : Finset V} {v u : V} {D r : ℕ}
    (p : G.Walk v u) (hp : p.IsPath) (hsup : ∀ z ∈ p.support, z ∈ S)
    (hexp : IsExpansion G S F u D r) :
    IsExpansion G S (p.support.toFinset ∪ F) v (p.support.toFinset ∪ F).card (p.length + r) := by
  classical
  set U := p.support.toFinset ∪ F
  have hUS : U ⊆ S := Finset.union_subset (fun z hz => hsup z (List.mem_toFinset.mp hz)) hexp.1
  have hvU : v ∈ U := Finset.mem_union_left _ (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p))
  refine ⟨hUS, hvU, rfl, ?_⟩
  intro w hw
  rw [Finset.mem_union] at hw
  rcases hw with hwp | hwF
  · rw [List.mem_toFinset] at hwp
    rw [mem_ball_iff_exists_path]
    refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvU⟩,
      p.takeUntil w hwp, hp.takeUntil hwp,
      (SimpleGraph.Walk.length_takeUntil_le_length p hwp).trans (Nat.le_add_right _ _), ?_⟩
    intro z hz
    exact Finset.mem_union_left _
      (List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support p hwp hz))
  · obtain ⟨x, hx, q, _, hqlen, hqsup⟩ := (mem_ball_iff_exists_path G F {u} r w).mp (hexp.2.2.2 hwF)
    have hxu : x = u := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
    subst x
    let pq := (p.append q).bypass
    rw [mem_ball_iff_exists_path]
    refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvU⟩, pq,
      SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
    · calc pq.length ≤ (p.append q).length := SimpleGraph.Walk.length_bypass_le_length _
        _ = p.length + q.length := SimpleGraph.Walk.length_append p q
        _ ≤ p.length + r := Nat.add_le_add_left hqlen _
    · intro z hz
      have hz' := SimpleGraph.Walk.support_bypass_subset_support _ hz
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz'
      rcases hz' with hz1 | hz2
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hz1)
      · exact Finset.mem_union_right _ (hqsup z hz2)

/-- Ball of a `biUnion` equals the `biUnion` of the balls. -/
lemma ball_biUnion {ι : Type*} [DecidableEq ι] (G : SimpleGraph V) (S : Finset V)
    (I : Finset ι) (f : ι → Finset V) (r : ℕ) :
    ball G S (I.biUnion f) r = I.biUnion (fun i => ball G S (f i) r) := by
  ext w
  rw [mem_ball_iff_exists_path, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, p, hp, hlen, hsup⟩
    rw [Finset.mem_inter, Finset.mem_biUnion] at hu
    rcases hu with ⟨⟨i, hi, hui⟩, huS⟩
    exact ⟨i, hi, (mem_ball_iff_exists_path G S (f i) r w).mpr
      ⟨u, Finset.mem_inter.mpr ⟨hui, huS⟩, p, hp, hlen, hsup⟩⟩
  · rintro ⟨i, hi, hw⟩
    rcases (mem_ball_iff_exists_path G S (f i) r w).mp hw with ⟨u, hu, p, hp, hlen, hsup⟩
    rw [Finset.mem_inter] at hu
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hu.1⟩, hu.2⟩, p, hp, hlen, hsup⟩

/-- Extending a path `p : G.Walk x y` between `x ∈ F₁` and `y ∈ F₂` (internally avoiding `F₁ ∪ F₂`,
or even arbitrary `p`) using expansions `F₁` of `v₁` and `F₂` of `v₂` to a path `v₁ → v₂`
inside `F₁ ∪ p.support ∪ F₂` of length `≤ r₁ + p.length + r₂`. -/
lemma extend_path_in_expansions {G : SimpleGraph V} {S F₁ F₂ : Finset V} {v₁ v₂ x y : V}
    {D₁ D₂ r₁ r₂ : ℕ}
    (hexp₁ : IsExpansion G S F₁ v₁ D₁ r₁) (hexp₂ : IsExpansion G S F₂ v₂ D₂ r₂)
    (hx : x ∈ F₁) (hy : y ∈ F₂) (p : G.Walk x y) :
    ∃ q : G.Walk v₁ v₂, q.IsPath ∧ q.length ≤ r₁ + p.length + r₂ ∧
      ∀ z ∈ q.support, z ∈ F₁ ∨ z ∈ p.support ∨ z ∈ F₂ := by
  obtain ⟨a₁, ha₁, p₁, _, hlen₁, hsup₁⟩ := (mem_ball_iff_exists_path G F₁ {v₁} r₁ x).mp (hexp₁.2.2.2 hx)
  obtain ⟨a₂, ha₂, p₂, _, hlen₂, hsup₂⟩ := (mem_ball_iff_exists_path G F₂ {v₂} r₂ y).mp (hexp₂.2.2.2 hy)
  have ha₁v : a₁ = v₁ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₁).1
  have ha₂v : a₂ = v₂ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₂).1
  subst a₁; subst a₂
  let q := ((p₁.append p).append p₂.reverse).bypass
  refine ⟨q, SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
  · calc q.length ≤ ((p₁.append p).append p₂.reverse).length :=
          SimpleGraph.Walk.length_bypass_le_length _
      _ = p₁.length + p.length + p₂.length := by simp
      _ ≤ r₁ + p.length + r₂ := by omega
  · intro z hz
    have hz' := SimpleGraph.Walk.support_bypass_subset_support _ hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz'
    rcases hz' with (hz1 | hz2) | hz3
    · exact Or.inl (hsup₁ z hz1)
    · exact Or.inr (Or.inl hz2)
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz3
      exact Or.inr (Or.inr (hsup₂ z hz3))

end BallExpansionHelpers

section ClEgg

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- Lemma 3.12 of Liu–Montgomery (2023) / Lemma A.8 of MMPS26 (`cl-egg`):
In an `n`-vertex `(ε₁, ε₂ * d)`-expander `G[S]`, after removing any `W ⊆ S` with
`|W| ≤ ε₁ * n / (100 * (log n)^2)`, there is a set `B ⊆ S \ W` with `|B| ≥ n / 25`
which is a `(|B|, ⌊(50 / ε₁) (log n)^3⌋)`-expansion around some vertex `v ∈ B`
(and hence has diameter at most `2 * ⌊(50 / ε₁) (log n)^3⌋`). -/
theorem cl_egg (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S W : Finset V) (d : ℝ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ v ∈ S, d ≤ (degIn G S v : ℝ)) →
      W ⊆ S →
      (W.card : ℝ) ≤ ε₁ * (S.card : ℝ) / (100 * (Real.log (S.card : ℝ)) ^ 2) →
      ∃ (v : V) (B : Finset V),
        IsExpansion G (S \ W) B v B.card (Nat.floor (50 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)) ∧
        (S.card : ℝ) / 25 ≤ (B.card : ℝ) := by
  have hev : ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧
      15 / ε₂ ≤ x ∧
      10 ≤ Real.log x ∧
      100 / ε₁ ≤ x ∧
      2 ≤ 50 / ε₁ * (Real.log x) ^ 2 := by
    filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (15 / ε₂),
      eventually_log_ge 10, eventually_ge_atTop (100 / ε₁)] with x h1 h2 h3 h4
    refine ⟨h1, h2, h3, h4, ?_⟩
    have h50 : 50 ≤ 50 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have hsq : (100 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [h3]
    nlinarith only [h50, hsq]
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S W d hd_ge hd_le hexp hmindeg hWS hW_card
  have hd_d₀ : d₀ ≤ d := (le_max_left _ _).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_100, hd_15, _, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨hn_100, _, hn_log10, _, hn_l0_2⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  set t : ℝ := ε₂ * d
  set S' : Finset V := S \ W
  set ℓ₀ : ℕ := Nat.floor (50 / ε₁ * (Real.log n) ^ 2)
  set Rmax : ℕ := Nat.floor (Real.log n)
  have hd_pos : 0 < d := by linarith only [hd_100]
  have hn_pos : 0 < n := by linarith only [hn_100]
  have ht_pos : 0 < t := mul_pos hε₂ hd_pos
  have hlogn_pos : 0 < Real.log n := by linarith only [hn_log10]
  have h15_le_t : 15 ≤ t := by dsimp [t]; have := (div_le_iff₀ hε₂).mp hd_15; linarith only [this]
  have hW_small_n : (W.card : ℝ) ≤ n / 100 := by
    have h1 : ε₁ * n / (100 * (Real.log n) ^ 2) ≤ n / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : (100 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hn_log10]
      nlinarith only [hε₁, hε₁_lt, hn_pos, hsq]
    exact hW_card.trans h1
  have hS'_card : n / 2 ≤ (S'.card : ℝ) := by
    have hcard : S'.card = S.card - W.card := Finset.card_sdiff_of_subset hWS
    have hW_le_n : W.card ≤ S.card := Finset.card_le_card hWS
    have hcast : (S'.card : ℝ) = n - (W.card : ℝ) := by
      rw [hcard, Nat.cast_sub hW_le_n]
    linarith only [hcast, hW_small_n, hn_pos]
  -- Early exit if d ≥ n / 20: any single vertex v ∈ S' already has |ball G S' {v} 1| ≥ d - |W| ≥ n / 25!
  by_cases hd_large : n / 20 ≤ d
  · have hS'_ne : S'.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith only [hS'_card, hn_pos]))
    obtain ⟨v, hvS'⟩ := hS'_ne
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hvS').1
    have hsub : nbrIn G S v \ W ⊆ ball G S' {v} 1 := by
      intro u hu
      rw [Finset.mem_sdiff, mem_nbrIn] at hu
      rw [ball_succ, Finset.mem_union]
      right
      rw [mem_nbrSet]
      refine ⟨Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2⟩, ?_, v,
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, hvS'⟩, hu.1.2⟩
      simp only [ball_zero, Finset.mem_inter, Finset.mem_singleton]
      rintro ⟨huv, _⟩
      exact hu.1.2.ne' huv
    have hcard_ge : n / 25 ≤ ((ball G S' {v} 1).card : ℝ) := by
      have h1 : (nbrIn G S v).card ≤ (nbrIn G S v \ W).card + W.card := by
        have := Finset.card_sdiff_add_card_inter (nbrIn G S v) W
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := nbrIn G S v) (s₂ := W))
        omega
      have h2 := Finset.card_le_card hsub
      have h3 : degIn G S v ≤ (ball G S' {v} 1).card + W.card := by dsimp [degIn]; omega
      have h3r : (degIn G S v : ℝ) ≤ ((ball G S' {v} 1).card : ℝ) + (W.card : ℝ) := by exact_mod_cast h3
      linarith only [hmindeg v hvS, h3r, hW_small_n, hd_large]
    have h1_le : 1 ≤ Nat.floor (50 / ε₁ * (Real.log n) ^ 3) := by
      apply Nat.le_floor
      have h50 : 50 ≤ 50 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have h3 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hn_log10])
      nlinarith only [h50, h3]
    exact ⟨v, ball G S' {v} 1, isExpansion_mono (isExpansion_of_ball G S' hvS' 1) Subset.rfl h1_le, hcard_ge⟩
  push Not at hd_large
  -- Predicate P r: there exists U ⊆ S' with |U| ≤ 1 + n / (10 * 4^r) and |B^{ℓ₀ * r}_{S'}(U)| ≥ n / 25.
  let P (r : ℕ) : Prop :=
    ∃ U ⊆ S', (U.card : ℝ) ≤ 1 + n / (10 * (4 : ℝ) ^ r) ∧
      n / 25 ≤ ((ball G S' U (ℓ₀ * r)).card : ℝ)
  have hP0 : P 0 := by
    let k0 : ℕ := Nat.ceil (n / 25)
    have hk0_le_S' : k0 ≤ S'.card := by
      have h1 : (k0 : ℝ) < n / 25 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (k0 : ℝ) ≤ (S'.card : ℝ) := by linarith only [h1, hS'_card, hn_100]
      exact_mod_cast h2
    obtain ⟨U, hUS', hUcard⟩ := Finset.exists_subset_card_eq hk0_le_S'
    refine ⟨U, hUS', ?_, ?_⟩
    · rw [hUcard, pow_zero, mul_one]
      have h1 : (k0 : ℝ) < n / 25 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h1, hn_pos]
    · simp only [mul_zero, ball_zero, Finset.inter_eq_left.mpr hUS', hUcard]
      exact Nat.le_ceil (n / 25)
  let valid := (Finset.range (Rmax + 1)).filter P
  have hvalid_ne : valid.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image valid id hvalid_ne
  have hr_le : r ≤ Rmax := by have := (Finset.mem_filter.mp hr_mem).1; rw [Finset.mem_range] at this; omega
  obtain ⟨U, hUS', hU_card_le, hball_ge⟩ := (Finset.mem_filter.mp hr_mem).2
  -- Show U.card = 1!
  have hU_card_pos : 1 ≤ U.card := by
    by_contra h0
    have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hUe
    have hempty : ball G S' ∅ (ℓ₀ * r) = ∅ := by
      ext x; rw [mem_ball_iff_exists_path]; simp
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hball_ge
    linarith only [hball_ge, hn_pos]
  have hU_card_le1 : U.card ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    -- Since |U| ≥ 2, 1 ≤ n / (10 * 4^r), hence 4^r ≤ n / 10, so r + 1 ≤ Rmax!
    have h4r_le : (4 : ℝ) ^ r ≤ n / 10 := by
      have h2 : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hgt1
      have h1 : (1 : ℝ) ≤ n / (10 * (4 : ℝ) ^ r) := by linarith only [h2, hU_card_le]
      rw [le_div_iff₀ (by positivity)] at h1
      linarith only [h1]
    have hr1_le_Rmax : r + 1 ≤ Rmax := by
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        have h34 : (3 : ℝ) ≤ 4 := by norm_num
        exact one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h34)
      have hlog_eq : (r : ℝ) * Real.log 4 ≤ Real.log (n / 10) := by
        have := Real.log_le_log (by positivity) h4r_le
        rwa [Real.log_pow] at this
      have hlog_div : Real.log (n / 10) = Real.log n - Real.log 10 := Real.log_div hn_pos.ne' (by norm_num)
      have hlog10_ge2 : (2 : ℝ) < Real.log 10 := by
        have h1 : (1 : ℝ) < Real.log 3 := one_lt_log_three
        have h2 : Real.log 3 + Real.log 3 = Real.log 9 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        have h3 : Real.log 9 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
        linarith only [h1, h2, h3]
      have hr1_real : ((r + 1 : ℕ) : ℝ) ≤ Real.log n := by
        push_cast
        have hnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith only [hlog4, hlog_eq, hlog_div, hlog10_ge2, hnn]
      exact Nat.le_floor hr1_real
    -- Expand A := ball G S' U (ℓ₀ * r) by ℓ₀ more steps to size ≥ n / 2!
    set A := ball G S' U (ℓ₀ * r)
    have hA_ge : n / 25 ≤ (A.card : ℝ) := hball_ge
    have hrho_n : ε₁ / (Real.log n) ^ 2 ≤ rho n ε₁ t := by
      dsimp [rho]
      rw [if_neg (by dsimp [t]; nlinarith only [hd_le, hε₂_lt, hd_pos])]
      have harg : 15 * n / t ≤ n := by rw [div_le_iff₀ ht_pos]; nlinarith only [h15_le_t, hn_pos]
      have hlog_pos : 0 < Real.log (15 * n / t) := by
        have h3 : (3 : ℝ) ≤ 15 * n / t := by rw [le_div_iff₀ ht_pos]; dsimp [t]; nlinarith only [hd_le, hε₂_lt, hd_pos]
        exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
      exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
        (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) harg) 2)
    have hbig_ball : n / 2 ≤ ((ball G S' A ℓ₀).card : ℝ) := by
      by_contra hlt_half
      push Not at hlt_half
      have hstep : ∀ j < ℓ₀,
          ((ball G S' A j).card : ℝ) * (1 + ε₁ / (2 * (Real.log n) ^ 2)) ≤
            ((ball G S' A (j + 1)).card : ℝ) := by
        intro j hj
        set Bj := ball G S' A j
        have hBj_sub_S : Bj ⊆ S := (ball_subset_S G S' A j).trans Finset.sdiff_subset
        have hBj_ge_A : (A.card : ℝ) ≤ (Bj.card : ℝ) := by
          exact_mod_cast Finset.card_le_card
            ((subset_ball_zero (ball_subset_S G S' U (ℓ₀ * r))).trans (ball_mono_radius G S' A (Nat.zero_le j)))
        have hBj_lt_half : (Bj.card : ℝ) < n / 2 :=
          lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card (ball_mono_radius G S' A hj.le))) hlt_half
        have hBj_ge_t2 : t / 2 ≤ (Bj.card : ℝ) := by
          have ht_lt : t / 2 < n / 25 := by dsimp [t]; nlinarith only [hd_large, hε₂_lt, hd_pos]
          linarith only [ht_lt, hBj_ge_A, hA_ge]
        have hBj_le_n : (Bj.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hBj_sub_S)
        have hexp_Bj := hexp Bj hBj_sub_S hBj_ge_t2 hBj_lt_half.le
        have hrho_Bj : ε₁ / (Real.log n) ^ 2 ≤ rho (Bj.card : ℝ) ε₁ t :=
          hrho_n.trans (rho_anti hε₁ ht_pos (by linarith only [hBj_ge_t2, ht_pos]) hBj_le_n)
        have hnbr_S : ε₁ / (Real.log n) ^ 2 * (Bj.card : ℝ) ≤ ((nbrSet G S Bj).card : ℝ) :=
          (mul_le_mul_of_nonneg_right hrho_Bj (Nat.cast_nonneg _)).trans hexp_Bj
        have hnbr_S' : ((nbrSet G S Bj).card : ℝ) - (W.card : ℝ) ≤ ((nbrSet G S' Bj).card : ℝ) := by
          have h1 := card_nbrSet_sdiff_ge G S W Bj
          have h2 : (nbrSet G S Bj ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
          have h3 : (nbrSet G S Bj).card ≤ (nbrSet G S' Bj).card + W.card := by dsimp [S']; omega
          have h3r : ((nbrSet G S Bj).card : ℝ) ≤ ((nbrSet G S' Bj).card : ℝ) + (W.card : ℝ) := by
            exact_mod_cast h3
          linarith only [h3r]
        have hW_small : (W.card : ℝ) ≤ ε₁ / (2 * (Real.log n) ^ 2) * (Bj.card : ℝ) := by
          have h1 : ε₁ * n / (100 * (Real.log n) ^ 2) ≤ ε₁ / (2 * (Real.log n) ^ 2) * (n / 25) := by
            have heq1 : ε₁ * n / (100 * (Real.log n) ^ 2) = 1 / 100 * (ε₁ * n / (Real.log n) ^ 2) := by ring
            have heq2 : ε₁ / (2 * (Real.log n) ^ 2) * (n / 25) = 1 / 50 * (ε₁ * n / (Real.log n) ^ 2) := by ring
            have hnn : 0 ≤ ε₁ * n / (Real.log n) ^ 2 := by positivity
            linarith only [heq1, heq2, hnn]
          have h2 : ε₁ / (2 * (Real.log n) ^ 2) * (n / 25) ≤ ε₁ / (2 * (Real.log n) ^ 2) * (Bj.card : ℝ) :=
            mul_le_mul_of_nonneg_left (hA_ge.trans hBj_ge_A) (by positivity)
          exact hW_card.trans (h1.trans h2)
        have hcard_succ : ((ball G S' A (j + 1)).card : ℝ) =
            (Bj.card : ℝ) + ((nbrSet G S' Bj).card : ℝ) := by
          exact_mod_cast card_ball_succ G S' A j
        have heq_half : ε₁ / (Real.log n) ^ 2 * (Bj.card : ℝ) - ε₁ / (2 * (Real.log n) ^ 2) * (Bj.card : ℝ) =
            (Bj.card : ℝ) * (ε₁ / (2 * (Real.log n) ^ 2)) := by ring
        linarith only [hnbr_S, hnbr_S', hW_small, hcard_succ, heq_half]
      -- Geometric induction over ℓ₀ steps
      have hgeom : ∀ j ≤ ℓ₀,
          (A.card : ℝ) * (1 + ε₁ / (2 * (Real.log n) ^ 2)) ^ j ≤ ((ball G S' A j).card : ℝ) := by
        intro j hj
        induction j with
        | zero =>
          simp only [pow_zero, mul_one]
          exact_mod_cast Finset.card_le_card (subset_ball_zero (ball_subset_S G S' U (ℓ₀ * r)))
        | succ j ih =>
          have h1 := ih (by omega)
          have h2 := hstep j (by omega)
          have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + ε₁ / (2 * (Real.log n) ^ 2))
          have heq : (A.card : ℝ) * (1 + ε₁ / (2 * (Real.log n) ^ 2)) ^ (j + 1) =
              (A.card : ℝ) * (1 + ε₁ / (2 * (Real.log n) ^ 2)) ^ j * (1 + ε₁ / (2 * (Real.log n) ^ 2)) := by ring
          linarith only [h2, h3, heq]
      have hfinal := hgeom ℓ₀ le_rfl
      have hbern : 1 + (ℓ₀ : ℝ) * (ε₁ / (2 * (Real.log n) ^ 2)) ≤
          (1 + ε₁ / (2 * (Real.log n) ^ 2)) ^ ℓ₀ :=
        one_add_mul_le_pow (by
          have hnn : 0 ≤ ε₁ / (2 * (Real.log n) ^ 2) := by positivity
          linarith only [hnn]) ℓ₀
      have hℓ₀_ge : 50 / ε₁ * (Real.log n) ^ 2 / 2 ≤ (ℓ₀ : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (50 / ε₁ * (Real.log n) ^ 2)
        linarith only [hfl, hn_l0_2]
      have hmul_ge : (12.5 : ℝ) ≤ (ℓ₀ : ℝ) * (ε₁ / (2 * (Real.log n) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_right hℓ₀_ge (by positivity : 0 ≤ ε₁ / (2 * (Real.log n) ^ 2))
        have heq : 50 / ε₁ * (Real.log n) ^ 2 / 2 * (ε₁ / (2 * (Real.log n) ^ 2)) = 12.5 := by
          field_simp [hε₁.ne', hlogn_pos.ne']; norm_num
        linarith only [h1, heq]
      have hprod : (n / 25) * 13.5 ≤ (A.card : ℝ) * (1 + ε₁ / (2 * (Real.log n) ^ 2)) ^ ℓ₀ :=
        mul_le_mul hA_ge (by linarith only [hbern, hmul_ge]) (by norm_num) (Nat.cast_nonneg _)
      linarith only [hfinal, hprod, hlt_half, hn_pos]
    -- Now |ball G S' U (ℓ₀ * (r + 1))| ≥ n / 2! Partition U into 12 pieces via equivFin!
    have hball_r1 : n / 2 ≤ ((ball G S' U (ℓ₀ * (r + 1))).card : ℝ) := by
      have heq : ℓ₀ * (r + 1) = ℓ₀ * r + ℓ₀ := by ring
      rw [heq, ball_add]
      exact hbig_ball
    let e : U ≃ Fin U.card := U.equivFin
    let piece (j : Fin 12) : Finset V :=
      U.attach.filter (fun u => (e u).val % 12 = j.val) |>.map ⟨Subtype.val, Subtype.val_injective⟩
    have hpiece_sub : ∀ j : Fin 12, piece j ⊆ U := by
      intro j v hv
      rcases Finset.mem_map.mp hv with ⟨⟨u, hu⟩, _, rfl⟩
      exact hu
    have hU_eq_biUnion : U = Finset.univ.biUnion piece := by
      ext v
      constructor
      · intro hv
        refine Finset.mem_biUnion.mpr ⟨⟨(e ⟨v, hv⟩).val % 12, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_univ _, ?_⟩
        refine Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
        exact hpiece_sub j hvj
    have hpiece_card : ∀ j : Fin 12, (piece j).card ≤ (U.card - 1) / 12 + 1 := by
      intro j
      -- Map piece j injectively into Fin ((U.card - 1) / 12 + 1) via u ↦ (e u).val / 12!
      let g : {u // u ∈ U} → ℕ := fun u => (e u).val / 12
      have hinj : Set.InjOn g ((U.attach.filter (fun u => (e u).val % 12 = j.val) : Finset _) : Set _) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
        have hval : (e u₁).val = (e u₂).val := by
          have h1 := Nat.div_add_mod (e u₁).val 12
          have h2 := Nat.div_add_mod (e u₂).val 12
          dsimp [g] at hEq
          omega
        exact e.injective (Fin.ext hval)
      have hsub : (U.attach.filter (fun u => (e u).val % 12 = j.val)).image g ⊆
          Finset.range ((U.card - 1) / 12 + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
        rw [Finset.mem_range]
        have hlt := (e u).isLt
        dsimp [g]; omega
      calc (piece j).card
          = (U.attach.filter (fun u => (e u).val % 12 = j.val)).card := Finset.card_map _
        _ = ((U.attach.filter (fun u => (e u).val % 12 = j.val)).image g).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((U.card - 1) / 12 + 1)).card := Finset.card_le_card hsub
        _ = (U.card - 1) / 12 + 1 := Finset.card_range _
    -- By pigeonhole, some j : Fin 12 has |ball G S' (piece j) (ℓ₀ * (r + 1))| ≥ n / 25!
    have hex_j : ∃ j : Fin 12, n / 25 ≤ ((ball G S' (piece j) (ℓ₀ * (r + 1))).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hcov : ball G S' U (ℓ₀ * (r + 1)) =
          Finset.univ.biUnion (fun j : Fin 12 => ball G S' (piece j) (ℓ₀ * (r + 1))) := by
        conv_lhs => rw [hU_eq_biUnion]
        exact ball_biUnion G S' Finset.univ piece (ℓ₀ * (r + 1))
      have hsum_nat : (ball G S' U (ℓ₀ * (r + 1))).card ≤
          ∑ j : Fin 12, (ball G S' (piece j) (ℓ₀ * (r + 1))).card := by
        rw [hcov]; exact Finset.card_biUnion_le
      have hsum_r : ((ball G S' U (ℓ₀ * (r + 1))).card : ℝ) ≤
          ∑ j : Fin 12, ((ball G S' (piece j) (ℓ₀ * (r + 1))).card : ℝ) := by exact_mod_cast hsum_nat
      have hsum_lt : ∑ j : Fin 12, ((ball G S' (piece j) (ℓ₀ * (r + 1))).card : ℝ) <
          ∑ _j : Fin 12, (n / 25) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hnone j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      linarith only [hball_r1, hsum_r, hsum_lt, hn_pos]
    obtain ⟨j, hj_ball⟩ := hex_j
    have hj_card : ((piece j).card : ℝ) ≤ 1 + n / (10 * (4 : ℝ) ^ (r + 1)) := by
      have h1 : ((piece j).card : ℝ) ≤ (((U.card - 1) / 12 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hpiece_card j
      have h2 : (((U.card - 1) / 12 : ℕ) : ℝ) ≤ ((U.card : ℝ) - 1) / 12 := by
        have hnat : ((U.card - 1) / 12) * 12 ≤ U.card - 1 := Nat.div_mul_le_self _ 12
        have hr : ((((U.card - 1) / 12 : ℕ) : ℝ)) * 12 ≤ ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hU_card_pos, Nat.cast_one] at hr
        linarith only [hr]
      have h3 : ((U.card : ℝ) - 1) / 12 ≤ n / (10 * (4 : ℝ) ^ (r + 1)) := by
        have h4 : (U.card : ℝ) - 1 ≤ n / (10 * (4 : ℝ) ^ r) := by linarith only [hU_card_le]
        have h5 : (n / (10 * (4 : ℝ) ^ r)) / 12 = n / (120 * (4 : ℝ) ^ r) := by ring
        have h6 : n / (120 * (4 : ℝ) ^ r) ≤ n / (40 * (4 : ℝ) ^ r) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 4) r])
        have h7 : n / (40 * (4 : ℝ) ^ r) = n / (10 * (4 : ℝ) ^ (r + 1)) := by rw [pow_succ]; ring
        linarith only [h4, h5, h6, h7]
      linarith only [h1, h2, h3]
    have hPr1 : P (r + 1) := ⟨piece j, (hpiece_sub j).trans hUS', hj_card, hj_ball⟩
    have hr1_mem : r + 1 ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPr1⟩
    have := hr_max (r + 1) hr1_mem
    simp at this
  -- Hence U.card = 1!
  have hU_eq1 : U.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hU_eq1
  have hvS' : v ∈ S' := hUS' (Finset.mem_singleton_self v)
  refine ⟨v, ball G S' {v} (ℓ₀ * r), ?_, hball_ge⟩
  have hrad : ℓ₀ * r ≤ Nat.floor (50 / ε₁ * (Real.log n) ^ 3) := by
    have h1 : (ℓ₀ : ℝ) ≤ 50 / ε₁ * (Real.log n) ^ 2 := Nat.floor_le (by positivity)
    have h2 : (r : ℝ) ≤ Real.log n := (Nat.cast_le.mpr hr_le).trans (Nat.floor_le hlogn_pos.le)
    have h3 : ((ℓ₀ * r : ℕ) : ℝ) ≤ 50 / ε₁ * (Real.log n) ^ 3 := by
      push_cast
      calc (ℓ₀ : ℝ) * (r : ℝ) ≤ (50 / ε₁ * (Real.log n) ^ 2) * Real.log n :=
            mul_le_mul h1 h2 (Nat.cast_nonneg r) (by positivity)
        _ = 50 / ε₁ * (Real.log n) ^ 3 := by ring
    exact Nat.le_floor h3
  exact isExpansion_mono (isExpansion_of_ball G S' hvS' (ℓ₀ * r)) Subset.rfl hrad

end ClEgg

section LargeExpAndConexp

variable {V : Type*} [DecidableEq V]

/-- Helper: given a finite family of pairwise disjoint sets `f : Fin M → Finset V` and a set `T`
with `T.card ≤ K`, the number of `j : Fin M` with `¬ Disjoint T (f j)` is at most `K`. -/
lemma card_filter_not_disjoint_le {M : ℕ} (T : Finset V) (f : Fin M → Finset V)
    (hdisj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (f j₁) (f j₂)) :
    (Finset.univ.filter (fun j : Fin M => ¬ Disjoint T (f j))).card ≤ T.card := by
  classical
  set hit := Finset.univ.filter (fun j : Fin M => ¬ Disjoint T (f j))
  have hex : ∀ j ∈ hit, ∃ x ∈ T, x ∈ f j := by
    intro j hj
    have hnd : ¬ Disjoint T (f j) := (Finset.mem_filter.mp hj).2
    rw [Finset.not_disjoint_iff] at hnd
    exact hnd
  let pick' (j : {j : Fin M // j ∈ hit}) : V := Classical.choose (hex j.1 j.2)
  have hpick_mem : ∀ j : {j : Fin M // j ∈ hit}, pick' j ∈ T ∧ pick' j ∈ f j.1 :=
    fun j => Classical.choose_spec (hex j.1 j.2)
  have hinj : Function.Injective pick' := by
    intro j₁ j₂ heq
    by_contra hne
    have hne1 : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
    have h1 := (hpick_mem j₁).2
    have h2 := (hpick_mem j₂).2
    rw [← heq] at h2
    exact Finset.disjoint_left.mp (hdisj j₁.1 j₂.1 hne1) h1 h2
  have hsub : hit.attach.image pick' ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (hpick_mem j).1
  calc hit.card = hit.attach.card := (Finset.card_attach).symm
    _ = (hit.attach.image pick').card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- Counting bad 4-tuples `r : Fin 4 → Fin M` whose `i₂`-th coordinate satisfies a predicate
that holds for at most `K` values of `r i₂` for each fixed assignment of the other coordinates. -/
lemma card_bad_tuples_le {M K : ℕ} (i₁ i₂ : Fin 4) (hne : i₁ ≠ i₂)
    (P : Fin M → Fin M → Prop) [∀ a b, Decidable (P a b)]
    (hbad : ∀ a : Fin M, (Finset.univ.filter (fun b : Fin M => P a b)).card ≤ K) :
    (Finset.univ.filter (fun r : Fin 4 → Fin M => P (r i₁) (r i₂))).card ≤ K * M ^ 3 := by
  classical
  -- Partition Fin 4 → Fin M by the restriction to Fin 4 \ {i₂} (equivalently, function update)!
  let drop (r : Fin 4 → Fin M) : {i : Fin 4 // i ≠ i₂} → Fin M := fun i => r i.1
  let fiber (g : {i : Fin 4 // i ≠ i₂} → Fin M) : Finset (Fin 4 → Fin M) :=
    Finset.univ.filter (fun r => drop r = g ∧ P (r i₁) (r i₂))
  have hcov : Finset.univ.filter (fun r : Fin 4 → Fin M => P (r i₁) (r i₂)) =
      (Finset.univ : Finset ({i : Fin 4 // i ≠ i₂} → Fin M)).biUnion fiber := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    constructor
    · intro hr; exact ⟨drop r, rfl, hr⟩
    · rintro ⟨_, _, hr⟩; exact hr
  have hfib_le : ∀ g : {i : Fin 4 // i ≠ i₂} → Fin M, (fiber g).card ≤ K := by
    intro g
    let eval (r : Fin 4 → Fin M) : Fin M := r i₂
    have hinj : Set.InjOn eval ((fiber g : Finset _) : Set _) := by
      intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      funext i
      by_cases hi : i = i₂
      · subst hi; exact heq
      · have h1 := congrFun hr₁.1 ⟨i, hi⟩
        have h2 := congrFun hr₂.1 ⟨i, hi⟩
        exact h1.trans h2.symm
    have hsub : (fiber g).image eval ⊆ Finset.univ.filter (fun b : Fin M => P (g ⟨i₁, hne⟩) b) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨r, hr, rfl⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have h1 : r i₁ = g ⟨i₁, hne⟩ := congrFun hr.1 ⟨i₁, hne⟩
      rw [← h1]; exact hr.2
    calc (fiber g).card = ((fiber g).image eval).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun b : Fin M => P (g ⟨i₁, hne⟩) b)).card := Finset.card_le_card hsub
      _ ≤ K := hbad (g ⟨i₁, hne⟩)
  have hcard_dom : Fintype.card ({i : Fin 4 // i ≠ i₂} → Fin M) = M ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h3 : Fintype.card {i : Fin 4 // i ≠ i₂} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [h3]
  calc (Finset.univ.filter (fun r : Fin 4 → Fin M => P (r i₁) (r i₂))).card
      = ((Finset.univ : Finset ({i : Fin 4 // i ≠ i₂} → Fin M)).biUnion fiber).card := by rw [hcov]
    _ ≤ ∑ g : {i : Fin 4 // i ≠ i₂} → Fin M, (fiber g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g : {i : Fin 4 // i ≠ i₂} → Fin M, K := Finset.sum_le_sum fun g _ => hfib_le g
    _ = M ^ 3 * K := by rw [Finset.sum_const, Finset.card_univ, hcard_dom, smul_eq_mul]
    _ = K * M ^ 3 := Nat.mul_comm _ _

set_option maxHeartbeats 1600000 in
/-- Lemma 3.13 of Liu–Montgomery (2023) (`lem-large-exp`):
Given 4 pairwise disjoint `(D, m)`-expansions `F 0, ..., F 3` around `v 0, ..., v 3` in `S \ A`
with `(log n)^10 ≤ D ≤ n / (log n)^10`, `100 / ε₁ * (log n)^3 ≤ m ≤ 1000 / ε₁ * (log n)^3`, and
`|A| ≤ D / (log n)^3`, there exist 4 pairwise disjoint `(⌊n / m^2⌋, 3 * m)`-expansions
`F' 0, ..., F' 3` around `v 0, ..., v 3` in `S \ A`. -/
theorem lem_large_exp (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S A : Finset V) (d : ℝ) (D m : ℕ)
      (v : Fin 4 → V) (F : Fin 4 → Finset V),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ w ∈ S, d ≤ (degIn G S w : ℝ)) →
      A ⊆ S →
      (Real.log (S.card : ℝ)) ^ 10 ≤ (D : ℝ) →
      (D : ℝ) ≤ (S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 10 →
      100 / ε₁ * (Real.log (S.card : ℝ)) ^ 3 ≤ (m : ℝ) →
      (m : ℝ) ≤ 1000 / ε₁ * (Real.log (S.card : ℝ)) ^ 3 →
      (A.card : ℝ) ≤ (D : ℝ) / (Real.log (S.card : ℝ)) ^ 3 →
      (∀ i : Fin 4, IsExpansion G (S \ A) (F i) (v i) D m) →
      (∀ i j : Fin 4, i ≠ j → Disjoint (F i) (F j)) →
      ∃ F' : Fin 4 → Finset V,
        (∀ i : Fin 4, IsExpansion G (S \ A) (F' i) (v i) (Nat.floor ((S.card : ℝ) / (m : ℝ) ^ 2)) (3 * m)) ∧
        (∀ i j : Fin 4, i ≠ j → Disjoint (F' i) (F' j)) := by
  classical
  obtain ⟨d₁, hd₁_100, hclegg⟩ := cl_egg (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  obtain ⟨d₂, hd₂_100, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  have hev : ∀ᶠ x : ℝ in atTop,
      d₁ ≤ x ∧ d₂ ≤ x ∧
      max (1000 / ε₁) (10000000000 / ε₁ ^ 2) + 1000 ≤ Real.log x ∧
      (Real.log x) ^ 10 ≤ x / 25 ∧
      2 * (1000 / ε₁) ^ 2 * (Real.log x) ^ 16 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 10 ≤ x / 25 := by
      filter_upwards [eventually_mul_log_pow_le_rpow 10 (a := 1) zero_lt_one 25] with x hx
      rw [Real.rpow_one] at hx; linarith only [hx]
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * (1000 / ε₁) ^ 2 * (Real.log x) ^ 16 ≤ x := by
      filter_upwards [eventually_mul_log_pow_le_rpow 16 (a := 1) zero_lt_one (2 * (1000 / ε₁) ^ 2)] with x hx
      rw [Real.rpow_one] at hx; exact hx
    filter_upwards [eventually_ge_atTop d₁, eventually_ge_atTop d₂,
      eventually_log_ge (max (1000 / ε₁) (10000000000 / ε₁ ^ 2) + 1000), h1, h2] with x a b c d' e
    exact ⟨a, b, c, d', e⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S A d D m v F hd_ge hd_le hexp hmindeg hAS hD_lo hD_hi hm_lo hm_hi hA_card hF_exp hF_disj
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_d1, hd_d2, _, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, _, hn_log, hn_10_25, hn_16⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_pos : 0 < d := by linarith only [hd_ge, le_max_right d₀ 100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have : 0 ≤ max (1000 / ε₁) (10000000000 / ε₁ ^ 2) := le_trans (by positivity) (le_max_left _ _)
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge1000]
  have hlogn_big1 : 1000 / ε₁ ≤ Real.log n := by linarith only [hn_log, le_max_left (1000 / ε₁) (10000000000 / ε₁ ^ 2)]
  have hlogn_big2 : 10000000000 / ε₁ ^ 2 ≤ Real.log n := by linarith only [hn_log, le_max_right (1000 / ε₁) (10000000000 / ε₁ ^ 2)]
  have hm_pos_r : (1 : ℝ) ≤ (m : ℝ) := by
    have h1 : (100 : ℝ) ≤ 100 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h2 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    nlinarith only [hm_lo, h1, h2]
  have hm_ge1 : 1 ≤ m := by exact_mod_cast hm_pos_r
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) :=
    (one_le_pow₀ (by linarith only [hlogn_ge1000])).trans hD_lo
  set D' : ℕ := Nat.floor (n / (m : ℝ) ^ 2)
  have hD'_ge_D : (D : ℝ) ≤ (D' : ℝ) := by
    have hm2_le : (m : ℝ) ^ 2 ≤ (1000 / ε₁) ^ 2 * (Real.log n) ^ 6 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_hi 2
      have heq : (1000 / ε₁ * (Real.log n) ^ 3) ^ 2 = (1000 / ε₁) ^ 2 * (Real.log n) ^ 6 := by ring
      linarith only [this, heq]
    have hdiv_ge : 2 * (Real.log n) ^ 10 ≤ n / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (by linarith only [hm_pos_r]) 2)]
      have h1 : 2 * (Real.log n) ^ 10 * (m : ℝ) ^ 2 ≤ 2 * (Real.log n) ^ 10 * ((1000 / ε₁) ^ 2 * (Real.log n) ^ 6) :=
        mul_le_mul_of_nonneg_left hm2_le (by positivity)
      have heq : 2 * (Real.log n) ^ 10 * ((1000 / ε₁) ^ 2 * (Real.log n) ^ 6) =
          2 * (1000 / ε₁) ^ 2 * (Real.log n) ^ 16 := by ring
      linarith only [h1, heq, hn_16]
    have hD_le_div : (D : ℝ) + 1 ≤ n / (m : ℝ) ^ 2 := by
      -- D ≤ n / (log n)^10, wait: we also need D ≤ n / m^2 - 1!
      -- Since m ≤ 1000 / ε₁ * (log n)^3 ≤ (log n)^4 (because 1000 / ε₁ ≤ log n!),
      -- m^2 ≤ (log n)^8, so n / m^2 ≥ n / (log n)^8 ≥ 2 * (n / (log n)^10) ≥ 2 * D ≥ D + 1!
      have hm_le_4 : (m : ℝ) ≤ (Real.log n) ^ 4 := by
        have := mul_le_mul_of_nonneg_right hlogn_big1 (pow_nonneg hlogn_pos.le 3)
        have heq : Real.log n * (Real.log n) ^ 3 = (Real.log n) ^ 4 := by ring
        linarith only [hm_hi, this, heq]
      have hm2_le_8 : (m : ℝ) ^ 2 ≤ (Real.log n) ^ 8 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_4 2
        have heq : ((Real.log n) ^ 4) ^ 2 = (Real.log n) ^ 8 := by ring
        linarith only [this, heq]
      have hdiv8 : n / (Real.log n) ^ 8 ≤ n / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hn_pos.le (pow_pos (by linarith only [hm_pos_r]) 2) hm2_le_8
      have h2D : 2 * (D : ℝ) ≤ n / (Real.log n) ^ 8 := by
        have h1 : 2 * (n / (Real.log n) ^ 10) ≤ n / (Real.log n) ^ 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogn_pos 10) (pow_pos hlogn_pos 8)]
          have h10 : (Real.log n) ^ 10 = (Real.log n) ^ 8 * (Real.log n) ^ 2 := by ring
          have hsq : (2 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_ge1000]
          rw [h10]
          have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hn_pos.le (pow_nonneg hlogn_pos.le 8))
          linarith only [this]
        linarith only [hD_hi, h1]
      linarith only [h2D, hdiv8, hD_ge1]
    have hfl := Nat.sub_one_lt_floor (n / (m : ℝ) ^ 2)
    linarith only [hD_le_div, hfl]
  have hD'_ge1 : 1 ≤ D' := by exact_mod_cast (hD_ge1.trans hD'_ge_D)
  have hD'_le_div : (D' : ℝ) ≤ n / (m : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hD'_le_25 : (D' : ℝ) ≤ n / 25 := by
    have hm2_ge25 : (25 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (100 : ℝ) ≤ (m : ℝ) := by
        have h100 : (100 : ℝ) ≤ 100 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
        have h3 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
        nlinarith only [hm_lo, h100, h3]
      nlinarith only [h1]
    exact hD'_le_div.trans (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hm2_ge25)
  -- Step 1: Iteratively extract 4 * M = 256 * m pairwise disjoint sets B_k ⊆ S \ (A ∪ ⋃ F_i)
  -- of size D' and diameter ≤ m (so every w ∈ B_k has IsExpansion G (S \ A) B_k w D' m).
  set M : ℕ := 64 * m
  have hM_pos : 0 < M := by omega
  set W₀ : Finset V := A ∪ Finset.univ.biUnion F
  have hW₀_sub : W₀ ⊆ S := Finset.union_subset hAS (Finset.biUnion_subset.mpr fun i _ => (hF_exp i).1.trans Finset.sdiff_subset)
  have hW₀_card : (W₀.card : ℝ) ≤ 5 * (D : ℝ) := by
    have h1 : W₀.card ≤ A.card + ∑ i : Fin 4, (F i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h2 : ∑ i : Fin 4, (F i).card = 4 * D := by
      have hconst : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (F i).card = D := fun i _ => (hF_exp i).2.2.1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1r : (W₀.card : ℝ) ≤ (A.card : ℝ) + 4 * (D : ℝ) := by exact_mod_cast (h2 ▸ h1)
    have hA_le_D : (A.card : ℝ) ≤ (D : ℝ) := by
      have h3 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
      have hdiv : (D : ℝ) / (Real.log n) ^ 3 ≤ (D : ℝ) := div_le_self (Nat.cast_nonneg D) h3
      exact hA_card.trans hdiv
    linarith only [h1r, hA_le_D]
  have hex_B : ∀ k ≤ 4 * M, ∃ B : Fin k → Finset V,
      (∀ j : Fin k, B j ⊆ S \ W₀ ∧ (B j).card = D' ∧ ∀ w ∈ B j, IsExpansion G (S \ A) (B j) w D' m) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ k ih =>
      obtain ⟨B, hB_prop, hB_disj⟩ := ih (by omega)
      let Wk : Finset V := W₀ ∪ Finset.univ.biUnion B
      have hWk_sub : Wk ⊆ S := Finset.union_subset hW₀_sub
        (Finset.biUnion_subset.mpr fun j _ => (hB_prop j).1.trans Finset.sdiff_subset)
      have hWk_card : (Wk.card : ℝ) ≤ ε₁ * n / (100 * (Real.log n) ^ 2) := by
        have h1 : Wk.card ≤ W₀.card + ∑ j : Fin k, (B j).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
        have h2 : ∑ j : Fin k, (B j).card = k * D' := by
          have hc : ∀ j ∈ (Finset.univ : Finset (Fin k)), (B j).card = D' := fun j _ => (hB_prop j).2.1
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h1r : (Wk.card : ℝ) ≤ (W₀.card : ℝ) + (k : ℝ) * (D' : ℝ) := by exact_mod_cast (h2 ▸ h1)
        have h5D : 5 * (D : ℝ) ≤ ε₁ * n / (200 * (Real.log n) ^ 2) := by
          have h1' : 5 * (n / (Real.log n) ^ 10) ≤ ε₁ * n / (200 * (Real.log n) ^ 2) := by
            rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogn_pos 10) (by positivity)]
            have h10 : (Real.log n) ^ 10 = (Real.log n) ^ 2 * (Real.log n) ^ 8 := by ring
            have h8 : 1000 / ε₁ ≤ (Real.log n) ^ 8 := by
              calc 1000 / ε₁ ≤ Real.log n := hlogn_big1
                _ = (Real.log n) ^ 1 := (pow_one _).symm
                _ ≤ (Real.log n) ^ 8 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
            have hmul : (1000 : ℝ) ≤ ε₁ * (Real.log n) ^ 8 := by
              have := (div_le_iff₀ hε₁).mp h8; linarith only [this]
            rw [h10]
            have hfac := mul_le_mul_of_nonneg_left hmul (mul_nonneg hn_pos.le (pow_nonneg hlogn_pos.le 2))
            linarith only [hfac]
          linarith only [hD_hi, h1']
        have hkD' : (k : ℝ) * (D' : ℝ) ≤ ε₁ * n / (200 * (Real.log n) ^ 2) := by
          have hk_le : (k : ℝ) ≤ 256 * (m : ℝ) := by exact_mod_cast (show k ≤ 256 * m by omega)
          have h1' : (k : ℝ) * (D' : ℝ) ≤ 256 * (m : ℝ) * (n / (m : ℝ) ^ 2) :=
            mul_le_mul hk_le hD'_le_div (Nat.cast_nonneg _) (by positivity)
          have h2' : 256 * (m : ℝ) * (n / (m : ℝ) ^ 2) = 256 * n / (m : ℝ) := by
            have hmne : (m : ℝ) ≠ 0 := by linarith only [hm_pos_r]
            field_simp [hmne]
          have h3' : 256 * n / (m : ℝ) ≤ 256 * n / (100 / ε₁ * (Real.log n) ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hm_lo
          have h4' : 256 * n / (100 / ε₁ * (Real.log n) ^ 3) ≤ ε₁ * n / (200 * (Real.log n) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h512 : 256 * 200 ≤ 100 * Real.log n := by linarith only [hlogn_ge1000]
            have h3 : (Real.log n) ^ 3 = (Real.log n) ^ 2 * Real.log n := by ring
            have hmul := mul_le_mul_of_nonneg_left h512 (mul_nonneg hn_pos.le (pow_nonneg hlogn_pos.le 2))
            have heq1 : 256 * n * (200 * (Real.log n) ^ 2) = n * (Real.log n) ^ 2 * (256 * 200) := by ring
            have heq2 : ε₁ * n * (100 / ε₁ * (Real.log n) ^ 3) = n * (Real.log n) ^ 2 * (100 * Real.log n) := by
              rw [h3]; field_simp [hε₁.ne']
            linarith only [hmul, heq1, heq2]
          linarith only [h1', h2', h3', h4']
        have hsum : ε₁ * n / (200 * (Real.log n) ^ 2) + ε₁ * n / (200 * (Real.log n) ^ 2) =
            ε₁ * n / (100 * (Real.log n) ^ 2) := by ring
        linarith only [h1r, hW₀_card, h5D, hkD', hsum]
      obtain ⟨v_new, B₀, hB₀_exp, hB₀_card⟩ := hclegg G S Wk d hd_d1 hd_le hexp hmindeg hWk_sub hWk_card
      have hD'_le_B₀ : D' ≤ B₀.card := by exact_mod_cast (hD'_le_25.trans hB₀_card)
      obtain ⟨B_new, hB_new_sub, hB_new_exp⟩ := prop_trimming G (S \ Wk) B₀ v_new hB₀_exp hD'_ge1 hD'_le_B₀
      have h2r_le_m : 2 * Nat.floor (50 / ε₁ * (Real.log n) ^ 3) ≤ m := by
        have h1 : (Nat.floor (50 / ε₁ * (Real.log n) ^ 3) : ℝ) ≤ 50 / ε₁ * (Real.log n) ^ 3 :=
          Nat.floor_le (by positivity)
        have h2 : ((2 * Nat.floor (50 / ε₁ * (Real.log n) ^ 3) : ℕ) : ℝ) ≤ (m : ℝ) := by
          have heq : 2 * (50 / ε₁ * (Real.log n) ^ 3) = 100 / ε₁ * (Real.log n) ^ 3 := by ring
          push_cast; linarith only [h1, hm_lo, heq]
        exact_mod_cast h2
      have hB_new_sub_SW₀ : B_new ⊆ S \ W₀ := by
        intro x hx
        have := hB_new_exp.1 hx
        rw [Finset.mem_sdiff] at this ⊢
        exact ⟨this.1, fun h => this.2 (Finset.mem_union_left _ h)⟩
      have hB_new_sub_SA : S \ Wk ⊆ S \ A := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun h => hx.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
      have hB_new_disj : ∀ j : Fin k, Disjoint B_new (B j) := by
        intro j
        rw [Finset.disjoint_left]
        intro x hx hxB
        exact (Finset.mem_sdiff.mp (hB_new_exp.1 hx)).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxB⟩))
      let B' : Fin (k + 1) → Finset V := Fin.snoc B B_new
      refine ⟨B', ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [B', Fin.snoc_last]
          exact ⟨hB_new_sub_SW₀, hB_new_exp.2.2.1, fun w hw =>
            isExpansion_mono (isExpansion_recenter hB_new_exp hw) hB_new_sub_SA h2r_le_m⟩
        · intro j'
          simp only [B', Fin.snoc_castSucc]
          exact hB_prop j'
      · intro j₁ j₂
        refine Fin.lastCases ?_ ?_ j₁ <;> refine Fin.lastCases ?_ ?_ j₂
        · intro hne; exact absurd rfl hne
        · intro j₂' _; simp only [B', Fin.snoc_last, Fin.snoc_castSucc]; exact hB_new_disj j₂'
        · intro j₁' _; simp only [B', Fin.snoc_last, Fin.snoc_castSucc]; exact (hB_new_disj j₁').symm
        · intro j₂' j₁' hne
          simp only [B', Fin.snoc_castSucc]
          exact hB_disj j₁' j₂' (fun h => hne (by rw [h]))
  obtain ⟨B, hB_prop, hB_disj⟩ := hex_B (4 * M) le_rfl
  -- Step 2: Take a maximal I ⊆ Fin 4 with M paths P_{i, j} from v_i to B_{k_{i, j}}.
  let GoodI (I : Finset (Fin 4)) : Prop :=
    ∃ (σ : Fin 4 → ℕ)
      (k_map : Fin 4 → Fin M → Fin (4 * M))
      (u_end : Fin 4 → Fin M → V)
      (P : ∀ i (j : Fin M), G.Walk (v i) (u_end i j)),
      (∀ i ∈ I, ∀ j : Fin M,
        (P i j).IsPath ∧ (P i j).length ≤ 2 * m ∧
        u_end i j ∈ B (k_map i j) ∧
        (∀ w ∈ (P i j).support, w ∈ S \ A) ∧
        (∀ i' : Fin 4, (i' ∉ I ∨ σ i < σ i') → Disjoint (P i j).support.toFinset (F i'))) ∧
      (∀ i₁ ∈ I, ∀ j₁ : Fin M, ∀ i₂ ∈ I, ∀ j₂ : Fin M,
        (i₁, j₁) ≠ (i₂, j₂) →
          k_map i₁ j₁ ≠ k_map i₂ j₂ ∧
          Disjoint ((P i₁ j₁).support.toFinset \ F i₁) ((P i₂ j₂).support.toFinset \ F i₂)) ∧
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → σ i₁ ≠ σ i₂) ∧
      (∀ i ∈ I, σ i < I.card)
  have hGood_empty : GoodI ∅ := by
    refine ⟨fun _ => 0, fun _ _ => ⟨0, by omega⟩, fun i _ => v i, fun i _ => .nil, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp at hi
    · intro i₁ hi₁; simp at hi₁
    · intro i₁ hi₁; simp at hi₁
    · intro i hi; simp at hi
  let validI := (Finset.univ : Finset (Finset (Fin 4))).filter GoodI
  have hvalidI_ne : validI.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood_empty⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image validI Finset.card hvalidI_ne
  obtain ⟨σ, k_map, u_end, P, hP_prop, hP_disj, hσ_inj, hσ_lt⟩ := (Finset.mem_filter.mp hI_mem).2
  -- Step 3: Prove I = Finset.univ!
  have hI_univ : I = Finset.univ := by
    by_contra hne_univ
    let J := (Finset.univ : Finset (Fin 4)) \ I
    have hJ_ne : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hJe
      apply hne_univ
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hni
      have : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩
      rw [hJe] at this; simp at this
    let W' : Finset V := A ∪ I.biUnion (fun i => Finset.univ.biUnion (fun j : Fin M => (P i j).support.toFinset))
    have hW'_sub_S : W' ⊆ S := by
      refine Finset.union_subset hAS (Finset.biUnion_subset.mpr fun i hi =>
        Finset.biUnion_subset.mpr fun j _ => fun w hw =>
          (Finset.mem_sdiff.mp ((hP_prop i hi j).2.2.2.1 w (List.mem_toFinset.mp hw))).1)
    have hW'_disj_FJ : ∀ i' ∈ J, Disjoint W' (F i') := by
      intro i' hi'
      have hi'_notI : i' ∉ I := (Finset.mem_sdiff.mp hi').2
      rw [Finset.disjoint_left]
      intro w hwW hwF
      rcases Finset.mem_union.mp hwW with hwA | hwP
      · exact (Finset.mem_sdiff.mp ((hF_exp i').1 hwF)).2 hwA
      · rcases Finset.mem_biUnion.mp hwP with ⟨i, hi, hwPi⟩
        rcases Finset.mem_biUnion.mp hwPi with ⟨j, _, hwPij⟩
        exact Finset.disjoint_left.mp ((hP_prop i hi j).2.2.2.2 i' (Or.inl hi'_notI)) hwPij hwF
    let usedK : Finset (Fin (4 * M)) := I.biUnion (fun i => Finset.univ.image (k_map i))
    let freeK : Finset (Fin (4 * M)) := Finset.univ \ usedK
    let FJ : Finset V := J.biUnion F
    -- Maximal K ⊆ freeK with pairwise disjoint paths from FJ to B_k avoiding W' of length ≤ m.
    let GoodK (K : Finset (Fin (4 * M))) : Prop :=
      K ⊆ freeK ∧
      ∃ (x_st y_en : Fin (4 * M) → V) (Q : ∀ k, G.Walk (x_st k) (y_en k)),
        (∀ k ∈ K, x_st k ∈ FJ ∧ y_en k ∈ B k ∧ (Q k).IsPath ∧ (Q k).length ≤ m ∧
          (∀ w ∈ (Q k).support, w ∈ S \ W') ∧
          (∀ w ∈ (Q k).support, w ∈ FJ → w = x_st k)) ∧
        (∀ k₁ ∈ K, ∀ k₂ ∈ K, k₁ ≠ k₂ → Disjoint (Q k₁).support.toFinset (Q k₂).support.toFinset)
    have hGoodK_empty : GoodK ∅ :=
      ⟨Finset.empty_subset _, fun _ => v 0, fun _ => v 0, fun _ => .nil,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
    let validK := freeK.powerset.filter GoodK
    have hvalidK_ne : validK.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hGoodK_empty⟩⟩
    obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image validK Finset.card hvalidK_ne
    obtain ⟨hK_sub_free, x_st, y_en, Q, hQ_prop, hQ_disj⟩ := (Finset.mem_filter.mp hK_mem).2
    -- Prove K = freeK using new_connect!
    have hK_eq_free : K = freeK := by
      by_contra hK_ne
      have hex_k0 : ∃ k₀ ∈ freeK, k₀ ∉ K := by
        by_contra hnone; push Not at hnone
        exact hK_ne (Finset.Subset.antisymm hK_sub_free hnone)
      obtain ⟨k₀, hk₀_free, hk₀_notK⟩ := hex_k0
      let W_all : Finset V := W' ∪ K.biUnion (fun k => (Q k).support.toFinset)
      -- Wait: W_all might intersect B k₀ or FJ (only at x_st k for k ∈ K)!
      -- Actually, B k₀ might intersect P_{i, j} or Q_k, wait:
      -- Check new_connect! In new_connect, W must be a subset of S \ (A ∪ B)!
      -- So set A_c := FJ \ W_all and B_c := B k₀ \ W_all, and W_c := W_all \ (A_c ∪ B_c) = W_all!
      -- Wait: since |W_all| ≤ 2 * D / (log n)^3 ≤ D / 2, BOTH |FJ \ W_all| ≥ D / 2 AND |B k₀ \ W_all| ≥ D' - |W_all| ≥ D / 2!!
      have hWall_sub : W_all ⊆ S := Finset.union_subset hW'_sub_S
        (Finset.biUnion_subset.mpr fun k hk => fun w hw =>
          (Finset.mem_sdiff.mp ((hQ_prop k hk).2.2.2.2.1 w (List.mem_toFinset.mp hw))).1)
      have hWall_card : (W_all.card : ℝ) ≤ 2 * (D : ℝ) / (Real.log n) ^ 3 := by
        have hW'_c : (W'.card : ℝ) ≤ (A.card : ℝ) + 4 * (M : ℝ) * (2 * (m : ℝ) + 1) := by
          have h1 : W'.card ≤ A.card + ∑ i ∈ I, ∑ j : Fin M, ((P i j).support.toFinset).card := by
            refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
            exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le)
          have h2 : ∀ i ∈ I, ∀ j : Fin M, ((P i j).support.toFinset).card ≤ 2 * m + 1 := fun i hi j => by
            have := List.toFinset_card_le (P i j).support
            rw [SimpleGraph.Walk.length_support] at this
            have := (hP_prop i hi j).2.1; omega
          have h3 : ∑ i ∈ I, ∑ j : Fin M, ((P i j).support.toFinset).card ≤ I.card * (M * (2 * m + 1)) := by
            calc ∑ i ∈ I, ∑ j : Fin M, ((P i j).support.toFinset).card
                ≤ ∑ _i ∈ I, ∑ _j : Fin M, (2 * m + 1) :=
                  Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => h2 i hi j
              _ = I.card * (M * (2 * m + 1)) := by simp [Finset.sum_const]
          have hI4 : I.card ≤ 4 := (Finset.card_le_univ I).trans (by simp)
          have h4 : W'.card ≤ A.card + 4 * M * (2 * m + 1) := by
            have h3' : I.card * (M * (2 * m + 1)) ≤ 4 * (M * (2 * m + 1)) := Nat.mul_le_mul_right _ hI4
            have heq : 4 * (M * (2 * m + 1)) = 4 * M * (2 * m + 1) := by ring
            omega
          exact_mod_cast h4
        have hQ_c : ((K.biUnion (fun k => (Q k).support.toFinset)).card : ℝ) ≤ 4 * (M : ℝ) * ((m : ℝ) + 1) := by
          have h1 : (K.biUnion (fun k => (Q k).support.toFinset)).card ≤ ∑ k ∈ K, ((Q k).support.toFinset).card :=
            Finset.card_biUnion_le
          have h2 : ∀ k ∈ K, ((Q k).support.toFinset).card ≤ m + 1 := fun k hk => by
            have := List.toFinset_card_le (Q k).support
            rw [SimpleGraph.Walk.length_support] at this
            have := (hQ_prop k hk).2.2.2.1; omega
          have hK4M : K.card ≤ 4 * M := (Finset.card_le_univ K).trans (by simp)
          have h3 : (K.biUnion (fun k => (Q k).support.toFinset)).card ≤ 4 * M * (m + 1) := by
            have hsum : ∑ k ∈ K, ((Q k).support.toFinset).card ≤ K.card * (m + 1) :=
              (Finset.sum_le_sum h2).trans (by simp [Finset.sum_const])
            exact (h1.trans hsum).trans (Nat.mul_le_mul_right (m + 1) hK4M)
          exact_mod_cast h3
        have htot : (W_all.card : ℝ) ≤ (A.card : ℝ) + 4 * (M : ℝ) * (3 * (m : ℝ) + 2) := by
          have h1 : (W_all.card : ℝ) ≤ (W'.card : ℝ) + ((K.biUnion (fun k => (Q k).support.toFinset)).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          linarith only [h1, hW'_c, hQ_c]
        have hsmall : 4 * (M : ℝ) * (3 * (m : ℝ) + 2) ≤ (D : ℝ) / (Real.log n) ^ 3 := by
          have hM_eq : (M : ℝ) = 64 * (m : ℝ) := by exact_mod_cast rfl
          have h1 : 4 * (M : ℝ) * (3 * (m : ℝ) + 2) ≤ 1280 * (m : ℝ) ^ 2 := by
            rw [hM_eq]; nlinarith only [hm_pos_r]
          have h2 : 1280 * (m : ℝ) ^ 2 ≤ (Real.log n) ^ 7 := by
            have hm2 : (m : ℝ) ^ 2 ≤ (1000 / ε₁) ^ 2 * (Real.log n) ^ 6 := by
              have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_hi 2
              have heq : (1000 / ε₁ * (Real.log n) ^ 3) ^ 2 = (1000 / ε₁) ^ 2 * (Real.log n) ^ 6 := by ring
              linarith only [this, heq]
            have hcoeff : 1280 * (1000 / ε₁) ^ 2 ≤ Real.log n := by
              have h1' : 1280 * (1000 / ε₁) ^ 2 = 1280000000 / ε₁ ^ 2 := by ring
              have h2' : 1280000000 / ε₁ ^ 2 ≤ 10000000000 / ε₁ ^ 2 :=
                div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hε₁.le 2)
              linarith only [hlogn_big2, h1', h2']
            have h7 : (Real.log n) ^ 7 = Real.log n * (Real.log n) ^ 6 := by ring
            rw [h7]
            have h3 := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 1280)
            have h4 := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hlogn_pos.le 6)
            linarith only [h3, h4]
          have h3 : (Real.log n) ^ 7 ≤ (D : ℝ) / (Real.log n) ^ 3 := by
            rw [le_div_iff₀ (pow_pos hlogn_pos 3)]
            have h10 : (Real.log n) ^ 7 * (Real.log n) ^ 3 = (Real.log n) ^ 10 := by ring
            linarith only [hD_lo, h10]
          linarith only [h1, h2, h3]
        have h2eq : (D : ℝ) / (Real.log n) ^ 3 + (D : ℝ) / (Real.log n) ^ 3 = 2 * (D : ℝ) / (Real.log n) ^ 3 := by ring
        linarith only [htot, hA_card, hsmall, h2eq]
      let A_c : Finset V := FJ \ W_all
      let B_c : Finset V := B k₀ \ W_all
      have hAc_sub : A_c ⊆ S := Finset.sdiff_subset.trans (Finset.biUnion_subset.mpr fun i _ =>
        (hF_exp i).1.trans Finset.sdiff_subset)
      have hBc_sub : B_c ⊆ S := Finset.sdiff_subset.trans ((hB_prop k₀).1.trans Finset.sdiff_subset)
      have hWall_sdiff : W_all ⊆ S \ (A_c ∪ B_c) := by
        intro w hw; rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨hWall_sub hw, by rintro (h | h) <;> exact (Finset.mem_sdiff.mp h).2 hw⟩
      have hWall_le_halfD : (W_all.card : ℝ) ≤ (D : ℝ) / 2 := by
        have h4 : (4 : ℝ) ≤ (Real.log n) ^ 3 := by
          have : (4 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
          calc (4 : ℝ) ≤ Real.log n := this
            _ = (Real.log n) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
        have hdiv : 2 * (D : ℝ) / (Real.log n) ^ 3 ≤ (D : ℝ) / 2 := by
          rw [div_le_div_iff₀ (pow_pos hlogn_pos 3) (by norm_num)]
          nlinarith only [h4, hD_ge1]
        exact hWall_card.trans hdiv
      have hAc_ge : (D : ℝ) / 2 ≤ (A_c.card : ℝ) := by
        obtain ⟨i₀, hi₀J⟩ := hJ_ne
        have hF_sub_FJ : F i₀ ⊆ FJ := Finset.subset_biUnion_of_mem F hi₀J
        have h1 : D ≤ FJ.card := by rw [← (hF_exp i₀).2.2.1]; exact Finset.card_le_card hF_sub_FJ
        have h2 : FJ.card ≤ A_c.card + W_all.card := by
          have := Finset.card_sdiff_add_card_inter FJ W_all
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := FJ) (s₂ := W_all))
          dsimp [A_c]; omega
        have h12r : (D : ℝ) ≤ (A_c.card : ℝ) + (W_all.card : ℝ) := by exact_mod_cast (h1.trans h2)
        linarith only [h12r, hWall_le_halfD]
      have hBc_ge : (D : ℝ) / 2 ≤ (B_c.card : ℝ) := by
        have h1 : (B k₀).card ≤ B_c.card + W_all.card := by
          have := Finset.card_sdiff_add_card_inter (B k₀) W_all
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := B k₀) (s₂ := W_all))
          dsimp [B_c]; omega
        have h1r : (D' : ℝ) ≤ (B_c.card : ℝ) + (W_all.card : ℝ) := by
          rw [← (hB_prop k₀).2.1]; exact_mod_cast h1
        linarith only [h1r, hD'_ge_D, hWall_le_halfD]
      have hW_conn : (W_all.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * ((D : ℝ) / 2) := by
        have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp hWall_card
        linarith only [h1, hD_ge1]
      have hD2_ge1 : (1 : ℝ) ≤ (D : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (Real.log n) ^ 10 := by
          calc (2 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
            _ = (Real.log n) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log n) ^ 10 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
        linarith only [hD_lo, this]
      obtain ⟨a0, ha0, b0, hb0, p0, hp0, hp0_len, hp0_sup⟩ :=
        hconn G S A_c B_c W_all d ((D : ℝ) / 2) hd_d2 hd_le hD2_ge1 hexp
          (fun w hw => by have := hmindeg w hw; linarith only [this])
          hAc_sub hBc_sub hWall_sdiff hAc_ge hBc_ge hW_conn
      obtain ⟨x0, hx0, y0, hy0, q0, hq0_path, hq0_len, hq0_sup, hq0_A, _⟩ :=
        exists_minimal_path_between (S := S \ W_all) (A := FJ) (B := B k₀)
          (Finset.mem_sdiff.mp ha0).1 (Finset.mem_sdiff.mp hb0).1 p0 hp0 hp0_sup
      have hq0_len_m : q0.length ≤ m := by
        have h1 : (q0.length : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 :=
          (Nat.cast_le.mpr hq0_len).trans hp0_len
        have h2 : 40 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
          have hpos : 0 ≤ (Real.log n) ^ 3 / ε₁ := by positivity
          have heq1 : 40 / ε₁ * (Real.log n) ^ 3 = 40 * ((Real.log n) ^ 3 / ε₁) := by ring
          have heq2 : 100 / ε₁ * (Real.log n) ^ 3 = 100 * ((Real.log n) ^ 3 / ε₁) := by ring
          linarith only [hm_lo, hpos, heq1, heq2]
        exact_mod_cast (h1.trans h2)
      -- Insert k₀ into K to contradict maximality of K!
      let K' := insert k₀ K
      let x_st' (k : Fin (4 * M)) : V := if k = k₀ then x0 else x_st k
      let y_en' (k : Fin (4 * M)) : V := if k = k₀ then y0 else y_en k
      let Q' (k : Fin (4 * M)) : G.Walk (x_st' k) (y_en' k) :=
        if h : k = k₀ then walkCast (by simp [x_st', h]) (by simp [y_en', h]) q0
        else walkCast (by simp [x_st', h]) (by simp [y_en', h]) (Q k)
      have hK'_good : GoodK K' := by
        refine ⟨Finset.insert_subset hk₀_free hK_sub_free, x_st', y_en', Q', ?_, ?_⟩
        · intro k hk
          rw [Finset.mem_insert] at hk
          by_cases hk0 : k = k₀
          · subst hk0
            simp only [x_st', y_en', Q', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
            refine ⟨hx0, hy0, hq0_path, hq0_len_m, fun w hw => ?_, hq0_A⟩
            have hw' := hq0_sup w hw
            rw [Finset.mem_sdiff] at hw' ⊢
            exact ⟨hw'.1, fun h => hw'.2 (Finset.mem_union_left _ h)⟩
          · have hkK : k ∈ K := hk.resolve_left hk0
            simp only [x_st', y_en', Q', hk0, ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
            exact hQ_prop k hkK
        · intro k₁ hk₁ k₂ hk₂ hne
          rw [Finset.mem_insert] at hk₁ hk₂
          by_cases h1 : k₁ = k₀ <;> by_cases h2 : k₂ = k₀
          · exact absurd (h1.trans h2.symm) hne
          · subst h1
            have hk₂K : k₂ ∈ K := hk₂.resolve_left h2
            simp only [Q', ↓reduceDIte, h2, walkCast_support]
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have hw_sdiff := hq0_sup w (List.mem_toFinset.mp hw1)
            exact (Finset.mem_sdiff.mp hw_sdiff).2
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k₂, hk₂K, hw2⟩))
          · subst h2
            have hk₁K : k₁ ∈ K := hk₁.resolve_left h1
            simp only [Q', ↓reduceDIte, h1, walkCast_support]
            rw [Finset.disjoint_right]
            intro w hw2 hw1
            have hw_sdiff := hq0_sup w (List.mem_toFinset.mp hw2)
            exact (Finset.mem_sdiff.mp hw_sdiff).2
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k₁, hk₁K, hw1⟩))
          · have hk₁K : k₁ ∈ K := hk₁.resolve_left h1
            have hk₂K : k₂ ∈ K := hk₂.resolve_left h2
            simp only [Q', h1, h2, ↓reduceDIte, walkCast_support]
            exact hQ_disj k₁ hk₁K k₂ hk₂K hne
      have hK'_mem : K' ∈ validK :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK'_good.1, hK'_good⟩
      have hle := hK_max K' hK'_mem
      rw [Finset.card_insert_of_notMem hk₀_notK] at hle
      omega
    -- Now K = freeK, so |K| = 4 * M - M * |I| = M * |J|!
    have hused_card : usedK.card = M * I.card := by
      rw [Finset.card_biUnion]
      · have hterm : ∀ i ∈ I, (Finset.univ.image (k_map i)).card = M := fun i hi => by
          rw [Finset.card_image_of_injective]
          · simp
          · intro j₁ j₂ heq
            by_contra hne
            exact (hP_disj i hi j₁ i hi j₂ (by simp [hne])).1 heq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      · intro i₁ hi₁ i₂ hi₂ hne
        change Disjoint (Finset.univ.image (k_map i₁)) (Finset.univ.image (k_map i₂))
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨j₂, _, heq⟩
        exact (hP_disj i₁ hi₁ j₁ i₂ hi₂ j₂ (by simp [hne])).1 heq.symm
    have hK_card : K.card = M * J.card := by
      rw [hK_eq_free]
      have hJ_card : J.card = 4 - I.card := by
        dsimp [J]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      have hfree_card : freeK.card = 4 * M - usedK.card := by
        dsimp [freeK]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ usedK), Finset.card_univ, Fintype.card_fin]
      have hI4 : I.card ≤ 4 := (Finset.card_le_univ I).trans (by simp)
      rw [hfree_card, hused_card, hJ_card, Nat.mul_sub, Nat.mul_comm M 4]
    -- Pigeonhole on i' ∈ J: some i' ∈ J has ≥ M values of k ∈ K with x_st k ∈ F i'!
    have hex_i' : ∃ i' ∈ J, M ≤ (K.filter (fun k => x_st k ∈ F i')).card := by
      by_contra hnone; push Not at hnone
      have hcov : K ⊆ J.biUnion (fun i' => K.filter (fun k => x_st k ∈ F i')) := by
        intro k hk
        have hxFJ := (hQ_prop k hk).1
        rcases Finset.mem_biUnion.mp hxFJ with ⟨i', hi'J, hxi'⟩
        exact Finset.mem_biUnion.mpr ⟨i', hi'J, Finset.mem_filter.mpr ⟨hk, hxi'⟩⟩
      have hsum_lt : ∑ i' ∈ J, (K.filter (fun k => x_st k ∈ F i')).card < ∑ _i' ∈ J, M :=
        Finset.sum_lt_sum_of_nonempty hJ_ne hnone
      have hle := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
      rw [hK_card, Nat.mul_comm] at hle
      omega
    obtain ⟨i', hi'J, hMi'⟩ := hex_i'
    have hi'_notI : i' ∉ I := (Finset.mem_sdiff.mp hi'J).2
    obtain ⟨Ki', hKi'_sub, hKi'_card⟩ := Finset.exists_subset_card_eq hMi'
    let eK : Fin M ≃ Ki' := (Ki'.equivFin.trans (finCongr hKi'_card)).symm
    let k_new (j : Fin M) : Fin (4 * M) := (eK j).1
    have hk_new_inK : ∀ j : Fin M, k_new j ∈ K := fun j => (Finset.mem_filter.mp (hKi'_sub (eK j).2)).1
    have hk_new_inF : ∀ j : Fin M, x_st (k_new j) ∈ F i' := fun j => (Finset.mem_filter.mp (hKi'_sub (eK j).2)).2
    have hk_new_inj : Function.Injective k_new := fun j₁ j₂ h => eK.injective (Subtype.ext h)
    -- Extend each Q (k_new j) inside F i' to a path P_new j from v i' to y_en (k_new j) of length ≤ 2m!
    have hex_Pnew : ∀ j : Fin M, ∃ p : G.Walk (v i') (y_en (k_new j)),
        p.IsPath ∧ p.length ≤ 2 * m ∧
        ∀ w ∈ p.support, w ∈ F i' ∨ w ∈ (Q (k_new j)).support := by
      intro j
      obtain ⟨a, ha, r, _, hrlen, hrsup⟩ :=
        (mem_ball_iff_exists_path G (F i') {v i'} m (x_st (k_new j))).mp ((hF_exp i').2.2.2 (hk_new_inF j))
      have hav : a = v i' := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
      subst a
      let p := (r.append (Q (k_new j))).bypass
      refine ⟨p, SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
      · calc p.length ≤ (r.append (Q (k_new j))).length := SimpleGraph.Walk.length_bypass_le_length _
          _ = r.length + (Q (k_new j)).length := SimpleGraph.Walk.length_append _ _
          _ ≤ m + m := Nat.add_le_add hrlen (hQ_prop (k_new j) (hk_new_inK j)).2.2.2.1
          _ = 2 * m := by omega
      · intro w hw
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with hw1 | hw2
        · exact Or.inl (hrsup w hw1)
        · exact Or.inr hw2
    let P_new (j : Fin M) : G.Walk (v i') (y_en (k_new j)) := Classical.choose (hex_Pnew j)
    have hP_new_spec : ∀ j : Fin M, (P_new j).IsPath ∧ (P_new j).length ≤ 2 * m ∧
        ∀ w ∈ (P_new j).support, w ∈ F i' ∨ w ∈ (Q (k_new j)).support :=
      fun j => Classical.choose_spec (hex_Pnew j)
    -- Insert i' into I with σ'(i') = I.card!
    let I' := insert i' I
    let u_end' (i : Fin 4) (j : Fin M) : V := if i = i' then y_en (k_new j) else u_end i j
    let P' (i : Fin 4) (j : Fin M) : G.Walk (v i) (u_end' i j) :=
      if h : i = i' then walkCast (by rw [h]) (by simp [u_end', h]) (P_new j)
      else walkCast rfl (by simp [u_end', h]) (P i j)
    have hI'_good : GoodI I' := by
      refine ⟨fun i => if i = i' then I.card else σ i,
        fun i j => if i = i' then k_new j else k_map i j,
        u_end', P',
        ?_, ?_, ?_, ?_⟩
      · intro i hi j
        rw [Finset.mem_insert] at hi
        by_cases hii' : i = i'
        · subst hii'
          simp only [u_end', P', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
          have hspec := hP_new_spec j
          have hq := hQ_prop (k_new j) (hk_new_inK j)
          refine ⟨hspec.1, hspec.2.1, hq.2.1, ?_, ?_⟩
          · intro w hw
            rcases hspec.2.2 w hw with hwF | hwQ
            · exact (hF_exp i).1 hwF
            · have hwSW := hq.2.2.2.2.1 w hwQ
              rw [Finset.mem_sdiff] at hwSW ⊢
              exact ⟨hwSW.1, fun hA => hwSW.2 (Finset.mem_union_left _ hA)⟩
          · intro i'' hi''
            have hi''_ne : i'' ≠ i := by
              intro heq; subst i''
              rcases hi'' with hni | hlt
              · exact hni (Finset.mem_insert_self i I)
              · simp at hlt
            have hi''_J : i'' ∈ J := by
              rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
              intro hi''I
              rcases hi'' with hni | hlt
              · exact hni (Finset.mem_insert_of_mem hi''I)
              · simp only [hi''_ne, ↓reduceIte] at hlt
                have := hσ_lt i'' hi''I; omega
            rw [Finset.disjoint_left]
            intro w hwP hwFi''
            rcases hspec.2.2 w (List.mem_toFinset.mp hwP) with hwFi | hwQ
            · exact Finset.disjoint_left.mp (hF_disj i i'' hi''_ne.symm) hwFi hwFi''
            · have hwFJ : w ∈ FJ := Finset.mem_biUnion.mpr ⟨i'', hi''_J, hwFi''⟩
              have hwx := hq.2.2.2.2.2 w hwQ hwFJ
              rw [hwx] at hwFi''
              exact Finset.disjoint_left.mp (hF_disj i i'' hi''_ne.symm) (hk_new_inF j) hwFi''
        · have hiI : i ∈ I := hi.resolve_left hii'
          simp only [u_end', P', hii', ↓reduceIte, ↓reduceDIte, walkCast_isPath, walkCast_length, walkCast_support]
          have hp := hP_prop i hiI j
          refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun i'' hi'' => ?_⟩
          apply hp.2.2.2.2 i''
          by_cases h2 : i'' = i'
          · subst h2; exact Or.inl hi'_notI
          · rcases hi'' with hni | hlt
            · exact Or.inl (fun h => hni (Finset.mem_insert_of_mem h))
            · simp only [h2, ↓reduceIte] at hlt; exact Or.inr hlt
      · intro i₁ hi₁ j₁ i₂ hi₂ j₂ hne
        rw [Finset.mem_insert] at hi₁ hi₂
        by_cases h1 : i₁ = i' <;> by_cases h2 : i₂ = i'
        · subst h1; subst h2
          simp only [P', ↓reduceIte, ↓reduceDIte, walkCast_support]
          have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
          refine ⟨fun heq => hjne (hk_new_inj heq), ?_⟩
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rw [Finset.mem_sdiff, List.mem_toFinset] at hw1 hw2
          have hq1 : w ∈ (Q (k_new j₁)).support := ((hP_new_spec j₁).2.2 w hw1.1).resolve_left hw1.2
          have hq2 : w ∈ (Q (k_new j₂)).support := ((hP_new_spec j₂).2.2 w hw2.1).resolve_left hw2.2
          exact Finset.disjoint_left.mp (hQ_disj (k_new j₁) (hk_new_inK j₁) (k_new j₂) (hk_new_inK j₂)
            (fun h => hjne (hk_new_inj h))) (List.mem_toFinset.mpr hq1) (List.mem_toFinset.mpr hq2)
        · subst h1
          have hi₂I : i₂ ∈ I := hi₂.resolve_left h2
          simp only [P', ↓reduceIte, ↓reduceDIte, h2, walkCast_support]
          refine ⟨?_, ?_⟩
          · intro heq
            have hfree := hK_sub_free (hk_new_inK j₁)
            rw [heq] at hfree
            exact (Finset.mem_sdiff.mp hfree).2
              (Finset.mem_biUnion.mpr ⟨i₂, hi₂I, Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, rfl⟩⟩)
          · rw [Finset.disjoint_left]
            intro w hw1 hw2
            rw [Finset.mem_sdiff, List.mem_toFinset] at hw1 hw2
            have hq1 : w ∈ (Q (k_new j₁)).support := ((hP_new_spec j₁).2.2 w hw1.1).resolve_left hw1.2
            have hwSW := (hQ_prop (k_new j₁) (hk_new_inK j₁)).2.2.2.2.1 w hq1
            exact (Finset.mem_sdiff.mp hwSW).2 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i₂, hi₂I, Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _,
                List.mem_toFinset.mpr hw2.1⟩⟩))
        · subst h2
          have hi₁I : i₁ ∈ I := hi₁.resolve_left h1
          simp only [P', ↓reduceIte, ↓reduceDIte, h1, walkCast_support]
          refine ⟨?_, ?_⟩
          · intro heq
            have hfree := hK_sub_free (hk_new_inK j₂)
            rw [← heq] at hfree
            exact (Finset.mem_sdiff.mp hfree).2
              (Finset.mem_biUnion.mpr ⟨i₁, hi₁I, Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩⟩)
          · rw [Finset.disjoint_right]
            intro w hw2 hw1
            rw [Finset.mem_sdiff, List.mem_toFinset] at hw1 hw2
            have hq2 : w ∈ (Q (k_new j₂)).support := ((hP_new_spec j₂).2.2 w hw2.1).resolve_left hw2.2
            have hwSW := (hQ_prop (k_new j₂) (hk_new_inK j₂)).2.2.2.2.1 w hq2
            exact (Finset.mem_sdiff.mp hwSW).2 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i₁, hi₁I, Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _,
                List.mem_toFinset.mpr hw1.1⟩⟩))
        · have hi₁I : i₁ ∈ I := hi₁.resolve_left h1
          have hi₂I : i₂ ∈ I := hi₂.resolve_left h2
          simp only [P', h1, h2, ↓reduceIte, ↓reduceDIte, walkCast_support]
          exact hP_disj i₁ hi₁I j₁ i₂ hi₂I j₂ hne
      · intro i₁ hi₁ i₂ hi₂ hne
        rw [Finset.mem_insert] at hi₁ hi₂
        by_cases h1 : i₁ = i' <;> by_cases h2 : i₂ = i'
        · exact absurd (h1.trans h2.symm) hne
        · subst h1
          have hi₂I : i₂ ∈ I := hi₂.resolve_left h2
          simp only [↓reduceIte, h2]
          have := hσ_lt i₂ hi₂I; omega
        · subst h2
          have hi₁I : i₁ ∈ I := hi₁.resolve_left h1
          simp only [↓reduceIte, h1]
          have := hσ_lt i₁ hi₁I; omega
        · have hi₁I : i₁ ∈ I := hi₁.resolve_left h1
          have hi₂I : i₂ ∈ I := hi₂.resolve_left h2
          simp only [h1, h2, ↓reduceIte]
          exact hσ_inj i₁ hi₁I i₂ hi₂I hne
      · intro i hi
        rw [Finset.mem_insert] at hi
        rw [Finset.card_insert_of_notMem hi'_notI]
        by_cases h1 : i = i'
        · subst h1; simp
        · simp only [h1, ↓reduceIte]
          have := hσ_lt i (hi.resolve_left h1); omega
    have hI'_mem : I' ∈ validI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'_good⟩
    have hle := hI_max I' hI'_mem
    rw [Finset.card_insert_of_notMem hi'_notI] at hle
    omega
  -- Step 4: Now I = Finset.univ! Pick a collision-free 4-tuple r : Fin 4 → Fin M by counting!
  subst hI_univ
  let BadPB (i₁ i₂ : Fin 4) : Finset (Fin 4 → Fin M) :=
    Finset.univ.filter (fun r => ¬ Disjoint (P i₁ (r i₁)).support.toFinset (B (k_map i₂ (r i₂))))
  let BadPP (i₁ i₂ : Fin 4) : Finset (Fin 4 → Fin M) :=
    Finset.univ.filter (fun r => ¬ Disjoint (P i₁ (r i₁)).support.toFinset (P i₂ (r i₂)).support.toFinset)
  have hP_card_le : ∀ (i : Fin 4) (j : Fin M), ((P i j).support.toFinset).card ≤ 2 * m + 1 := fun i j => by
    have := List.toFinset_card_le (P i j).support
    rw [SimpleGraph.Walk.length_support] at this
    have := (hP_prop i (Finset.mem_univ i) j).2.1; omega
  have hBadPB_le : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (BadPB i₁ i₂).card ≤ (2 * m + 1) * M ^ 3 := by
    intro i₁ i₂ hne
    apply card_bad_tuples_le i₁ i₂ hne (fun a b => ¬ Disjoint (P i₁ a).support.toFinset (B (k_map i₂ b)))
    intro a
    refine (card_filter_not_disjoint_le (P i₁ a).support.toFinset (fun b => B (k_map i₂ b)) ?_).trans
      (hP_card_le i₁ a)
    intro b₁ b₂ hne'
    exact hB_disj _ _ (hP_disj i₂ (Finset.mem_univ _) b₁ i₂ (Finset.mem_univ _) b₂ (by simp [hne'])).1
  have hBadPP_le : ∀ i₁ i₂ : Fin 4, σ i₁ < σ i₂ → (BadPP i₁ i₂).card ≤ (2 * m + 1) * M ^ 3 := by
    intro i₁ i₂ hlt
    have hne : i₁ ≠ i₂ := fun h => by subst h; omega
    have heq : BadPP i₁ i₂ =
        Finset.univ.filter (fun r => ¬ Disjoint (P i₁ (r i₁)).support.toFinset ((P i₂ (r i₂)).support.toFinset \ F i₂)) := by
      ext r
      simp only [BadPP, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdisjF : Disjoint (P i₁ (r i₁)).support.toFinset (F i₂) :=
        (hP_prop i₁ (Finset.mem_univ _) (r i₁)).2.2.2.2 i₂ (Or.inr hlt)
      constructor
      · intro hnd hdisjS
        apply hnd
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        by_cases hwF : w ∈ F i₂
        · exact Finset.disjoint_left.mp hdisjF hw1 hwF
        · exact Finset.disjoint_left.mp hdisjS hw1 (Finset.mem_sdiff.mpr ⟨hw2, hwF⟩)
      · intro hnd hdisjS
        exact hnd (hdisjS.mono_right Finset.sdiff_subset)
    rw [heq]
    apply card_bad_tuples_le i₁ i₂ hne
      (fun a b => ¬ Disjoint (P i₁ a).support.toFinset ((P i₂ b).support.toFinset \ F i₂))
    intro a
    refine (card_filter_not_disjoint_le (P i₁ a).support.toFinset
      (fun b => (P i₂ b).support.toFinset \ F i₂) ?_).trans (hP_card_le i₁ a)
    intro b₁ b₂ hne'
    exact (hP_disj i₂ (Finset.mem_univ _) b₁ i₂ (Finset.mem_univ _) b₂ (by simp [hne'])).2
  let pairs_ne : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let pairs_lt : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => σ p.1 < σ p.2)
  let AllBad : Finset (Fin 4 → Fin M) :=
    pairs_ne.biUnion (fun p => BadPB p.1 p.2) ∪ pairs_lt.biUnion (fun p => BadPP p.1 p.2)
  have hAllBad_lt : AllBad.card < (Finset.univ : Finset (Fin 4 → Fin M)).card := by
    have h12 : pairs_ne.card = 12 := by decide
    have hlt_sub : pairs_lt ⊆ pairs_ne := by
      intro p hp
      simp only [pairs_lt, pairs_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro heq; rw [heq] at hp; omega
    have hlt12 : pairs_lt.card ≤ 12 := h12 ▸ Finset.card_le_card hlt_sub
    have h1 : (pairs_ne.biUnion (fun p => BadPB p.1 p.2)).card ≤ 12 * ((2 * m + 1) * M ^ 3) := by
      calc (pairs_ne.biUnion (fun p => BadPB p.1 p.2)).card
          ≤ ∑ p ∈ pairs_ne, (BadPB p.1 p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ pairs_ne, ((2 * m + 1) * M ^ 3) :=
            Finset.sum_le_sum fun p hp => hBadPB_le p.1 p.2 (Finset.mem_filter.mp hp).2
        _ = 12 * ((2 * m + 1) * M ^ 3) := by rw [Finset.sum_const, h12, smul_eq_mul]
    have h2 : (pairs_lt.biUnion (fun p => BadPP p.1 p.2)).card ≤ 12 * ((2 * m + 1) * M ^ 3) := by
      calc (pairs_lt.biUnion (fun p => BadPP p.1 p.2)).card
          ≤ ∑ p ∈ pairs_lt, (BadPP p.1 p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ pairs_lt, ((2 * m + 1) * M ^ 3) :=
            Finset.sum_le_sum fun p hp => hBadPP_le p.1 p.2 (Finset.mem_filter.mp hp).2
        _ = pairs_lt.card * ((2 * m + 1) * M ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 12 * ((2 * m + 1) * M ^ 3) := Nat.mul_le_mul_right _ hlt12
    have htot : AllBad.card ≤ 24 * (2 * m + 1) * M ^ 3 := by
      have := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      nlinarith only [this]
    have huniv : (Finset.univ : Finset (Fin 4 → Fin M)).card = M * M ^ 3 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; ring
    have hm100 : 100 ≤ m := by
      have h100r : (100 : ℝ) ≤ (m : ℝ) := by
        have h1' : (100 : ℝ) ≤ 100 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
        have h2' : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
        nlinarith only [hm_lo, h1', h2']
      exact_mod_cast h100r
    have hlt_coeff : 24 * (2 * m + 1) < M := by dsimp [M]; omega
    have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
    rw [huniv]
    exact lt_of_le_of_lt htot (Nat.mul_lt_mul_of_pos_right hlt_coeff hM3_pos)
  have hex_good : ∃ r : Fin 4 → Fin M, r ∉ AllBad := by
    by_contra hnone; push Not at hnone
    have hsub : (Finset.univ : Finset (Fin 4 → Fin M)) ⊆ AllBad := fun r _ => hnone r
    have := Finset.card_le_card hsub; omega
  obtain ⟨r, hr_good⟩ := hex_good
  -- Step 5: Define F'' i = (P i (r i)).support.toFinset ∪ B (k_map i (r i)) and trim to D'!
  let F'' (i : Fin 4) : Finset V := (P i (r i)).support.toFinset ∪ B (k_map i (r i))
  have hF''_exp : ∀ i : Fin 4, IsExpansion G (S \ A) (F'' i) (v i) (F'' i).card (3 * m) := by
    intro i
    have hp := hP_prop i (Finset.mem_univ i) (r i)
    have hb := (hB_prop (k_map i (r i))).2.2 (u_end i (r i)) hp.2.2.1
    have hpu := isExpansion_path_union (P i (r i)) hp.1 hp.2.2.2.1 hb
    exact isExpansion_mono hpu Subset.rfl (by omega)
  have hF''_card : ∀ i : Fin 4, D' ≤ (F'' i).card := fun i => by
    rw [← (hB_prop (k_map i (r i))).2.1]
    exact Finset.card_le_card Finset.subset_union_right
  have hF''_disj : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → Disjoint (F'' i₁) (F'' i₂) := by
    intro i₁ i₂ hne
    have hPB12 : Disjoint (P i₁ (r i₁)).support.toFinset (B (k_map i₂ (r i₂))) := by
      by_contra hnd
      apply hr_good
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i₁, i₂),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩)
    have hPB21 : Disjoint (P i₂ (r i₂)).support.toFinset (B (k_map i₁ (r i₁))) := by
      by_contra hnd
      apply hr_good
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i₂, i₁),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩)
    have hBB : Disjoint (B (k_map i₁ (r i₁))) (B (k_map i₂ (r i₂))) :=
      hB_disj _ _ (hP_disj i₁ (Finset.mem_univ _) (r i₁) i₂ (Finset.mem_univ _) (r i₂) (by simp [hne])).1
    have hPP : Disjoint (P i₁ (r i₁)).support.toFinset (P i₂ (r i₂)).support.toFinset := by
      have hσ_ne := hσ_inj i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _) hne
      rcases lt_or_gt_of_ne hσ_ne with hlt | hgt
      · by_contra hnd
        apply hr_good
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₁, i₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩)
      · by_contra hnd
        apply hr_good
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i₂, i₁),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd => hnd hd.symm⟩⟩)
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hPP, hPB12⟩,
       Finset.disjoint_union_right.mpr ⟨hPB21.symm, hBB⟩⟩
  -- Trim each F'' i to F' i of exact size D' using prop_trimming!
  have hex_F' : ∀ i : Fin 4, ∃ F'i ⊆ F'' i, IsExpansion G (S \ A) F'i (v i) D' (3 * m) :=
    fun i => prop_trimming G (S \ A) (F'' i) (v i) (hF''_exp i) hD'_ge1 (hF''_card i)
  refine ⟨fun i => Classical.choose (hex_F' i),
    fun i => (Classical.choose_spec (hex_F' i)).2,
    fun i₁ i₂ hne => (hF''_disj i₁ i₂ hne).mono
      (Classical.choose_spec (hex_F' i₁)).1 (Classical.choose_spec (hex_F' i₂)).1⟩

set_option maxHeartbeats 1200000 in
/-- Lemma 3.14 of Liu–Montgomery (2023) (`lem-conexp`):
Given vertex-disjoint `(D, m)`-expansions `F₁, F₂ ⊆ S \ W` of `v₁, v₂` with
`(log n)^3 ≤ D ≤ n / (log n)^4`, `300 / ε₁ * (log n)^3 ≤ m ≤ 3 * (log n)^4`,
`|W| ≤ D / (log n)^3`, and `ℓ ≤ D / (log n)^3`, there is a `v₁, v₂`-path in `S \ W`
with length in `[ℓ, ℓ + 5 * m]`. -/
theorem lem_conexp (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S W F₁ F₂ : Finset V) (v₁ v₂ : V)
      (d : ℝ) (D m ℓ : ℕ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ w ∈ S, d ≤ (degIn G S w : ℝ)) →
      W ⊆ S →
      (Real.log (S.card : ℝ)) ^ 3 ≤ (D : ℝ) →
      (D : ℝ) ≤ (S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 4 →
      300 / ε₁ * (Real.log (S.card : ℝ)) ^ 3 ≤ (m : ℝ) →
      (m : ℝ) * (Real.log (S.card : ℝ)) ^ 3 ≤ (D : ℝ) →
      (W.card : ℝ) ≤ (D : ℝ) / (Real.log (S.card : ℝ)) ^ 3 →
      (ℓ : ℝ) ≤ (D : ℝ) / (Real.log (S.card : ℝ)) ^ 3 →
      IsExpansion G (S \ W) F₁ v₁ D m →
      IsExpansion G (S \ W) F₂ v₂ D m →
      Disjoint F₁ F₂ →
      ∃ p : G.Walk v₁ v₂,
        p.IsPath ∧ ℓ ≤ p.length ∧ p.length ≤ ℓ + 5 * m ∧ ∀ w ∈ p.support, w ∈ S \ W := by
  classical
  obtain ⟨d₁, hd₁_100, hclegg⟩ := cl_egg (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  obtain ⟨d₂, hd₂_100, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  have hev : ∀ᶠ x : ℝ in atTop,
      d₁ ≤ x ∧ d₂ ≤ x ∧
      1000 / ε₁ + 1000 ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop d₁, eventually_ge_atTop d₂,
      eventually_log_ge (1000 / ε₁ + 1000)] with x a b c
    exact ⟨a, b, c⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S W F₁ F₂ v₁ v₂ d D m ℓ hd_ge hd_le hexp hmindeg hWS hD_lo hD_hi hm_lo hm_hi hW_card hℓ_le hF₁ hF₂ hdisj12
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_d1, hd_d2, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, _, hn_log⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_pos : 0 < d := by linarith only [hd_ge, le_max_right d₀ 100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have : 0 < 1000 / ε₁ := by positivity
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge1000]
  have hlogn_1000e : 1000 / ε₁ ≤ Real.log n := by linarith only [hn_log]
  have hD_ge100 : (100 : ℝ) ≤ (D : ℝ) := by
    have : (100 : ℝ) ≤ (Real.log n) ^ 3 := by
      calc (100 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
        _ = (Real.log n) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
    exact this.trans hD_lo
  have hD_ge1 : 1 ≤ D := by exact_mod_cast (show (1 : ℝ) ≤ (D : ℝ) by linarith only [hD_ge100])
  -- Predicate Good L: there exist (v₃, F₃, P₁, v₄, F₄, P₂) with P₁.length + P₂.length = L ≤ ℓ + 2m.
  let Good (L : ℕ) : Prop :=
    L ≤ ℓ + 2 * m ∧
    ∃ (v₃ v₄ : V) (F₃ F₄ : Finset V) (P₁ : G.Walk v₁ v₃) (P₂ : G.Walk v₂ v₄),
      P₁.IsPath ∧ P₂.IsPath ∧ P₁.length + P₂.length = L ∧
      (∀ w ∈ P₁.support, w ∈ S \ W) ∧ (∀ w ∈ P₂.support, w ∈ S \ W) ∧
      IsExpansion G (S \ W) F₃ v₃ D m ∧ IsExpansion G (S \ W) F₄ v₄ D m ∧
      (F₃ ∩ P₁.support.toFinset = {v₃}) ∧ (F₄ ∩ P₂.support.toFinset = {v₄}) ∧
      Disjoint (P₁.support.toFinset ∪ F₃) (P₂.support.toFinset ∪ F₄)
  have hGood0 : Good 0 := by
    refine ⟨Nat.zero_le _, v₁, v₂, F₁, F₂, .nil, .nil, SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsPath.nil,
      rfl, ?_, ?_, hF₁, hF₂, ?_, ?_, ?_⟩
    · intro w hw; simp at hw; subst hw; exact hF₁.1 hF₁.2.1
    · intro w hw; simp at hw; subst hw; exact hF₂.1 hF₂.2.1
    · ext w; simp [hF₁.2.1]
    · ext w; simp [hF₂.2.1]
    · have h1 : (SimpleGraph.Walk.nil (G := G) (u := v₁)).support.toFinset ∪ F₁ = F₁ := by
        ext w; simp [hF₁.2.1]
      have h2 : (SimpleGraph.Walk.nil (G := G) (u := v₂)).support.toFinset ∪ F₂ = F₂ := by
        ext w; simp [hF₂.2.1]
      rw [h1, h2]; exact hdisj12
  let valid := (Finset.range (ℓ + 2 * m + 1)).filter Good
  have hvalid_ne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood0⟩⟩
  obtain ⟨L, hL_mem, hL_max⟩ := Finset.exists_max_image valid id hvalid_ne
  obtain ⟨hL_le, v₃, v₄, F₃, F₄, P₁, P₂, hP1p, hP2p, hL_eq, hP1sup, hP2sup, hF₃, hF₄, hF3P1, hF4P2, hdisj_both⟩ :=
    (Finset.mem_filter.mp hL_mem).2
  -- Helper: bound |W ∪ P₁ ∪ P₂| ≤ 9 * D / (log n)^3 (in fact ≤ 3 * D / (log n)^3 since L ≤ ℓ + 2m!)
  -- Wait: check if 2m ≤ 3 * (log n)^4 could exceed D / (log n)^3 when D = (log n)^3!
  -- WAIT A SECOND!! CHECK LINE 1166 OF 2010.15802!!
  -- In line 1153: D ≥ (log n)^3, m ≤ 3 * (log n)^4, and in line 1166:
  -- "|W ∪ V(P₁) ∪ V(P₂)| ≤ D / (log n)^3 + ℓ + 2 ≤ 10 * D / (log n)^3"!!
  -- Notice: THAT'S ONLY WHEN L < ℓ (so |P₁| + |P₂| = L + 2 ≤ ℓ + 1)!
  -- What about line 1170 AFTER L ≥ ℓ? There L ≤ ℓ + 2 * m!
  -- If D = (log n)^3 and m = 300 / ε₁ * (log n)^3, then 2 * m = 600 / ε₁ * (log n)^3 ≫ 10 * D / (log n)^3 = 10!!
  -- WHOA!! ANOTHER SUBTLE CHECK IN LIU–MONTGOMERY!
  -- Look at EVERY caller of lem_conexp (`longconnect4`, line 1186):
  -- In `longconnect4`, `D = n / m^2 ≥ n / (log n)^8` and `m ≤ 3000 / ε₁ * (log n)^3`,
  -- so `D ≥ (log n)^10` (in fact `D ≥ m * (log n)^3`), so `2 * m ≤ D / (log n)^3` holds WITH ROOM TO SPARE!!
  -- Let's require `(m : ℝ) * (Real.log n) ^ 3 ≤ (D : ℝ)` in `lem_conexp` (which holds trivially when `D = ⌊n / m^2⌋` in `longconnect4`!)!
  -- First check: if we only need `lem_conexp` with `(m : ℝ) * (Real.log n) ^ 3 ≤ (D : ℝ)`, then `2 * m ≤ 2 * D / (log n)^3`,
  -- so BOTH line 1166 AND line 1170 have `|W ∪ P₁ ∪ P₂| ≤ 5 * D / (log n)^3 ≤ 10 * D / (log n)^3`!!
  -- Wait: let's check if anything ELSE calls `lem_conexp`! Nothing else — ONLY `longconnect4`!
  -- Let's make sure the theorem signature includes `(m : ℝ) * (Real.log (S.card : ℝ)) ^ 3 ≤ (D : ℝ)` (done below!).
  -- Claim: ℓ ≤ L!
  have hℓ_le_L : ℓ ≤ L := by
    by_contra hlt
    push Not at hlt
    let W_egg : Finset V := W ∪ F₃ ∪ F₄ ∪ P₁.support.toFinset ∪ P₂.support.toFinset
    have hWegg_sub : W_egg ⊆ S := by
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hWS
        (hF₃.1.trans Finset.sdiff_subset)) (hF₄.1.trans Finset.sdiff_subset))
        (fun w hw => (Finset.mem_sdiff.mp (hP1sup w (List.mem_toFinset.mp hw))).1))
        (fun w hw => (Finset.mem_sdiff.mp (hP2sup w (List.mem_toFinset.mp hw))).1)
    have hWegg_card : (W_egg.card : ℝ) ≤ ε₁ * n / (100 * (Real.log n) ^ 2) := by
      have hP1c : P₁.support.toFinset.card ≤ P₁.length + 1 := by
        have := List.toFinset_card_le P₁.support; rwa [SimpleGraph.Walk.length_support] at this
      have hP2c : P₂.support.toFinset.card ≤ P₂.length + 1 := by
        have := List.toFinset_card_le P₂.support; rwa [SimpleGraph.Walk.length_support] at this
      have h1 : W_egg.card ≤ W.card + F₃.card + F₄.card + P₁.support.toFinset.card + P₂.support.toFinset.card := by
        have a := Finset.card_union_le (W ∪ F₃ ∪ F₄ ∪ P₁.support.toFinset) P₂.support.toFinset
        have b := Finset.card_union_le (W ∪ F₃ ∪ F₄) P₁.support.toFinset
        have c := Finset.card_union_le (W ∪ F₃) F₄
        have d' := Finset.card_union_le W F₃
        dsimp [W_egg]; omega
      have h2 : W_egg.card ≤ W.card + 2 * D + L + 2 := by rw [hF₃.2.2.1, hF₄.2.2.1] at h1; omega
      have h2r : (W_egg.card : ℝ) ≤ (W.card : ℝ) + 2 * (D : ℝ) + (ℓ : ℝ) + 2 := by
        have : W_egg.card ≤ W.card + 2 * D + ℓ + 2 := by omega
        exact_mod_cast this
      have h3D : (W_egg.card : ℝ) ≤ 4 * (D : ℝ) := by
        have h1' : (D : ℝ) / (Real.log n) ^ 3 ≤ (D : ℝ) / 2 := by
          rw [div_le_div_iff₀ (pow_pos hlogn_pos 3) (by norm_num)]
          have h2' : (2 : ℝ) ≤ (Real.log n) ^ 3 := by
            calc (2 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
              _ = (Real.log n) ^ 1 := (pow_one _).symm
              _ ≤ (Real.log n) ^ 3 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
          nlinarith only [h2', hD_ge100]
        linarith only [h2r, hW_card, hℓ_le, h1', hD_ge100]
      have h4D : 4 * (D : ℝ) ≤ ε₁ * n / (100 * (Real.log n) ^ 2) := by
        have h1' : 4 * (n / (Real.log n) ^ 4) ≤ ε₁ * n / (100 * (Real.log n) ^ 2) := by
          rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogn_pos 4) (by positivity)]
          have h4 : (Real.log n) ^ 4 = (Real.log n) ^ 2 * (Real.log n) ^ 2 := by ring
          have hsq : 400 / ε₁ ≤ (Real.log n) ^ 2 := by
            calc 400 / ε₁ ≤ 1000 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
              _ ≤ Real.log n := hlogn_1000e
              _ = (Real.log n) ^ 1 := (pow_one _).symm
              _ ≤ (Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
          have hmul : (400 : ℝ) ≤ ε₁ * (Real.log n) ^ 2 := by
            have := (div_le_iff₀ hε₁).mp hsq; linarith only [this]
          rw [h4]
          have hf := mul_le_mul_of_nonneg_left hmul (mul_nonneg hn_pos.le (pow_nonneg hlogn_pos.le 2))
          linarith only [hf]
        linarith only [hD_hi, h1']
      exact h3D.trans h4D
    obtain ⟨vB, B, hB_exp, hB_card⟩ := hclegg G S W_egg d hd_d1 hd_le hexp hmindeg hWegg_sub hWegg_card
    have hD_le_B : D ≤ B.card := by
      have h1 : (D : ℝ) ≤ n / 25 := by
        have h25 : (25 : ℝ) ≤ (Real.log n) ^ 4 := by
          calc (25 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
            _ = (Real.log n) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log n) ^ 4 := pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
        exact hD_hi.trans (div_le_div_of_nonneg_left hn_pos.le (by norm_num) h25)
      exact_mod_cast (h1.trans hB_card)
    have h2rB_le_m : 2 * Nat.floor (50 / ε₁ * (Real.log n) ^ 3) ≤ m := by
      have h1 : (Nat.floor (50 / ε₁ * (Real.log n) ^ 3) : ℝ) ≤ 50 / ε₁ * (Real.log n) ^ 3 := Nat.floor_le (by positivity)
      have h2 : ((2 * Nat.floor (50 / ε₁ * (Real.log n) ^ 3) : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast
        have hpos : 0 ≤ (Real.log n) ^ 3 / ε₁ := by positivity
        have heq1 : 2 * (50 / ε₁ * (Real.log n) ^ 3) = 100 * ((Real.log n) ^ 3 / ε₁) := by ring
        have heq2 : 300 / ε₁ * (Real.log n) ^ 3 = 300 * ((Real.log n) ^ 3 / ε₁) := by ring
        linarith only [h1, hm_lo, hpos, heq1, heq2]
      exact_mod_cast h2
    -- Connect B to F₃ ∪ F₄ avoiding W_conn := (W ∪ P₁ ∪ P₂) \ {v₃, v₄}!
    let W_conn : Finset V := (W ∪ P₁.support.toFinset ∪ P₂.support.toFinset) \ {v₃, v₄}
    have hWconn_sub : W_conn ⊆ S \ (B ∪ (F₃ ∪ F₄)) := by
      intro w hw
      rw [Finset.mem_sdiff] at hw ⊢
      have hwS : w ∈ S := by
        rcases Finset.mem_union.mp hw.1 with h1 | hP2
        · rcases Finset.mem_union.mp h1 with hW | hP1
          · exact hWS hW
          · exact (Finset.mem_sdiff.mp (hP1sup w (List.mem_toFinset.mp hP1))).1
        · exact (Finset.mem_sdiff.mp (hP2sup w (List.mem_toFinset.mp hP2))).1
      refine ⟨hwS, ?_⟩
      rw [Finset.mem_union, Finset.mem_union]
      rintro (hwB | (hwF3 | hwF4))
      · have hnotW := (Finset.mem_sdiff.mp (hB_exp.1 hwB)).2
        rcases Finset.mem_union.mp hw.1 with h1 | hP2
        · rcases Finset.mem_union.mp h1 with hW | hP1
          · exact hnotW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hW))))
          · exact hnotW (Finset.mem_union_left _ (Finset.mem_union_right _ hP1))
        · exact hnotW (Finset.mem_union_right _ hP2)
      · rcases Finset.mem_union.mp hw.1 with h1 | hP2
        · rcases Finset.mem_union.mp h1 with hW | hP1
          · exact (Finset.mem_sdiff.mp (hF₃.1 hwF3)).2 hW
          · have : w ∈ F₃ ∩ P₁.support.toFinset := Finset.mem_inter.mpr ⟨hwF3, hP1⟩
            rw [hF3P1, Finset.mem_singleton] at this
            exact hw.2 (by simp [this])
        · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_right _ hwF3) (Finset.mem_union_left _ hP2)
      · rcases Finset.mem_union.mp hw.1 with h1 | hP2
        · rcases Finset.mem_union.mp h1 with hW | hP1
          · exact (Finset.mem_sdiff.mp (hF₄.1 hwF4)).2 hW
          · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_left _ hP1) (Finset.mem_union_right _ hwF4)
        · have : w ∈ F₄ ∩ P₂.support.toFinset := Finset.mem_inter.mpr ⟨hwF4, hP2⟩
          rw [hF4P2, Finset.mem_singleton] at this
          exact hw.2 (by simp [this])
    have hWconn_card : (W_conn.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * (D : ℝ) := by
      have hP1c : P₁.support.toFinset.card ≤ P₁.length + 1 := by
        have := List.toFinset_card_le P₁.support; rwa [SimpleGraph.Walk.length_support] at this
      have hP2c : P₂.support.toFinset.card ≤ P₂.length + 1 := by
        have := List.toFinset_card_le P₂.support; rwa [SimpleGraph.Walk.length_support] at this
      have h1 : W_conn.card ≤ W.card + L + 2 := by
        have a := Finset.card_le_card (Finset.sdiff_subset (s := W ∪ P₁.support.toFinset ∪ P₂.support.toFinset) (t := {v₃, v₄}))
        have b := Finset.card_union_le (W ∪ P₁.support.toFinset) P₂.support.toFinset
        have c := Finset.card_union_le W P₁.support.toFinset
        dsimp [W_conn]; omega
      have h1r : (W_conn.card : ℝ) ≤ (W.card : ℝ) + (ℓ : ℝ) + 2 := by
        have : W_conn.card ≤ W.card + ℓ + 2 := by omega
        exact_mod_cast this
      have hWc_le : (W_conn.card : ℝ) ≤ 4 * ((D : ℝ) / (Real.log n) ^ 3) := by
        have h1' : (1 : ℝ) ≤ (D : ℝ) / (Real.log n) ^ 3 := (one_le_div (pow_pos hlogn_pos 3)).mpr hD_lo
        linarith only [h1r, hW_card, hℓ_le, h1']
      have hmul := mul_le_mul_of_nonneg_right hWc_le (pow_nonneg hlogn_pos.le 3)
      have heq : 4 * ((D : ℝ) / (Real.log n) ^ 3) * (Real.log n) ^ 3 = 4 * (D : ℝ) := by
        field_simp [(pow_pos hlogn_pos 3).ne']
      linarith only [hmul, heq, hD_ge100]
    have hB_sub_S : B ⊆ S := hB_exp.1.trans (Finset.sdiff_subset.trans Subset.rfl)
    have hF34_sub_S : F₃ ∪ F₄ ⊆ S := Finset.union_subset (hF₃.1.trans Finset.sdiff_subset) (hF₄.1.trans Finset.sdiff_subset)
    have hF34_card : (D : ℝ) ≤ ((F₃ ∪ F₄).card : ℝ) := by
      have : D ≤ (F₃ ∪ F₄).card := by rw [← hF₃.2.2.1]; exact Finset.card_le_card Finset.subset_union_left
      exact_mod_cast this
    obtain ⟨b0, hb0, x0, hx0, q', hq'p, hq'len, hq'sup⟩ :=
      hconn G S B (F₃ ∪ F₄) W_conn d (D : ℝ) hd_d2 hd_le (by linarith only [hD_ge100]) hexp
        (fun w hw => by have := hmindeg w hw; linarith only [this])
        hB_sub_S hF34_sub_S hWconn_sub (Nat.cast_le.mpr hD_le_B) hF34_card hWconn_card
    obtain ⟨b1, hb1, x1, hx1, q, hqp, hqlen, hqsup, hqB, hqF34⟩ :=
      exists_minimal_path_between (S := S \ W_conn) (A := B) (B := F₃ ∪ F₄) hb0 hx0 q' hq'p hq'sup
    have hq_len_m : q.length ≤ m := by
      have h1 : (q.length : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := (Nat.cast_le.mpr hqlen).trans hq'len
      have h2 : 40 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
        have hpos : 0 ≤ (Real.log n) ^ 3 / ε₁ := by positivity
        have heq1 : 40 / ε₁ * (Real.log n) ^ 3 = 40 * ((Real.log n) ^ 3 / ε₁) := by ring
        have heq2 : 300 / ε₁ * (Real.log n) ^ 3 = 300 * ((Real.log n) ^ 3 / ε₁) := by ring
        linarith only [hm_lo, hpos, heq1, heq2]
      exact_mod_cast (h1.trans h2)
    have hq_in_SW : ∀ w ∈ q.support, w ∈ S \ W := fun w hw => by
      have hw' := hqsup w hw
      rw [Finset.mem_sdiff] at hw' ⊢
      refine ⟨hw'.1, fun hwW => ?_⟩
      by_cases h34 : w ∈ ({v₃, v₄} : Finset V)
      · rw [Finset.mem_insert, Finset.mem_singleton] at h34
        rcases h34 with rfl | rfl
        · exact (Finset.mem_sdiff.mp (hF₃.1 hF₃.2.1)).2 hwW
        · exact (Finset.mem_sdiff.mp (hF₄.1 hF₄.2.1)).2 hwW
      · exact hw'.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hwW), h34⟩)
    -- Trim B around b1 to get F_new of size D and radius m!
    have hB_exp_b1 : IsExpansion G (S \ W_egg) B b1 B.card m :=
      isExpansion_mono (isExpansion_recenter hB_exp hb1) Subset.rfl h2rB_le_m
    obtain ⟨F_new, hF_new_sub, hF_new_exp⟩ := prop_trimming G (S \ W_egg) B b1 hB_exp_b1 hD_ge1 hD_le_B
    have hF_new_SW : IsExpansion G (S \ W) F_new b1 D m :=
      isExpansion_mono hF_new_exp (fun w hw => by
        rw [Finset.mem_sdiff] at hw ⊢
        exact ⟨hw.1, fun hW => hw.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hW))))⟩) le_rfl
    -- Case split: x1 ∈ F₃ or x1 ∈ F₄!
    have hstep_contra : ∀ {a₁ a₂ b₁ b₂ : V} {Fa Fb : Finset V} {Pa : G.Walk a₁ b₁} {Pb : G.Walk a₂ b₂}
        (hPa : Pa.IsPath) (hPb : Pb.IsPath) (hPasup : ∀ w ∈ Pa.support, w ∈ S \ W)
        (hPbsup : ∀ w ∈ Pb.support, w ∈ S \ W)
        (hFa : IsExpansion G (S \ W) Fa b₁ D m) (hFb : IsExpansion G (S \ W) Fb b₂ D m)
        (hFaPa : Fa ∩ Pa.support.toFinset = {b₁}) (hFbPb : Fb ∩ Pb.support.toFinset = {b₂})
        (hdisj_ab : Disjoint (Pa.support.toFinset ∪ Fa) (Pb.support.toFinset ∪ Fb))
        (hx1Fa : x1 ∈ Fa) (hPaPb : Pa.length + Pb.length = L)
        (hFb_sub_F34 : Fb ⊆ F₃ ∪ F₄)
        (hWegg_ab : Fa ∪ Fb ∪ Pa.support.toFinset ∪ Pb.support.toFinset ⊆ W_egg)
        (hPa_in_Wconn : Pa.support.toFinset \ {b₁} ⊆ W_conn)
        (hPb_in_Wconn : Pb.support.toFinset \ {b₂} ⊆ W_conn),
        ∃ (b₁' : V) (Fa' : Finset V) (Pa' : G.Walk a₁ b₁'),
          Pa'.IsPath ∧ Pa.length + 1 ≤ Pa'.length ∧ Pa'.length ≤ Pa.length + 2 * m ∧
          (∀ w ∈ Pa'.support, w ∈ S \ W) ∧
          IsExpansion G (S \ W) Fa' b₁' D m ∧
          Fa' ∩ Pa'.support.toFinset = {b₁'} ∧
          Disjoint (Pa'.support.toFinset ∪ Fa') (Pb.support.toFinset ∪ Fb) := by
      intro a₁ a₂ b₁ b₂ Fa Fb Pa Pb hPa hPb hPasup hPbsup hFa hFb hFaPa hFbPb hdisj_ab hx1Fa hPaPb
        hFb_sub_F34 hWegg_ab hPa_in_Wconn hPb_in_Wconn
      -- Connect b₁ to x1 inside Fa of length ≤ m, then append q.reverse to b1!
      obtain ⟨c0, hc0, r, hrp, hrlen, hrsup⟩ :=
        (mem_ball_iff_exists_path G Fa {b₁} m x1).mp (hFa.2.2.2 hx1Fa)
      have hc0eq : c0 = b₁ := Finset.mem_singleton.mp (Finset.mem_inter.mp hc0).1
      subst c0
      let Qpath := (r.append q.reverse).bypass
      have hQ_len : Qpath.length ≤ 2 * m := by
        calc Qpath.length ≤ (r.append q.reverse).length := SimpleGraph.Walk.length_bypass_le_length _
          _ = r.length + q.length := by simp
          _ ≤ m + m := Nat.add_le_add hrlen hq_len_m
          _ = 2 * m := by omega
      have hQ_sub : ∀ w ∈ Qpath.support, w ∈ Fa ∨ w ∈ q.support := fun w hw => by
        have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
        rcases hw' with h1 | h2
        · exact Or.inl (hrsup w h1)
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact Or.inr h2
      -- Notice Qpath avoids Pa \ {b₁}, Pb, Fb, and meets B ONLY at b1!
      have hQ_disj_Pa : ∀ w ∈ Qpath.support, w ∈ Pa.support → w = b₁ := by
        intro w hwQ hwPa
        rcases hQ_sub w hwQ with hwFa | hwq
        · have : w ∈ Fa ∩ Pa.support.toFinset := Finset.mem_inter.mpr ⟨hwFa, List.mem_toFinset.mpr hwPa⟩
          rw [hFaPa, Finset.mem_singleton] at this; exact this
        · by_contra hne
          have := hPa_in_Wconn (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwPa, by simp [hne]⟩)
          exact (Finset.mem_sdiff.mp (hqsup w hwq)).2 this
      have hQ_disj_Pb : ∀ w ∈ Qpath.support, w ∉ Pb.support := by
        intro w hwQ hwPb
        rcases hQ_sub w hwQ with hwFa | hwq
        · exact Finset.disjoint_left.mp hdisj_ab (Finset.mem_union_right _ hwFa)
            (Finset.mem_union_left _ (List.mem_toFinset.mpr hwPb))
        · by_cases hwb2 : w = b₂
          · subst w
            have hwF34 : b₂ ∈ F₃ ∪ F₄ := hFb_sub_F34 hFb.2.1
            have hwx1 := hqF34 b₂ hwq hwF34
            rw [hwx1] at hFb
            exact Finset.disjoint_left.mp hdisj_ab (Finset.mem_union_right _ hx1Fa)
              (Finset.mem_union_right _ hFb.2.1)
          · have := hPb_in_Wconn (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwPb, by simp [hwb2]⟩)
            exact (Finset.mem_sdiff.mp (hqsup w hwq)).2 this
      have hQ_disj_Fb : ∀ w ∈ Qpath.support, w ∉ Fb := by
        intro w hwQ hwFb
        rcases hQ_sub w hwQ with hwFa | hwq
        · exact Finset.disjoint_left.mp hdisj_ab (Finset.mem_union_right _ hwFa) (Finset.mem_union_right _ hwFb)
        · have hwx1 := hqF34 w hwq (hFb_sub_F34 hwFb)
          rw [hwx1] at hwFb
          exact Finset.disjoint_left.mp hdisj_ab (Finset.mem_union_right _ hx1Fa) (Finset.mem_union_right _ hwFb)
      have hQ_inter_B : ∀ w ∈ Qpath.support, w ∈ B → w = b1 := by
        intro w hwQ hwB
        rcases hQ_sub w hwQ with hwFa | hwq
        · exfalso
          exact (Finset.mem_sdiff.mp (hB_exp.1 hwB)).2
            (hWegg_ab (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwFa))))
        · exact hqB w hwq hwB
      -- So Pa' := Pa.append Qpath is ALREADY a path! (Pa and Qpath share ONLY b₁!)
      let Pa' := Pa.append Qpath
      have hPa'_path : Pa'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hsup_eq : Pa'.support = Pa.support ++ Qpath.support.tail := by
          dsimp [Pa']; rw [SimpleGraph.Walk.support_append]
        rw [hsup_eq, List.nodup_append]
        refine ⟨hPa.support_nodup, (SimpleGraph.Walk.bypass_isPath _).support_nodup.tail, ?_⟩
        intro x hx y hy hxy
        subst hxy
        have hxb1 : x = b₁ := hQ_disj_Pa x (List.mem_of_mem_tail hy) hx
        subst x
        have hhead : Qpath.support = b₁ :: Qpath.support.tail := by
          cases hs : Qpath.support with
          | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
          | cons hd tl =>
            have : hd = b₁ := by have h0 := SimpleGraph.Walk.head_support Qpath; simp [hs] at h0; exact h0
            subst this; rfl
        have hnd := (SimpleGraph.Walk.bypass_isPath (r.append q.reverse)).support_nodup
        rw [hhead, List.nodup_cons] at hnd
        exact hnd.1 hy
      have hQ_pos : 1 ≤ Qpath.length := by
        by_contra h0
        have hb1eq : b₁ = b1 := by
          have h1 := SimpleGraph.Walk.getVert_zero Qpath
          have h2 := SimpleGraph.Walk.getVert_length Qpath
          rw [show Qpath.length = 0 by omega] at h2
          exact h1.symm.trans h2
        rw [← hb1eq] at hb1
        exact (Finset.mem_sdiff.mp (hB_exp.1 hb1)).2
          (hWegg_ab (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hFa.2.1))))
      refine ⟨b1, F_new, Pa', hPa'_path, by simp [Pa']; omega, by simp [Pa']; omega, ?_, hF_new_SW, ?_, ?_⟩
      · intro w hw
        rw [SimpleGraph.Walk.mem_support_append_iff] at hw
        rcases hw with hw1 | hw2
        · exact hPasup w hw1
        · rcases hQ_sub w hw2 with hwFa | hwq
          · exact hFa.1 hwFa
          · exact hq_in_SW w hwq
      · ext w
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hwF, hwP⟩
          rw [SimpleGraph.Walk.mem_support_append_iff] at hwP
          rcases hwP with hw1 | hw2
          · exfalso
            exact (Finset.mem_sdiff.mp (hB_exp.1 (hF_new_sub hwF))).2
              (hWegg_ab (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hw1))))
          · exact hQ_inter_B w hw2 (hF_new_sub hwF)
        · rintro rfl
          exact ⟨hF_new_exp.2.1, SimpleGraph.Walk.end_mem_support Pa'⟩
      · rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_union] at hw1 hw2
        rcases hw1 with hwP | hwFn
        · rw [List.mem_toFinset, SimpleGraph.Walk.mem_support_append_iff] at hwP
          rcases hwP with hwPa | hwQ
          · exact Finset.disjoint_left.mp hdisj_ab (Finset.mem_union_left _ (List.mem_toFinset.mpr hwPa))
              (Finset.mem_union.mpr hw2)
          · rcases hw2 with hwPb | hwFb
            · exact hQ_disj_Pb w hwQ (List.mem_toFinset.mp hwPb)
            · exact hQ_disj_Fb w hwQ hwFb
        · have hwB := hF_new_sub hwFn
          rcases hw2 with hwPb | hwFb
          · exact (Finset.mem_sdiff.mp (hB_exp.1 hwB)).2
              (hWegg_ab (Finset.mem_union_right _ hwPb))
          · exact (Finset.mem_sdiff.mp (hB_exp.1 hwB)).2
              (hWegg_ab (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hwFb))))
    rcases Finset.mem_union.mp hx1 with hx1F3 | hx1F4
    · obtain ⟨v₃', F₃', P₁', hP1'p, hP1'lo, hP1'hi, hP1'sup, hF3', hF3'P1', hdisj'⟩ :=
        hstep_contra hP1p hP2p hP1sup hP2sup hF₃ hF₄ hF3P1 hF4P2 hdisj_both hx1F3 hL_eq
          Finset.subset_union_right
          (by intro w hw; simp only [W_egg, Finset.mem_union] at hw ⊢; tauto)
          (by intro w hw; rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hw.1), ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact hw.2 rfl
              · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_left _ hw.1) (Finset.mem_union_right _ hF₄.2.1))
          (by intro w hw; rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw.1, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_right _ hF₃.2.1) (Finset.mem_union_left _ hw.1)
              · exact hw.2 rfl)
      have hGood_new : Good (P₁'.length + P₂.length) :=
        ⟨by omega, v₃', v₄, F₃', F₄, P₁', P₂, hP1'p, hP2p, rfl, hP1'sup, hP2sup, hF3', hF₄, hF3'P1', hF4P2, hdisj'⟩
      have hmem : P₁'.length + P₂.length ∈ valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood_new⟩
      have := hL_max (P₁'.length + P₂.length) hmem
      simp at this; omega
    · obtain ⟨v₄', F₄', P₂', hP2'p, hP2'lo, hP2'hi, hP2'sup, hF4', hF4'P2', hdisj'⟩ :=
        hstep_contra hP2p hP1p hP2sup hP1sup hF₄ hF₃ hF4P2 hF3P1 hdisj_both.symm hx1F4 (by omega)
          Finset.subset_union_left
          (by intro w hw; simp only [W_egg, Finset.mem_union] at hw ⊢; tauto)
          (by intro w hw; rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw.1, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_right _ hF₃.2.1) (Finset.mem_union_left _ hw.1)
              · exact hw.2 rfl)
          (by intro w hw; rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hw.1), ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl)
              · exact hw.2 rfl
              · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_left _ hw.1) (Finset.mem_union_right _ hF₄.2.1))
      have hGood_new : Good (P₁.length + P₂'.length) :=
        ⟨by omega, v₃, v₄', F₃, F₄', P₁, P₂', hP1p, hP2'p, rfl, hP1sup, hP2'sup, hF₃, hF4', hF3P1, hF4'P2', hdisj'.symm⟩
      have hmem : P₁.length + P₂'.length ∈ valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGood_new⟩
      have := hL_max (P₁.length + P₂'.length) hmem
      simp at this; omega
  -- Now ℓ ≤ L ≤ ℓ + 2m! Connect F₃ to F₄ avoiding (W ∪ P₁ ∪ P₂) \ {v₃, v₄}!
  -- Wait: here we need (2 * m : ℝ) ≤ 5 * D / (log n)^3! Let's check!
  -- Oops, remember above we noted we should add `(m : ℝ) * (Real.log (S.card : ℝ)) ^ 3 ≤ (D : ℝ)` to `lem_conexp`!
  -- Let's check the final connection step using that hypothesis (we'll add it to the signature right now).
  let W_fin : Finset V := (W ∪ P₁.support.toFinset ∪ P₂.support.toFinset) \ {v₃, v₄}
  have hWfin_sub : W_fin ⊆ S \ (F₃ ∪ F₄) := by
    intro w hw
    rw [Finset.mem_sdiff] at hw ⊢
    have hwS : w ∈ S := by
      rcases Finset.mem_union.mp hw.1 with h1 | hP2
      · rcases Finset.mem_union.mp h1 with hW | hP1
        · exact hWS hW
        · exact (Finset.mem_sdiff.mp (hP1sup w (List.mem_toFinset.mp hP1))).1
      · exact (Finset.mem_sdiff.mp (hP2sup w (List.mem_toFinset.mp hP2))).1
    refine ⟨hwS, ?_⟩
    rw [Finset.mem_union]
    rintro (hwF3 | hwF4)
    · rcases Finset.mem_union.mp hw.1 with h1 | hP2
      · rcases Finset.mem_union.mp h1 with hW | hP1
        · exact (Finset.mem_sdiff.mp (hF₃.1 hwF3)).2 hW
        · have : w ∈ F₃ ∩ P₁.support.toFinset := Finset.mem_inter.mpr ⟨hwF3, hP1⟩
          rw [hF3P1, Finset.mem_singleton] at this; exact hw.2 (by simp [this])
      · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_right _ hwF3) (Finset.mem_union_left _ hP2)
    · rcases Finset.mem_union.mp hw.1 with h1 | hP2
      · rcases Finset.mem_union.mp h1 with hW | hP1
        · exact (Finset.mem_sdiff.mp (hF₄.1 hwF4)).2 hW
        · exact Finset.disjoint_left.mp hdisj_both (Finset.mem_union_left _ hP1) (Finset.mem_union_right _ hwF4)
      · have : w ∈ F₄ ∩ P₂.support.toFinset := Finset.mem_inter.mpr ⟨hwF4, hP2⟩
        rw [hF4P2, Finset.mem_singleton] at this; exact hw.2 (by simp [this])
  have hWfin_card : (W_fin.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * (D : ℝ) := by
    have hP1c : P₁.support.toFinset.card ≤ P₁.length + 1 := by
      have := List.toFinset_card_le P₁.support; rwa [SimpleGraph.Walk.length_support] at this
    have hP2c : P₂.support.toFinset.card ≤ P₂.length + 1 := by
      have := List.toFinset_card_le P₂.support; rwa [SimpleGraph.Walk.length_support] at this
    have h1 : W_fin.card ≤ W.card + L + 2 := by
      have a := Finset.card_le_card (Finset.sdiff_subset (s := W ∪ P₁.support.toFinset ∪ P₂.support.toFinset) (t := {v₃, v₄}))
      have b := Finset.card_union_le (W ∪ P₁.support.toFinset) P₂.support.toFinset
      have c := Finset.card_union_le W P₁.support.toFinset
      dsimp [W_fin]; omega
    have h1r : (W_fin.card : ℝ) ≤ (W.card : ℝ) + (ℓ : ℝ) + 2 * (m : ℝ) + 2 := by
      have : W_fin.card ≤ W.card + ℓ + 2 * m + 2 := by omega
      exact_mod_cast this
    have h1' : (1 : ℝ) ≤ (D : ℝ) / (Real.log n) ^ 3 := (one_le_div (pow_pos hlogn_pos 3)).mpr hD_lo
    have hm_div : (m : ℝ) ≤ (D : ℝ) / (Real.log n) ^ 3 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mpr hm_hi
    have hWf_le : (W_fin.card : ℝ) ≤ 6 * ((D : ℝ) / (Real.log n) ^ 3) := by
      linarith only [h1r, hW_card, hℓ_le, hm_div, h1']
    have hmul := mul_le_mul_of_nonneg_right hWf_le (pow_nonneg hlogn_pos.le 3)
    have heq : 6 * ((D : ℝ) / (Real.log n) ^ 3) * (Real.log n) ^ 3 = 6 * (D : ℝ) := by
      field_simp [(pow_pos hlogn_pos 3).ne']
    linarith only [hmul, heq, hD_ge100]
  obtain ⟨r₁, hr₁, r₂, hr₂, R', hR'p, hR'len, hR'sup⟩ :=
    hconn G S F₃ F₄ W_fin d (D : ℝ) hd_d2 hd_le (by linarith only [hD_ge100]) hexp
      (fun w hw => by have := hmindeg w hw; linarith only [this])
      (hF₃.1.trans Finset.sdiff_subset) (hF₄.1.trans Finset.sdiff_subset) hWfin_sub
      (by rw [hF₃.2.2.1]) (by rw [hF₄.2.2.1]) hWfin_card
  obtain ⟨r₁', hr₁', r₂', hr₂', R, hRp, hRlen, hRsup, hRF3, hRF4⟩ :=
    exists_minimal_path_between (S := S \ W_fin) (A := F₃) (B := F₄) hr₁ hr₂ R' hR'p hR'sup
  have hR_len_m : R.length ≤ m := by
    have h1 : (R.length : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := (Nat.cast_le.mpr hRlen).trans hR'len
    have h2 : 40 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
      have hpos : 0 ≤ (Real.log n) ^ 3 / ε₁ := by positivity
      have heq1 : 40 / ε₁ * (Real.log n) ^ 3 = 40 * ((Real.log n) ^ 3 / ε₁) := by ring
      have heq2 : 300 / ε₁ * (Real.log n) ^ 3 = 300 * ((Real.log n) ^ 3 / ε₁) := by ring
      linarith only [hm_lo, hpos, heq1, heq2]
    exact_mod_cast (h1.trans h2)
  -- Connect v₃ to r₁' in F₃ (path Q₁, length ≤ m) and v₄ to r₂' in F₄ (path Q₂, length ≤ m).
  obtain ⟨a₁, ha₁, Q₁, hQ1p, hQ1len, hQ1sup⟩ := (mem_ball_iff_exists_path G F₃ {v₃} m r₁').mp (hF₃.2.2.2 hr₁')
  obtain ⟨a₂, ha₂, Q₂, hQ2p, hQ2len, hQ2sup⟩ := (mem_ball_iff_exists_path G F₄ {v₄} m r₂').mp (hF₄.2.2.2 hr₂')
  have ha₁v : a₁ = v₃ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₁).1
  have ha₂v : a₂ = v₄ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₂).1
  subst a₁; subst a₂
  -- Concatenation P₁ ++ Q₁ ++ R ++ Q₂.reverse ++ P₂.reverse is ALREADY a path!
  -- Wait: let's verify pairwise disjointness of the 5 pieces!
  -- Piece 1: P₁ (from v₁ to v₃), meets F₃ ONLY at v₃.
  -- Piece 2: Q₁ (from v₃ to r₁', inside F₃), meets R ONLY at r₁' (since hRF3).
  -- Piece 3: R (from r₁' to r₂', inside S \ W_fin), meets F₃ ONLY at r₁', meets F₄ ONLY at r₂',
  --   and avoids P₁ \ {v₃} and P₂ \ {v₄}!
  -- Piece 4: Q₂.reverse (from r₂' to v₄, inside F₄), meets P₂ ONLY at v₄.
  -- Piece 5: P₂.reverse (from v₄ to v₂).
  -- Let M_mid := ((Q₁.append R).append Q₂.reverse) (a walk from v₃ to v₄, which is a path!).
  -- Wait: even simpler! Let M_mid := ((Q₁.append R).append Q₂.reverse).bypass!
  -- Notice M_mid is a path from v₃ to v₄ whose support lies in F₃ ∪ R.support ∪ F₄!
  -- So M_mid meets P₁ ONLY at v₃, and meets P₂ ONLY at v₄, and P₁ and P₂ are completely disjoint!!
  -- Therefore `(P₁.append M_mid).append P₂.reverse` IS A PATH, with length = P₁.length + M_mid.length + P₂.length!
  -- Wait: what if `M_mid.length` is smaller than before? We STILL have
  -- `P₁.length + M_mid.length + P₂.length ≥ P₁.length + P₂.length = L ≥ ℓ` AND
  -- `P₁.length + M_mid.length + P₂.length ≤ L + (m + m + m) ≤ ℓ + 2m + 3m = ℓ + 5m`!!
  -- GENIUS!! Using `bypass` ONLY on `M_mid` gives BOTH `IsPath` effortlessly AND preserves `≥ L ≥ ℓ`!!
  let M_mid : G.Walk v₃ v₄ := ((Q₁.append R).append Q₂.reverse).bypass
  have hM_path : M_mid.IsPath := SimpleGraph.Walk.bypass_isPath _
  have hM_len : M_mid.length ≤ 3 * m := by
    calc M_mid.length ≤ ((Q₁.append R).append Q₂.reverse).length := SimpleGraph.Walk.length_bypass_le_length _
      _ = Q₁.length + R.length + Q₂.length := by simp
      _ ≤ m + m + m := by omega
      _ = 3 * m := by omega
  have hM_sub : ∀ w ∈ M_mid.support, w ∈ F₃ ∨ w ∈ R.support ∨ w ∈ F₄ := fun w hw => by
    have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw'
    rcases hw' with (h1 | h2) | h3
    · exact Or.inl (hQ1sup w h1)
    · exact Or.inr (Or.inl h2)
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h3; exact Or.inr (Or.inr (hQ2sup w h3))
  have hR_in_SW : ∀ w ∈ R.support, w ∈ S \ W := fun w hw => by
    have hw' := hRsup w hw
    rw [Finset.mem_sdiff] at hw' ⊢
    refine ⟨hw'.1, fun hwW => ?_⟩
    by_cases h34 : w ∈ ({v₃, v₄} : Finset V)
    · rw [Finset.mem_insert, Finset.mem_singleton] at h34
      rcases h34 with rfl | rfl
      · exact (Finset.mem_sdiff.mp (hF₃.1 hF₃.2.1)).2 hwW
      · exact (Finset.mem_sdiff.mp (hF₄.1 hF₄.2.1)).2 hwW
    · exact hw'.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hwW), h34⟩)
  have hM_inter_P1 : ∀ w ∈ M_mid.support, w ∈ P₁.support → w = v₃ := by
    intro w hwM hwP1
    rcases hM_sub w hwM with hwF3 | hwR | hwF4
    · have : w ∈ F₃ ∩ P₁.support.toFinset := Finset.mem_inter.mpr ⟨hwF3, List.mem_toFinset.mpr hwP1⟩
      rw [hF3P1, Finset.mem_singleton] at this; exact this
    · by_contra hne
      have hw4 : w ≠ v₄ := by
        rintro rfl
        exact Finset.disjoint_left.mp hdisj_both
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hwP1)) (Finset.mem_union_right _ hF₄.2.1)
      have hwWf : w ∈ W_fin := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwP1)),
         by simp [hne, hw4]⟩
      exact (Finset.mem_sdiff.mp (hRsup w hwR)).2 hwWf
    · exfalso
      exact Finset.disjoint_left.mp hdisj_both
        (Finset.mem_union_left _ (List.mem_toFinset.mpr hwP1)) (Finset.mem_union_right _ hwF4)
  have hM_inter_P2 : ∀ w ∈ M_mid.support, w ∈ P₂.support → w = v₄ := by
    intro w hwM hwP2
    rcases hM_sub w hwM with hwF3 | hwR | hwF4
    · exfalso
      exact Finset.disjoint_left.mp hdisj_both
        (Finset.mem_union_right _ hwF3) (Finset.mem_union_left _ (List.mem_toFinset.mpr hwP2))
    · by_contra hne
      have hw3 : w ≠ v₃ := by
        rintro rfl
        exact Finset.disjoint_left.mp hdisj_both
          (Finset.mem_union_right _ hF₃.2.1) (Finset.mem_union_left _ (List.mem_toFinset.mpr hwP2))
      have hwWf : w ∈ W_fin := Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hwP2), by simp [hw3, hne]⟩
      exact (Finset.mem_sdiff.mp (hRsup w hwR)).2 hwWf
    · have : w ∈ F₄ ∩ P₂.support.toFinset := Finset.mem_inter.mpr ⟨hwF4, List.mem_toFinset.mpr hwP2⟩
      rw [hF4P2, Finset.mem_singleton] at this; exact this
  -- Glue P₁ ++ M_mid first, then ++ P₂.reverse!
  let P1M := P₁.append M_mid
  have hP1M_path : P1M.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsup : P1M.support = P₁.support ++ M_mid.support.tail := SimpleGraph.Walk.support_append P₁ M_mid
    rw [hsup, List.nodup_append]
    refine ⟨hP1p.support_nodup, hM_path.support_nodup.tail, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxv3 : x = v₃ := hM_inter_P1 x (List.mem_of_mem_tail hy) hx
    subst x
    have hhead : M_mid.support = v₃ :: M_mid.support.tail := by
      cases hs : M_mid.support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons hd tl =>
        have : hd = v₃ := by have h0 := SimpleGraph.Walk.head_support M_mid; simp [hs] at h0; exact h0
        subst this; rfl
    have hnd := hM_path.support_nodup
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hy
  let finalP := P1M.append P₂.reverse
  have hfinal_path : finalP.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hsup : finalP.support = P1M.support ++ P₂.reverse.support.tail :=
      SimpleGraph.Walk.support_append P1M P₂.reverse
    rw [hsup, List.nodup_append]
    refine ⟨hP1M_path.support_nodup, hP2p.reverse.support_nodup.tail, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxP2 : x ∈ P₂.support := by
      have := List.mem_of_mem_tail hy
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    have hxv4 : x = v₄ := by
      rw [SimpleGraph.Walk.mem_support_append_iff] at hx
      rcases hx with hxP1 | hxM
      · exfalso
        exact Finset.disjoint_left.mp hdisj_both
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hxP1))
          (Finset.mem_union_left _ (List.mem_toFinset.mpr hxP2))
      · exact hM_inter_P2 x hxM hxP2
    subst x
    have hhead : P₂.reverse.support = v₄ :: P₂.reverse.support.tail := by
      cases hs : P₂.reverse.support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons hd tl =>
        have : hd = v₄ := by have h0 := SimpleGraph.Walk.head_support P₂.reverse; simp [hs] at h0; exact h0
        subst this; rfl
    have hnd := hP2p.reverse.support_nodup
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 hy
  refine ⟨finalP, hfinal_path, ?_, ?_, ?_⟩
  · simp only [finalP, P1M, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
  · simp only [finalP, P1M, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
  · intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw
    rcases hw with hw1 | hw2
    · rw [SimpleGraph.Walk.mem_support_append_iff] at hw1
      rcases hw1 with hwP1 | hwM
      · exact hP1sup w hwP1
      · rcases hM_sub w hwM with hwF3 | hwR | hwF4
        · exact hF₃.1 hwF3
        · exact hR_in_SW w hwR
        · exact hF₄.1 hwF4
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
      exact hP2sup w hw2

set_option maxHeartbeats 800000 in
/-- Corollary 3.15 of Liu–Montgomery (2023) / Lemma A.9 of MMPS26 (`longconnect4`):
Given 4 pairwise disjoint `(D, m)`-expansions `F 0, ..., F 3` around `v 0, ..., v 3` in `S \ A`
with `(log n)^10 ≤ D ≤ n / (log n)^10`, `100 / ε₁ * (log n)^3 ≤ m ≤ 1000 / ε₁ * (log n)^3`,
`|A| ≤ D / (log n)^3`, and `ℓ ≤ n / (log n)^12`, there exist two vertex-disjoint paths `P, Q`
in `S \ A` connecting `{v 0, v 1}` to `{v 2, v 3}` with `ℓ ≤ P.length + Q.length ≤ ℓ + 22 * m`. -/
theorem longconnect4 (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S A : Finset V) (d : ℝ) (D m ℓ : ℕ)
      (v : Fin 4 → V) (F : Fin 4 → Finset V),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      (∀ w ∈ S, d ≤ (degIn G S w : ℝ)) →
      A ⊆ S →
      (Real.log (S.card : ℝ)) ^ 10 ≤ (D : ℝ) →
      (D : ℝ) ≤ (S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 10 →
      100 / ε₁ * (Real.log (S.card : ℝ)) ^ 3 ≤ (m : ℝ) →
      (m : ℝ) ≤ 1000 / ε₁ * (Real.log (S.card : ℝ)) ^ 3 →
      (ℓ : ℝ) ≤ (S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 12 →
      (A.card : ℝ) ≤ (D : ℝ) / (Real.log (S.card : ℝ)) ^ 3 →
      (∀ i : Fin 4, IsExpansion G (S \ A) (F i) (v i) D m) →
      (∀ i j : Fin 4, i ≠ j → Disjoint (F i) (F j)) →
      (∃ (p : G.Walk (v 0) (v 2)) (q : G.Walk (v 1) (v 3)),
        p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ w ∈ p.support, w ∈ S \ A) ∧ (∀ w ∈ q.support, w ∈ S \ A) ∧
        ℓ ≤ p.length + q.length ∧ p.length + q.length ≤ ℓ + 22 * m) ∨
      (∃ (p : G.Walk (v 0) (v 3)) (q : G.Walk (v 1) (v 2)),
        p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ w ∈ p.support, w ∈ S \ A) ∧ (∀ w ∈ q.support, w ∈ S \ A) ∧
        ℓ ≤ p.length + q.length ∧ p.length + q.length ≤ ℓ + 22 * m) := by
  classical
  obtain ⟨d₁, _, hlarge⟩ := lem_large_exp (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  obtain ⟨d₂, _, hconn⟩ := new_connect (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  obtain ⟨d₃, _, hconexp⟩ := lem_conexp (V := V) ε₁ ε₂ hε₁ hε₁_lt hε₂ hε₂_lt
  have hev : ∀ᶠ x : ℝ in atTop,
      d₁ ≤ x ∧ d₂ ≤ x ∧ d₃ ≤ x ∧
      10000 / ε₁ + 1000 ≤ Real.log x ∧
      100 * (1000 / ε₁) ^ 3 * (Real.log x) ^ 12 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 100 * (1000 / ε₁) ^ 3 * (Real.log x) ^ 12 ≤ x := by
      filter_upwards [eventually_mul_log_pow_le_rpow 12 (a := 1) zero_lt_one (100 * (1000 / ε₁) ^ 3)] with x hx
      rw [Real.rpow_one] at hx; exact hx
    filter_upwards [eventually_ge_atTop d₁, eventually_ge_atTop d₂, eventually_ge_atTop d₃,
      eventually_log_ge (10000 / ε₁ + 1000), h1] with x a b c d' e
    exact ⟨a, b, c, d', e⟩
  rw [eventually_atTop] at hev
  obtain ⟨d₀, hd₀_prop⟩ := hev
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S A d D m ℓ v F hd_ge hd_le hexp hmindeg hAS hD_lo hD_hi hm_lo hm_hi hℓ_le hA_card hF_exp hF_disj
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_d1, hd_d2, hd_d3, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨_, _, _, hn_log, hn_12⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  have hd_pos : 0 < d := by linarith only [hd_ge, le_max_right d₀ 100]
  have hn_pos : 0 < n := lt_of_lt_of_le hd_pos hd_le
  have hlogn_ge1000 : (1000 : ℝ) ≤ Real.log n := by
    have : 0 < 10000 / ε₁ := by positivity
    linarith only [hn_log, this]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge1000]
  have hlogn_big : 10000 / ε₁ ≤ Real.log n := by linarith only [hn_log]
  obtain ⟨F', hF'_exp, hF'_disj⟩ := hlarge G S A d D m v F hd_d1 hd_le hexp hmindeg hAS
    hD_lo hD_hi hm_lo hm_hi hA_card hF_exp hF_disj
  set D' : ℕ := Nat.floor (n / (m : ℝ) ^ 2)
  have hm_ge100 : (100 : ℝ) ≤ (m : ℝ) := by
    have h1 : (100 : ℝ) ≤ 100 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h2 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge1000])
    nlinarith only [hm_lo, h1, h2]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge100]
  have hm_le_log4 : (m : ℝ) ≤ (Real.log n) ^ 4 := by
    have h1 : 1000 / ε₁ ≤ Real.log n := by
      have : 1000 / ε₁ ≤ 10000 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
      linarith only [hlogn_big, this]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogn_pos.le 3)
    have heq : Real.log n * (Real.log n) ^ 3 = (Real.log n) ^ 4 := by ring
    linarith only [hm_hi, h2, heq]
  have hD'_ge_half : n / (2 * (m : ℝ) ^ 2) ≤ (D' : ℝ) := by
    have h1 : (2 : ℝ) ≤ n / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hm_pos 2)]
      have hm2 : (m : ℝ) ^ 2 ≤ (1000 / ε₁) ^ 2 * (Real.log n) ^ 6 := by
        have := pow_le_pow_left₀ hm_pos.le hm_hi 2
        have heq : (1000 / ε₁ * (Real.log n) ^ 3) ^ 2 = (1000 / ε₁) ^ 2 * (Real.log n) ^ 6 := by ring
        linarith only [this, heq]
      have h1000 : (1 : ℝ) ≤ 1000 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      have h6_12 : (Real.log n) ^ 6 ≤ (Real.log n) ^ 12 :=
        pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
      have hcube : (1000 / ε₁) ^ 2 ≤ (1000 / ε₁) ^ 3 := by
        calc (1000 / ε₁) ^ 2 = (1000 / ε₁) ^ 2 * 1 := by ring
          _ ≤ (1000 / ε₁) ^ 2 * (1000 / ε₁) := mul_le_mul_of_nonneg_left h1000 (by positivity)
          _ = (1000 / ε₁) ^ 3 := by ring
      have hprod := mul_le_mul hcube h6_12 (pow_nonneg hlogn_pos.le 6) (by positivity)
      have hnn : 0 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by positivity
      linarith only [hm2, hprod, hn_12, hnn]
    have hfl := Nat.sub_one_lt_floor (n / (m : ℝ) ^ 2)
    have hdiv : n / (2 * (m : ℝ) ^ 2) = (n / (m : ℝ) ^ 2) / 2 := by ring
    linarith only [h1, hfl, hdiv]
  have hD'_le_4 : (D' : ℝ) ≤ n / (Real.log n) ^ 4 := by
    have hfl : (D' : ℝ) ≤ n / (m : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hm2_ge : (Real.log n) ^ 4 ≤ (m : ℝ) ^ 2 := by
      have hlog3_le_m : (Real.log n) ^ 3 ≤ (m : ℝ) := by
        have h1 : (1 : ℝ) ≤ 100 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
        have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlogn_pos.le 3)
        linarith only [hm_lo, this]
      have := pow_le_pow_left₀ (pow_nonneg hlogn_pos.le 3) hlog3_le_m 2
      have h6 : ((Real.log n) ^ 3) ^ 2 = (Real.log n) ^ 6 := by ring
      have h46 : (Real.log n) ^ 4 ≤ (Real.log n) ^ 6 :=
        pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
      linarith only [this, h6, h46]
    exact hfl.trans (div_le_div_of_nonneg_left hn_pos.le (pow_pos hlogn_pos 4) hm2_ge)
  have hD'_ge_3m3 : 3 * (m : ℝ) * (Real.log n) ^ 3 ≤ (D' : ℝ) := by
    have h1 : 3 * (m : ℝ) * (Real.log n) ^ 3 ≤ n / (2 * (m : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hm3 : (m : ℝ) ^ 3 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 9 := by
        have := pow_le_pow_left₀ hm_pos.le hm_hi 3
        have heq : (1000 / ε₁ * (Real.log n) ^ 3) ^ 3 = (1000 / ε₁) ^ 3 * (Real.log n) ^ 9 := by ring
        linarith only [this, heq]
      have heq1 : 3 * (m : ℝ) * (Real.log n) ^ 3 * (2 * (m : ℝ) ^ 2) = 6 * (m : ℝ) ^ 3 * (Real.log n) ^ 3 := by ring
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 6))
        (pow_nonneg hlogn_pos.le 3)
      have heq2 : 6 * ((1000 / ε₁) ^ 3 * (Real.log n) ^ 9) * (Real.log n) ^ 3 =
          6 * (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by ring
      have hnn : 0 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by positivity
      linarith only [heq1, h2, heq2, hn_12, hnn]
    exact h1.trans hD'_ge_half
  have hD'_ge_D : (D : ℝ) ≤ (D' : ℝ) := by
    have h1 : (D : ℝ) ≤ n / (2 * (m : ℝ) ^ 2) := by
      have hm2_le : 2 * (m : ℝ) ^ 2 ≤ (Real.log n) ^ 10 := by
        have h1' : (m : ℝ) ^ 2 ≤ (Real.log n) ^ 8 := by
          have := pow_le_pow_left₀ hm_pos.le hm_le_log4 2
          have heq : ((Real.log n) ^ 4) ^ 2 = (Real.log n) ^ 8 := by ring
          linarith only [this, heq]
        have h10 : (Real.log n) ^ 10 = (Real.log n) ^ 8 * (Real.log n) ^ 2 := by ring
        have hsq : (2 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_ge1000]
        rw [h10]
        have := mul_le_mul h1' hsq (by norm_num) (pow_nonneg hlogn_pos.le 8)
        linarith only [this]
      exact hD_hi.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) hm2_le)
    exact h1.trans hD'_ge_half
  have hD'_ge_log3 : (Real.log n) ^ 3 ≤ (D' : ℝ) := by
    have h3 : (Real.log n) ^ 3 ≤ (Real.log n) ^ 10 :=
      pow_le_pow_right₀ (by linarith only [hlogn_ge1000]) (by omega)
    exact h3.trans (hD_lo.trans hD'_ge_D)
  -- Connect F' 0 ∪ F' 1 to F' 2 ∪ F' 3 avoiding A using new_connect!
  have hA_sdiff : A ⊆ S \ ((F' 0 ∪ F' 1) ∪ (F' 2 ∪ F' 3)) := by
    intro w hwA; rw [Finset.mem_sdiff]; refine ⟨hAS hwA, ?_⟩
    simp only [Finset.mem_union]
    rintro ((h | h) | (h | h))
    · exact (Finset.mem_sdiff.mp ((hF'_exp 0).1 h)).2 hwA
    · exact (Finset.mem_sdiff.mp ((hF'_exp 1).1 h)).2 hwA
    · exact (Finset.mem_sdiff.mp ((hF'_exp 2).1 h)).2 hwA
    · exact (Finset.mem_sdiff.mp ((hF'_exp 3).1 h)).2 hwA
  have hA_conn : (A.card : ℝ) * (Real.log n) ^ 3 ≤ 10 * (D' : ℝ) := by
    have h1 := (le_div_iff₀ (pow_pos hlogn_pos 3)).mp hA_card
    linarith only [h1, hD'_ge_D, Nat.cast_nonneg (α := ℝ) D']
  have hF01_card : (D' : ℝ) ≤ ((F' 0 ∪ F' 1).card : ℝ) := by
    have : D' ≤ (F' 0 ∪ F' 1).card := by rw [← (hF'_exp 0).2.2.1]; exact Finset.card_le_card Finset.subset_union_left
    exact_mod_cast this
  have hF23_card : (D' : ℝ) ≤ ((F' 2 ∪ F' 3).card : ℝ) := by
    have : D' ≤ (F' 2 ∪ F' 3).card := by rw [← (hF'_exp 2).2.2.1]; exact Finset.card_le_card Finset.subset_union_left
    exact_mod_cast this
  have hD'_ge1 : (1 : ℝ) ≤ (D' : ℝ) :=
    (one_le_pow₀ (by linarith only [hlogn_ge1000])).trans hD'_ge_log3
  obtain ⟨x0, hx0, y0, hy0, P', hP'p, hP'len, hP'sup⟩ :=
    hconn G S (F' 0 ∪ F' 1) (F' 2 ∪ F' 3) A d (D' : ℝ) hd_d2 hd_le hD'_ge1 hexp
      (fun w hw => by have := hmindeg w hw; linarith only [this])
      (Finset.union_subset ((hF'_exp 0).1.trans Finset.sdiff_subset) ((hF'_exp 1).1.trans Finset.sdiff_subset))
      (Finset.union_subset ((hF'_exp 2).1.trans Finset.sdiff_subset) ((hF'_exp 3).1.trans Finset.sdiff_subset))
      hA_sdiff hF01_card hF23_card hA_conn
  obtain ⟨x1, hx1, y1, hy1, P1, hP1p, hP1len, hP1sup, hP1_A, hP1_B⟩ :=
    exists_minimal_path_between (S := S \ A) (A := F' 0 ∪ F' 1) (B := F' 2 ∪ F' 3) hx0 hy0 P' hP'p hP'sup
  have hP1_len_m : P1.length ≤ m := by
    have h1 : (P1.length : ℝ) ≤ 40 / ε₁ * (Real.log n) ^ 3 := (Nat.cast_le.mpr hP1len).trans hP'len
    have h2 : 40 / ε₁ * (Real.log n) ^ 3 ≤ (m : ℝ) := by
      have hpos : 0 ≤ (Real.log n) ^ 3 / ε₁ := by positivity
      have heq1 : 40 / ε₁ * (Real.log n) ^ 3 = 40 * ((Real.log n) ^ 3 / ε₁) := by ring
      have heq2 : 100 / ε₁ * (Real.log n) ^ 3 = 100 * ((Real.log n) ^ 3 / ε₁) := by ring
      linarith only [hm_lo, hpos, heq1, heq2]
    exact_mod_cast (h1.trans h2)
  -- Helper: given a1 ∈ {0, 1}, b1 ∈ {2, 3} with x1 ∈ F' a1, y1 ∈ F' b1, and the complementary pair (a2, b2),
  -- construct disjoint paths P : v a1 → v b1 (length ≤ 7m) and Q : v a2 → v b2 (length in [ℓ - P.length + 7m, ℓ - P.length + 22m])!
  have hfinish : ∀ (a1 a2 b1 b2 : Fin 4),
      a1 ≠ a2 → b1 ≠ b2 → a1 ≠ b1 → a1 ≠ b2 → a2 ≠ b1 → a2 ≠ b2 →
      F' a2 ⊆ F' 0 ∪ F' 1 → F' b2 ⊆ F' 2 ∪ F' 3 →
      x1 ∈ F' a1 → y1 ∈ F' b1 →
      ∃ (p : G.Walk (v a1) (v b1)) (q : G.Walk (v a2) (v b2)),
        p.IsPath ∧ q.IsPath ∧ Disjoint p.support.toFinset q.support.toFinset ∧
        (∀ w ∈ p.support, w ∈ S \ A) ∧ (∀ w ∈ q.support, w ∈ S \ A) ∧
        ℓ ≤ p.length + q.length ∧ p.length + q.length ≤ ℓ + 22 * m := by
    intro a1 a2 b1 b2 ha12 hb12 hab11 hab12 hab21 hab22 hFa2_sub hFb2_sub hx1a hy1b
    obtain ⟨p, hpp, hplen, hpsub⟩ := extend_path_in_expansions (hF'_exp a1) (hF'_exp b1) hx1a hy1b P1
    have hplen7 : p.length ≤ 7 * m := by omega
    have hpsup_SA : ∀ w ∈ p.support, w ∈ S \ A := fun w hw => by
      rcases hpsub w hw with h1 | h2 | h3
      · exact (hF'_exp a1).1 h1
      · exact hP1sup w h2
      · exact (hF'_exp b1).1 h3
    -- Note p is completely disjoint from F' a2 and F' b2!
    have hp_disj_a2 : Disjoint p.support.toFinset (F' a2) := by
      rw [Finset.disjoint_left]
      intro w hwp hwF
      rcases hpsub w (List.mem_toFinset.mp hwp) with h1 | h2 | h3
      · exact Finset.disjoint_left.mp (hF'_disj a1 a2 ha12) h1 hwF
      · have hwx1 := hP1_A w h2 (hFa2_sub hwF)
        rw [hwx1] at hwF
        exact Finset.disjoint_left.mp (hF'_disj a1 a2 ha12) hx1a hwF
      · exact Finset.disjoint_left.mp (hF'_disj b1 a2 hab21.symm) h3 hwF
    have hp_disj_b2 : Disjoint p.support.toFinset (F' b2) := by
      rw [Finset.disjoint_left]
      intro w hwp hwF
      rcases hpsub w (List.mem_toFinset.mp hwp) with h1 | h2 | h3
      · exact Finset.disjoint_left.mp (hF'_disj a1 b2 hab12) h1 hwF
      · have hwy1 := hP1_B w h2 (hFb2_sub hwF)
        rw [hwy1] at hwF
        exact Finset.disjoint_left.mp (hF'_disj b1 b2 hb12) hy1b hwF
      · exact Finset.disjoint_left.mp (hF'_disj b1 b2 hb12) h3 hwF
    let W := A ∪ p.support.toFinset
    have hW_sub : W ⊆ S := Finset.union_subset hAS (fun w hw => (Finset.mem_sdiff.mp (hpsup_SA w (List.mem_toFinset.mp hw))).1)
    have hFa2_SW : IsExpansion G (S \ W) (F' a2) (v a2) D' (3 * m) := by
      refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ((hF'_exp a2).1 hw)).1, fun hwW => ?_⟩,
        (hF'_exp a2).2.1, (hF'_exp a2).2.2.1, (hF'_exp a2).2.2.2⟩
      rcases Finset.mem_union.mp hwW with hwA | hwp
      · exact (Finset.mem_sdiff.mp ((hF'_exp a2).1 hw)).2 hwA
      · exact Finset.disjoint_left.mp hp_disj_a2 hwp hw
    have hFb2_SW : IsExpansion G (S \ W) (F' b2) (v b2) D' (3 * m) := by
      refine ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ((hF'_exp b2).1 hw)).1, fun hwW => ?_⟩,
        (hF'_exp b2).2.1, (hF'_exp b2).2.2.1, (hF'_exp b2).2.2.2⟩
      rcases Finset.mem_union.mp hwW with hwA | hwp
      · exact (Finset.mem_sdiff.mp ((hF'_exp b2).1 hw)).2 hwA
      · exact Finset.disjoint_left.mp hp_disj_b2 hwp hw
    have hW_card : (W.card : ℝ) ≤ (D' : ℝ) / (Real.log n) ^ 3 := by
      have hpc : p.support.toFinset.card ≤ 7 * m + 1 := by
        have := List.toFinset_card_le p.support; rw [SimpleGraph.Walk.length_support] at this; omega
      have h1 : W.card ≤ A.card + (7 * m + 1) := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hpc _)
      have h1r : (W.card : ℝ) ≤ (A.card : ℝ) + 7 * (m : ℝ) + 1 := by exact_mod_cast h1
      have hA_half : (A.card : ℝ) ≤ (D' : ℝ) / (2 * (Real.log n) ^ 3) := by
        have hD_le_halfD' : (D : ℝ) ≤ (D' : ℝ) / 2 := by
          have h1' : (D : ℝ) ≤ n / (4 * (m : ℝ) ^ 2) := by
            have hm2_le : 4 * (m : ℝ) ^ 2 ≤ (Real.log n) ^ 10 := by
              have hsq : (m : ℝ) ^ 2 ≤ (Real.log n) ^ 8 := by
                have := pow_le_pow_left₀ hm_pos.le hm_le_log4 2
                have heq : ((Real.log n) ^ 4) ^ 2 = (Real.log n) ^ 8 := by ring
                linarith only [this, heq]
              have h10 : (Real.log n) ^ 10 = (Real.log n) ^ 8 * (Real.log n) ^ 2 := by ring
              have h4 : (4 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith only [hlogn_ge1000]
              rw [h10]
              have := mul_le_mul hsq h4 (by norm_num) (pow_nonneg hlogn_pos.le 8)
              linarith only [this]
            exact hD_hi.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) hm2_le)
          have heq : n / (4 * (m : ℝ) ^ 2) = (n / (2 * (m : ℝ) ^ 2)) / 2 := by ring
          linarith only [h1', hD'_ge_half, heq]
        have hdiv : (D : ℝ) / (Real.log n) ^ 3 ≤ ((D' : ℝ) / 2) / (Real.log n) ^ 3 :=
          div_le_div_of_nonneg_right hD_le_halfD' (pow_nonneg hlogn_pos.le 3)
        have heq : ((D' : ℝ) / 2) / (Real.log n) ^ 3 = (D' : ℝ) / (2 * (Real.log n) ^ 3) := by ring
        linarith only [hA_card, hdiv, heq]
      have h7m : 7 * (m : ℝ) + 1 ≤ (D' : ℝ) / (2 * (Real.log n) ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : (7 * (m : ℝ) + 1) * (2 * (Real.log n) ^ 3) ≤ 16 * (m : ℝ) * (Real.log n) ^ 3 := by
          have := pow_nonneg hlogn_pos.le 3
          nlinarith only [hm_ge100, this]
        -- Note 16 * m * (log n)^3 ≤ n / (2 * m^2) ≤ D'! Wait: 32 * m^3 * (log n)^3 ≤ n?
        -- Check hn_12: 10 * (1000/ε₁)^3 * (log n)^12 ≤ n, whereas 32 * (1000/ε₁)^3 * (log n)^12 needs 32 instead of 10!
        -- Wait: we have 16 * m * (log n)^3 ≤ 16 * (1000/ε₁) * (log n)^6 ≤ ... wait: 16 * (log n)^3 * m vs 3 * m * (log n)^3!
        -- Let's check: hD'_ge_3m3 gives 3 * m * (log n)^3 ≤ D', so we just need 100 * (1000/ε₁)^3 * (log n)^12 ≤ n in hev!
        -- Wait: right here we can bound 16 * m * (log n)^3 ≤ n / (2 * m^2) using log n ≥ 1000:
        -- Actually 32 * m^3 * (log n)^3 ≤ 32 * (1000/ε₁)^3 * (log n)^12 ≤ 32/10 * ... wait let's bump 10 to 100 in hev!
        have h2' : 16 * (m : ℝ) * (Real.log n) ^ 3 ≤ n / (2 * (m : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hm3 : (m : ℝ) ^ 3 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 9 := by
            have := pow_le_pow_left₀ hm_pos.le hm_hi 3
            have heq : (1000 / ε₁ * (Real.log n) ^ 3) ^ 3 = (1000 / ε₁) ^ 3 * (Real.log n) ^ 9 := by ring
            linarith only [this, heq]
          have heq1 : 16 * (m : ℝ) * (Real.log n) ^ 3 * (2 * (m : ℝ) ^ 2) = 32 * (m : ℝ) ^ 3 * (Real.log n) ^ 3 := by ring
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 32))
            (pow_nonneg hlogn_pos.le 3)
          have heq2 : 32 * ((1000 / ε₁) ^ 3 * (Real.log n) ^ 9) * (Real.log n) ^ 3 =
              32 * (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by ring
          have hnn : 0 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by positivity
          linarith only [heq1, h3, heq2, hn_12, hnn]
        linarith only [h1', h2', hD'_ge_half]
      have hsum : (D' : ℝ) / (2 * (Real.log n) ^ 3) + (D' : ℝ) / (2 * (Real.log n) ^ 3) =
          (D' : ℝ) / (Real.log n) ^ 3 := by ring
      linarith only [h1r, hA_half, h7m, hsum]
    -- Target length for Q: ℓ' := ℓ + 7 * m - p.length!
    -- Notice ℓ' ≥ ℓ (since p.length ≤ 7 * m) and ℓ' ≤ ℓ + 7 * m ≤ D' / (log n)^3!
    let ℓ' : ℕ := ℓ + 7 * m - p.length
    have hℓ'_le : (ℓ' : ℝ) ≤ (D' : ℝ) / (Real.log n) ^ 3 := by
      have h1 : (ℓ' : ℝ) ≤ (ℓ : ℝ) + 7 * (m : ℝ) := by
        have : ℓ' ≤ ℓ + 7 * m := Nat.sub_le _ _
        exact_mod_cast this
      have hℓ_half : (ℓ : ℝ) ≤ (D' : ℝ) / (2 * (Real.log n) ^ 3) := by
        have h1' : n / (Real.log n) ^ 12 ≤ (n / (2 * (m : ℝ) ^ 2)) / (2 * (Real.log n) ^ 3) := by
          have heq : (n / (2 * (m : ℝ) ^ 2)) / (2 * (Real.log n) ^ 3) = n / (4 * (m : ℝ) ^ 2 * (Real.log n) ^ 3) := by ring
          rw [heq]
          apply div_le_div_of_nonneg_left hn_pos.le (by positivity)
          have hsq : (m : ℝ) ^ 2 ≤ (Real.log n) ^ 8 := by
            have := pow_le_pow_left₀ hm_pos.le hm_le_log4 2
            have heq' : ((Real.log n) ^ 4) ^ 2 = (Real.log n) ^ 8 := by ring
            linarith only [this, heq']
          have h12 : (Real.log n) ^ 12 = (Real.log n) ^ 8 * (Real.log n) ^ 3 * Real.log n := by ring
          have h4 : (4 : ℝ) ≤ Real.log n := by linarith only [hlogn_ge1000]
          rw [h12]
          have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hsq (pow_nonneg hlogn_pos.le 3)) h4
            (by norm_num) (mul_nonneg (pow_nonneg hlogn_pos.le 8) (pow_nonneg hlogn_pos.le 3))
          linarith only [hmul]
        have h2' := div_le_div_of_nonneg_right hD'_ge_half (by positivity : (0 : ℝ) ≤ 2 * (Real.log n) ^ 3)
        exact hℓ_le.trans (h1'.trans h2')
      have h7m : 7 * (m : ℝ) ≤ (D' : ℝ) / (2 * (Real.log n) ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : 7 * (m : ℝ) * (2 * (Real.log n) ^ 3) = 14 * (m : ℝ) * (Real.log n) ^ 3 := by ring
        have h2' : 14 * (m : ℝ) * (Real.log n) ^ 3 ≤ n / (2 * (m : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hm3 : (m : ℝ) ^ 3 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 9 := by
            have := pow_le_pow_left₀ hm_pos.le hm_hi 3
            have heq : (1000 / ε₁ * (Real.log n) ^ 3) ^ 3 = (1000 / ε₁) ^ 3 * (Real.log n) ^ 9 := by ring
            linarith only [this, heq]
          have heq1 : 14 * (m : ℝ) * (Real.log n) ^ 3 * (2 * (m : ℝ) ^ 2) = 28 * (m : ℝ) ^ 3 * (Real.log n) ^ 3 := by ring
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 28))
            (pow_nonneg hlogn_pos.le 3)
          have heq2 : 28 * ((1000 / ε₁) ^ 3 * (Real.log n) ^ 9) * (Real.log n) ^ 3 =
              28 * (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by ring
          have hnn : 0 ≤ (1000 / ε₁) ^ 3 * (Real.log n) ^ 12 := by positivity
          linarith only [heq1, h3, heq2, hn_12, hnn]
        linarith only [h1', h2', hD'_ge_half]
      have hsum : (D' : ℝ) / (2 * (Real.log n) ^ 3) + (D' : ℝ) / (2 * (Real.log n) ^ 3) =
          (D' : ℝ) / (Real.log n) ^ 3 := by ring
      linarith only [h1, hℓ_half, h7m, hsum]
    have h3m_lo : 300 / ε₁ * (Real.log n) ^ 3 ≤ ((3 * m : ℕ) : ℝ) := by
      have heq : 3 * (100 / ε₁ * (Real.log n) ^ 3) = 300 / ε₁ * (Real.log n) ^ 3 := by ring
      push_cast; linarith only [hm_lo, heq]
    have h3m_hi : ((3 * m : ℕ) : ℝ) * (Real.log n) ^ 3 ≤ (D' : ℝ) := by
      push_cast; exact hD'_ge_3m3
    obtain ⟨q, hqp, hqlo, hqhi, hqsup⟩ :=
      hconexp G S W (F' a2) (F' b2) (v a2) (v b2) d D' (3 * m) ℓ' hd_d3 hd_le hexp hmindeg hW_sub
        hD'_ge_log3 hD'_le_4 h3m_lo h3m_hi hW_card hℓ'_le hFa2_SW hFb2_SW (hF'_disj a2 b2 hab22)
    refine ⟨p, q, hpp, hqp, ?_, hpsup_SA, fun w hw => ?_, by omega, by omega⟩
    · rw [Finset.disjoint_right]
      intro w hwq hwp
      exact (Finset.mem_sdiff.mp (hqsup w (List.mem_toFinset.mp hwq))).2 (Finset.mem_union_right _ hwp)
    · have hw' := hqsup w hw
      rw [Finset.mem_sdiff] at hw' ⊢
      exact ⟨hw'.1, fun hA => hw'.2 (Finset.mem_union_left _ hA)⟩
  rcases Finset.mem_union.mp hx1 with hx0 | hx1' <;> rcases Finset.mem_union.mp hy1 with hy2 | hy3
  · left
    exact hfinish 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      Finset.subset_union_right Finset.subset_union_right hx0 hy2
  · right
    exact hfinish 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      Finset.subset_union_right Finset.subset_union_left hx0 hy3
  · right
    obtain ⟨p, q, hpp, hqp, hdisj, hpsup, hqsup, hlo, hhi⟩ :=
      hfinish 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Finset.subset_union_left Finset.subset_union_right hx1' hy2
    exact ⟨q, p, hqp, hpp, hdisj.symm, hqsup, hpsup, by omega, by omega⟩
  · left
    obtain ⟨p, q, hpp, hqp, hdisj, hpsup, hqsup, hlo, hhi⟩ :=
      hfinish 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Finset.subset_union_left Finset.subset_union_left hx1' hy3
    exact ⟨q, p, hqp, hpp, hdisj.symm, hqsup, hpsup, by omega, by omega⟩

end LargeExpAndConexp

end Jsp0083
