import Jsp0083.Defs

/-!
# JSP-000083: Shortest Cycles, Girth Bounds, Ball-Cycle Contact & Cycle Splitting

Provides unconditional graph-theoretic primitives on induced subgraphs `G[S]`:
- `walk_getVert_takeUntil`: `p.getVert (p.takeUntil z hz).length = z`.
- `card_filter_support_le_of_takeUntil_le`: path limited-contact bound (`|T ∩ V(P)| ≤ ℓ + 1`).
- `isCycle_append_reverse_of_internally_disjoint`: gluing two internally disjoint paths into a cycle.
- `exists_cycle_of_two_distinct_paths`: two distinct paths with the same endpoints yield a cycle of length `≤ p₁.length + p₂.length`.
- `IsShortestCycleIn`: a cycle of minimum length inside `S`.
- `exists_shortest_cycle_of_minDeg`: if `δ(G[S]) ≥ t ≥ 3`, `G[S]` has a shortest cycle `c` with `(t - 1)^((c.length - 1)/2) ≤ |S|`.
- `cycle_arcs`: splitting a cycle `c` at `c.getVert i` and `c.getVert j` (`i < j < c.length`) into two internally disjoint paths of lengths `j - i` and `c.length - (j - i)`.
- `card_ball_inter_shortest_cycle`: for a shortest cycle `c` in `S`, `|ball G S {v} r ∩ V(c)| ≤ 4 * r + 1`.
- `cycSplit_even`: splitting an even cycle of length `2 * ℓ₀` into two vertices connected by internally disjoint paths of lengths `ℓ₀ - 1` and `ℓ₀ + 1`.
-/

open Finset Function

namespace Jsp0083

section PathAndCycleHelpers

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- A walk of length `0` has equal endpoints. -/
lemma eq_of_walk_length_eq_zero {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : p.length = 0) :
    a = b := by
  have h0 := SimpleGraph.Walk.getVert_zero p
  have hl := SimpleGraph.Walk.getVert_length p
  rw [h] at hl
  exact h0.symm.trans hl

/-- For any walk `p` and vertex `z ∈ p.support`, `p.getVert (p.takeUntil z hz).length = z`. -/
lemma walk_getVert_takeUntil {G : SimpleGraph V} {a b z : V}
    (p : G.Walk a b) (hz : z ∈ p.support) :
    p.getVert (p.takeUntil z hz).length = z := by
  have hspec := SimpleGraph.Walk.take_spec p hz
  have h1 : ((p.takeUntil z hz).append (p.dropUntil z hz)).getVert (p.takeUntil z hz).length = z := by
    rw [SimpleGraph.Walk.getVert_append]
    simp
  simpa [hspec] using h1

/-- If `p` is a path and every vertex `z ∈ T ∩ V(p)` occurs at index `≤ ℓ` along `p`,
then `|T ∩ V(p)| ≤ ℓ + 1`. -/
lemma card_filter_support_le_of_takeUntil_le {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (T : Finset V) (ℓ : ℕ)
    (hidx : ∀ z (hz : z ∈ p.support), z ∈ T → (p.takeUntil z hz).length ≤ ℓ) :
    (T ∩ p.support.toFinset).card ≤ ℓ + 1 := by
  classical
  let f : V → ℕ := fun z => if hz : z ∈ p.support then (p.takeUntil z hz).length else 0
  have hinj : Set.InjOn f ((T ∩ p.support.toFinset : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset] at hx hy
    have hfx : f x = (p.takeUntil x hx.2).length := dif_pos hx.2
    have hfy : f y = (p.takeUntil y hy.2).length := dif_pos hy.2
    rw [hfx, hfy] at hxy
    calc x = p.getVert (p.takeUntil x hx.2).length := (walk_getVert_takeUntil p hx.2).symm
      _ = p.getVert (p.takeUntil y hy.2).length := by rw [hxy]
      _ = y := walk_getVert_takeUntil p hy.2
  have hsub : (T ∩ p.support.toFinset).image f ⊆ Finset.range (ℓ + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
    rw [Finset.mem_inter, List.mem_toFinset] at hz
    rw [Finset.mem_range]
    dsimp [f]
    rw [dif_pos hz.2]
    have := hidx z hz.2 hz.1
    omega
  calc (T ∩ p.support.toFinset).card
      = ((T ∩ p.support.toFinset).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (ℓ + 1)).card := Finset.card_le_card hsub
    _ = ℓ + 1 := Finset.card_range (ℓ + 1)

omit [DecidableEq V] in
/-- Glue two internally disjoint paths `p₁, p₂ : G.Walk a b` (with `p₁.length + p₂.length ≥ 3`)
into a cycle `a → a` of length `p₁.length + p₂.length`. -/
lemma isCycle_append_reverse_of_internally_disjoint {G : SimpleGraph V} {a b : V}
    (p₁ p₂ : G.Walk a b) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hge3 : 3 ≤ p₁.length + p₂.length)
    (hint : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = a ∨ w = b) :
    (p₁.append p₂.reverse).IsCycle := by
  have hne : a ≠ b := by
    rintro rfl
    have h1 := SimpleGraph.Walk.Nil.length_eq_zero (SimpleGraph.Walk.isPath_iff_nil.mp hp₁)
    have h2 := SimpleGraph.Walk.Nil.length_eq_zero (SimpleGraph.Walk.isPath_iff_nil.mp hp₂)
    omega
  cases p₁ with
  | nil => exact absurd rfl hne
  | @cons _ x₁ _ h₁ q₁ =>
    cases p₂ with
    | nil => exact absurd rfl hne
    | @cons _ x₂ _ h₂ q₂ =>
      let W := (SimpleGraph.Walk.cons h₁ q₁).append (SimpleGraph.Walk.cons h₂ q₂).reverse
      have hW_ne : W ≠ .nil := by simp [W]
      have hsup_tail : W.support.tail = q₁.support ++ q₂.reverse.support.tail ++ [a] := by
        have h1' : W.support = a :: (q₁.support ++ ((SimpleGraph.Walk.cons h₂ q₂).reverse.support.tail)) := by
          dsimp [W]
          rw [SimpleGraph.Walk.support_append]
        have h2' : (SimpleGraph.Walk.cons h₂ q₂).reverse.support = q₂.reverse.support ++ [a] := by
          rw [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.support_append]
          simp
        have h3' : (SimpleGraph.Walk.cons h₂ q₂).reverse.support.tail = q₂.reverse.support.tail ++ [a] := by
          rw [h2', List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
        rw [h1', List.tail_cons, h3', List.append_assoc]
      have hq₁_nodup : q₁.support.Nodup := hp₁.of_cons.support_nodup
      have ha_not_q₁ : a ∉ q₁.support := by
        have := hp₁.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
        exact this.1
      have hq₂r_nodup : q₂.reverse.support.Nodup := hp₂.of_cons.reverse.support_nodup
      have ha_not_q₂r : a ∉ q₂.reverse.support := by
        intro hmem
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        have := hp₂.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
        exact this.1 hmem
      have hb_not_q₂r_tail : b ∉ q₂.reverse.support.tail := by
        have hhead : q₂.reverse.support = b :: q₂.reverse.support.tail := by
          cases hq2s : q₂.reverse.support with
          | nil => exact absurd hq2s (SimpleGraph.Walk.support_ne_nil _)
          | cons hd tl =>
            have : hd = b := by
              have h0 := SimpleGraph.Walk.head_support q₂.reverse
              simp [hq2s] at h0
              exact h0
            subst this; rfl
        rw [hhead, List.nodup_cons] at hq₂r_nodup
        exact hq₂r_nodup.1
      have hdisj_q₁_q₂t : ∀ w, w ∈ q₁.support → w ∉ q₂.reverse.support.tail := by
        intro w hw1 hw2
        have hw_p1 : w ∈ (SimpleGraph.Walk.cons h₁ q₁).support :=
          List.mem_cons_of_mem _ hw1
        have hw_q2r : w ∈ q₂.reverse.support := List.mem_of_mem_tail hw2
        have hw_q2 : w ∈ q₂.support := by
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw_q2r
        have hw_p2 : w ∈ (SimpleGraph.Walk.cons h₂ q₂).support :=
          List.mem_cons_of_mem _ hw_q2
        rcases hint w hw_p1 hw_p2 with rfl | rfl
        · exact ha_not_q₁ hw1
        · exact hb_not_q₂r_tail hw2
      have htail_nodup : W.support.tail.Nodup := by
        rw [hsup_tail, List.nodup_append]
        refine ⟨?_, List.nodup_singleton a, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hq₁_nodup, hq₂r_nodup.tail, fun w hw1 y hy hwy => hdisj_q₁_q₂t w hw1 (hwy ▸ hy)⟩
        · intro w hw y hy hwy
          rw [List.mem_singleton] at hy
          subst hy; subst hwy
          rw [List.mem_append] at hw
          rcases hw with hw | hw
          · exact ha_not_q₁ hw
          · exact ha_not_q₂r (List.mem_of_mem_tail hw)
      have hW_trail : W.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def]
        have hedges : W.edges =
            (SimpleGraph.Walk.cons h₁ q₁).edges ++ (SimpleGraph.Walk.cons h₂ q₂).reverse.edges :=
          SimpleGraph.Walk.edges_append (SimpleGraph.Walk.cons h₁ q₁) (SimpleGraph.Walk.cons h₂ q₂).reverse
        rw [hedges, List.nodup_append]
        refine ⟨hp₁.isTrail.edges_nodup, hp₂.reverse.isTrail.edges_nodup, ?_⟩
        intro e he1 e' he2 hee'
        subst hee'
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he2
        induction e using Sym2.ind with
        | _ u v =>
          have hu1 : u ∈ (SimpleGraph.Walk.cons h₁ q₁).support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he1
          have hv1 : v ∈ (SimpleGraph.Walk.cons h₁ q₁).support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he1
          have hu2 : u ∈ (SimpleGraph.Walk.cons h₂ q₂).support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he2
          have hv2 : v ∈ (SimpleGraph.Walk.cons h₂ q₂).support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he2
          have huv_ne : u ≠ v := G.ne_of_adj (SimpleGraph.Walk.adj_of_mem_edges _ he1)
          have hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
            rcases hint u hu1 hu2 with rfl | rfl <;> rcases hint v hv1 hv2 with rfl | rfl
            · exact absurd rfl huv_ne
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl huv_ne
          have hlen1_of_ab : ∀ {p : G.Walk a b}, p.IsPath → s(a, b) ∈ p.edges → p.length = 1 := by
            intro p hp hab
            cases p with
            | nil => simp at hab
            | @cons _ z _ haz q =>
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hab
              rcases hab with hab | hab
              · rw [Sym2.eq_iff] at hab
                rcases hab with ⟨_, rfl⟩ | ⟨hab', _⟩
                · cases q with
                  | nil => rfl
                  | cons _ _ =>
                    have := hp.support_nodup
                    simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.end_mem_support] at this
                · exact absurd hab' haz.ne
              · exfalso
                have ha_q : a ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q hab
                have := hp.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
                exact this.1 ha_q
          have he_ab : s(a, b) = s(u, v) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          rw [← he_ab] at he1 he2
          have hlen1 := hlen1_of_ab hp₁ he1
          have hlen2 := hlen1_of_ab hp₂ he2
          omega
      exact ⟨⟨hW_trail, hW_ne⟩, htail_nodup⟩

/-- Two distinct paths with the same endpoints inside `S` yield a cycle inside `S`
of length at most `p₁.length + p₂.length`. -/
lemma exists_cycle_of_two_distinct_paths {G : SimpleGraph V} {S : Finset V} {u v : V}
    (p₁ p₂ : G.Walk u v) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hne : p₁ ≠ p₂)
    (hsup₁ : ∀ w ∈ p₁.support, w ∈ S) (hsup₂ : ∀ w ∈ p₂.support, w ∈ S) :
    ∃ a ∈ S, ∃ c : G.Walk a a, c.IsCycle ∧ c.length ≤ p₁.length + p₂.length ∧
      ∀ w ∈ c.support, w ∈ S := by
  classical
  generalize hL : p₁.length + p₂.length = L
  induction L using Nat.strong_induction_on generalizing u v p₁ p₂ with
  | h L ih =>
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => exact absurd rfl hne
      | cons _ _ =>
        have := SimpleGraph.Walk.Nil.length_eq_zero (SimpleGraph.Walk.isPath_iff_nil.mp hp₂)
        simp at this
    | @cons _ x₁ _ h₁ q₁ =>
      cases p₂ with
      | nil =>
        have := SimpleGraph.Walk.Nil.length_eq_zero (SimpleGraph.Walk.isPath_iff_nil.mp hp₁)
        simp at this
      | @cons _ x₂ _ h₂ q₂ =>
        by_cases hx : x₁ = x₂
        · subst hx
          have hqne : q₁ ≠ q₂ := fun hq => hne (by rw [hq])
          have hlt : q₁.length + q₂.length < L := by
            simp only [SimpleGraph.Walk.length_cons] at hL; omega
          obtain ⟨a, ha, c, hc, hclen, hcsup⟩ := ih (q₁.length + q₂.length) hlt q₁ q₂
            hp₁.of_cons hp₂.of_cons hqne
            (fun w hw => hsup₁ w (List.mem_cons_of_mem _ hw))
            (fun w hw => hsup₂ w (List.mem_cons_of_mem _ hw)) rfl
          refine ⟨a, ha, c, hc, ?_, hcsup⟩
          simp only [SimpleGraph.Walk.length_cons] at hL; omega
        · have hv_q2 : v ∈ q₂.support.toFinset := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₂)
          have hx1_A : x₁ ∈ ({x₁} : Finset V) := Finset.mem_singleton_self x₁
          obtain ⟨x₁'', hx₁'', w', hw'_q2f, r₁', hr₁'p, hr₁'len, hr₁'sup, _, hr₁'B⟩ :=
            exists_minimal_path_between (S := q₁.support.toFinset) (A := {x₁}) (B := q₂.support.toFinset)
              hx1_A hv_q2 q₁ hp₁.of_cons (fun z hz => List.mem_toFinset.mpr hz)
          have hx1''_eq : x₁'' = x₁ := Finset.mem_singleton.mp hx₁''
          subst x₁''
          have hw'_q2 : w' ∈ q₂.support := List.mem_toFinset.mp hw'_q2f
          let p₁' : G.Walk u w' := SimpleGraph.Walk.cons h₁ r₁'
          let r₂' : G.Walk x₂ w' := q₂.takeUntil w' hw'_q2
          let p₂' : G.Walk u w' := SimpleGraph.Walk.cons h₂ r₂'
          have hu_not_q1 : u ∉ q₁.support := by
            have := hp₁.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
            exact this.1
          have hu_not_r1' : u ∉ r₁'.support := fun h => hu_not_q1 (List.mem_toFinset.mp (hr₁'sup u h))
          have hp₁'_path : p₁'.IsPath := SimpleGraph.Walk.IsPath.cons hr₁'p hu_not_r1'
          have hu_not_q2 : u ∉ q₂.support := by
            have := hp₂.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
            exact this.1
          have hu_not_r2' : u ∉ r₂'.support := fun h =>
            hu_not_q2 (SimpleGraph.Walk.support_takeUntil_subset_support q₂ hw'_q2 h)
          have hp₂'_path : p₂'.IsPath :=
            SimpleGraph.Walk.IsPath.cons (hp₂.of_cons.takeUntil hw'_q2) hu_not_r2'
          have hint : ∀ z, z ∈ p₁'.support → z ∈ p₂'.support → z = u ∨ z = w' := by
            intro z hz1 hz2
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz1 hz2
            rcases hz1 with hzu | hz1
            · exact Or.inl hzu
            · rcases hz2 with hzu | hz2
              · exact Or.inl hzu
              · right
                have hz_q2 : z ∈ q₂.support.toFinset :=
                  List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support q₂ hw'_q2 hz2)
                exact hr₁'B z hz1 hz_q2
          have hge3 : 3 ≤ p₁'.length + p₂'.length := by
            have hnot_both : ¬ (r₁'.length = 0 ∧ r₂'.length = 0) := by
              rintro ⟨h01, h02⟩
              exact hx ((eq_of_walk_length_eq_zero r₁' h01).trans (eq_of_walk_length_eq_zero r₂' h02).symm)
            simp only [p₁', p₂', SimpleGraph.Walk.length_cons]
            omega
          have hcyc := isCycle_append_reverse_of_internally_disjoint p₁' p₂' hp₁'_path hp₂'_path hge3 hint
          refine ⟨u, hsup₁ u (SimpleGraph.Walk.start_mem_support _), p₁'.append p₂'.reverse, hcyc, ?_, ?_⟩
          · have hr2'_len : r₂'.length ≤ q₂.length := SimpleGraph.Walk.length_takeUntil_le_length q₂ hw'_q2
            simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
              p₁', p₂', SimpleGraph.Walk.length_cons]
            simp only [SimpleGraph.Walk.length_cons] at hL
            omega
          · intro z hz
            rw [SimpleGraph.Walk.mem_support_append_iff] at hz
            rcases hz with hz | hz
            · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with hzu | hz
              · rw [hzu]; exact hsup₁ u (SimpleGraph.Walk.start_mem_support _)
              · exact hsup₁ z (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hr₁'sup z hz)))
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons,
                List.mem_cons] at hz
              rcases hz with hzu | hz
              · rw [hzu]; exact hsup₂ u (SimpleGraph.Walk.start_mem_support _)
              · exact hsup₂ z (List.mem_cons_of_mem _
                  (SimpleGraph.Walk.support_takeUntil_subset_support q₂ hw'_q2 hz))

/-- `c` is a shortest cycle in `G[S]`. -/
def IsShortestCycleIn (G : SimpleGraph V) (S : Finset V) (v₀ : V) (c : G.Walk v₀ v₀) : Prop :=
  c.IsCycle ∧ (∀ w ∈ c.support, w ∈ S) ∧
    ∀ (u : V) (c' : G.Walk u u), c'.IsCycle → (∀ w ∈ c'.support, w ∈ S) → c.length ≤ c'.length

omit [DecidableEq V] in
/-- Every nonempty induced subgraph `G[S]` with minimum degree `≥ 2` contains a cycle. -/
lemma exists_cycle_of_minDeg_two {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (hdeg : ∀ v ∈ S, 2 ≤ degIn G S v) :
    ∃ u ∈ S, ∃ c : G.Walk u u, c.IsCycle ∧ ∀ w ∈ c.support, w ∈ S := by
  classical
  let P (k : ℕ) : Prop := ∃ u ∈ S, ∃ v ∈ S, ∃ p : G.Walk u v,
    p.IsPath ∧ p.length = k ∧ ∀ w ∈ p.support, w ∈ S
  have hP0 : P 0 := by
    rcases hS with ⟨u, hu⟩
    exact ⟨u, hu, u, hu, .nil, SimpleGraph.Walk.IsPath.nil, rfl, fun w hw => by
      simp at hw; rwa [hw]⟩
  have hP_bdd : ∀ k, P k → k ≤ S.card := by
    rintro k ⟨u, _, v, _, p, hp, rfl, hsup⟩
    have hnd := hp.support_nodup
    have hcard : p.support.toFinset.card = p.support.length := by
      rw [List.toFinset_card_of_nodup hnd]
    have hsub : p.support.toFinset ⊆ S := fun w hw => hsup w (List.mem_toFinset.mp hw)
    have hle := Finset.card_le_card hsub
    rw [hcard, SimpleGraph.Walk.length_support] at hle
    omega
  let valid := (Finset.range (S.card + 1)).filter (fun k => P k)
  have hvalid_ne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image valid id hvalid_ne
  have hk_P : P k := (Finset.mem_filter.mp hk_mem).2
  rcases hk_P with ⟨u, hu, v, hv, p, hp, hplen, hpsup⟩
  have hnbr_in : ∀ w ∈ nbrIn G S v, w ∈ p.support := by
    intro w hw
    rw [mem_nbrIn] at hw
    by_contra hnot
    let q := p.concat hw.2
    have hq_path : q.IsPath := hp.concat hnot hw.2
    have hq_sup : ∀ z ∈ q.support, z ∈ S := by
      intro z hz
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hpsup z hz
      · exact hw.1
    have hPk1 : P (k + 1) := ⟨u, hu, w, hw.1, q, hq_path, by simp [q, hplen], hq_sup⟩
    have hk1_le : k + 1 ≤ S.card := hP_bdd (k + 1) hPk1
    have hk1_mem : k + 1 ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPk1⟩
    have := hk_max (k + 1) hk1_mem
    simp at this
  let pen := p.getVert (k - 1)
  have hex_w : ∃ w ∈ nbrIn G S v, w ≠ pen := by
    by_contra hnone
    push Not at hnone
    have hsub1 : nbrIn G S v ⊆ {pen} := fun w hw => Finset.mem_singleton.mpr (hnone w hw)
    have hle1 : (nbrIn G S v).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
    have hge2 : 2 ≤ (nbrIn G S v).card := hdeg v hv
    omega
  obtain ⟨w, hw_nbr, hw_ne_pen⟩ := hex_w
  have hw_sup : w ∈ p.support := hnbr_in w hw_nbr
  have hadj_vw : G.Adj v w := (mem_nbrIn.mp hw_nbr).2
  let q := p.dropUntil w hw_sup
  have hq_path : q.IsPath := hp.dropUntil hw_sup
  have hq_ge2 : 2 ≤ q.length := by
    have hspec := SimpleGraph.Walk.take_spec p hw_sup
    have hsum : (p.takeUntil w hw_sup).length + q.length = k := by
      rw [← SimpleGraph.Walk.length_append, hspec, hplen]
    have hq_ne0 : q.length ≠ 0 := fun h0 =>
      hadj_vw.ne' (eq_of_walk_length_eq_zero q h0)
    have hq_ne1 : q.length ≠ 1 := by
      intro h1
      have htk : (p.takeUntil w hw_sup).length = k - 1 := by omega
      have : w = pen := by
        dsimp [pen]
        rw [← htk]
        exact (walk_getVert_takeUntil p hw_sup).symm
      exact hw_ne_pen this
    omega
  let e : G.Walk w v := SimpleGraph.Walk.cons hadj_vw.symm .nil
  have he_path : e.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
    (by simp [hadj_vw.ne'])
  have hint : ∀ z, z ∈ e.support → z ∈ q.support → z = w ∨ z = v := by
    intro z hz _
    simp [e] at hz
    exact hz
  have hcyc := isCycle_append_reverse_of_internally_disjoint e q he_path hq_path (by simp [e]; omega) hint
  refine ⟨w, (mem_nbrIn.mp hw_nbr).1, e.append q.reverse, hcyc, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · simp [e] at hz
    rcases hz with rfl | rfl
    · exact (mem_nbrIn.mp hw_nbr).1
    · exact hv
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact hpsup z (SimpleGraph.Walk.support_dropUntil_subset_support p hw_sup hz)

/-- Existence of a shortest cycle in `G[S]` with BFS tree girth bound:
if `S` is nonempty and `∀ v ∈ S, t ≤ degIn G S v` with `3 ≤ t`, then `G[S]` contains a shortest
cycle `c` satisfying `(t - 1)^((c.length - 1) / 2) ≤ |S|`. -/
theorem exists_shortest_cycle_of_minDeg {G : SimpleGraph V} {S : Finset V} {t : ℕ}
    (hS : S.Nonempty) (ht : 3 ≤ t) (hdeg : ∀ v ∈ S, t ≤ degIn G S v) :
    ∃ v₀ ∈ S, ∃ c : G.Walk v₀ v₀,
      IsShortestCycleIn G S v₀ c ∧ ((t - 1 : ℕ) : ℝ) ^ ((c.length - 1) / 2) ≤ (S.card : ℝ) := by
  classical
  have hex : ∃ g : ℕ, ∃ v₀ ∈ S, ∃ c : G.Walk v₀ v₀,
      c.IsCycle ∧ (∀ w ∈ c.support, w ∈ S) ∧ c.length = g := by
    obtain ⟨u, hu, c, hc, hcsup⟩ :=
      exists_cycle_of_minDeg_two (G := G) hS (fun v hv => by have := hdeg v hv; omega)
    exact ⟨c.length, u, hu, c, hc, hcsup, rfl⟩
  let g := Nat.find hex
  obtain ⟨v₀, hv₀, c, hc, hcsup, hclen⟩ := Nat.find_spec hex
  have hmin : IsShortestCycleIn G S v₀ c := by
    refine ⟨hc, hcsup, ?_⟩
    intro u c' hc' hc'sup
    rw [hclen]
    exact Nat.find_min' hex ⟨u, hc'sup u (SimpleGraph.Walk.start_mem_support c'), c', hc', hc'sup, rfl⟩
  refine ⟨v₀, hv₀, c, hmin, ?_⟩
  set r := (c.length - 1) / 2
  have hg3 : 3 ≤ c.length := hc.three_le_length
  have h2r_lt : 2 * r < c.length := by omega
  let L : ℕ → Finset V
    | 0 => {v₀}
    | k + 1 => nbrSet G S (ball G S {v₀} k)
  have hL_sub_ball : ∀ k, L k ⊆ ball G S {v₀} k := by
    intro k
    cases k with
    | zero => exact subset_ball_zero (Finset.singleton_subset_iff.mpr hv₀)
    | succ k => rw [ball_succ]; exact Finset.subset_union_right
  have hL_sub_S : ∀ k, L k ⊆ S := fun k => (hL_sub_ball k).trans (ball_subset_S G S {v₀} k)
  have huniq_parent : ∀ k, k + 1 ≤ r → ∀ y ∈ L (k + 1), (nbrIn G (ball G S {v₀} k) y).card ≤ 1 := by
    intro k hk y hy
    by_contra hgt
    push Not at hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := Finset.one_lt_card.mp hgt
    rw [mem_nbrIn] at hx₁ hx₂
    obtain ⟨a₁, ha₁, p₁, hp₁, hlen₁, hsup₁⟩ := (mem_ball_iff_exists_path G S {v₀} k x₁).mp hx₁.1
    obtain ⟨a₂, ha₂, p₂, hp₂, hlen₂, hsup₂⟩ := (mem_ball_iff_exists_path G S {v₀} k x₂).mp hx₂.1
    have ha₁_eq : a₁ = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₁).1
    have ha₂_eq : a₂ = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₂).1
    subst a₁; subst a₂
    have hy_not_ball : y ∉ ball G S {v₀} k := (mem_nbrSet.mp hy).2.1
    have hy_not_p1 : y ∉ p₁.support := by
      intro hyp
      have : y ∈ ball G S {v₀} k := (mem_ball_iff_exists_path G S {v₀} k y).mpr
        ⟨v₀, ha₁, p₁.takeUntil y hyp, hp₁.takeUntil hyp,
          (SimpleGraph.Walk.length_takeUntil_le_length p₁ hyp).trans hlen₁,
          fun w hw => hsup₁ w (SimpleGraph.Walk.support_takeUntil_subset_support p₁ hyp hw)⟩
      exact hy_not_ball this
    have hy_not_p2 : y ∉ p₂.support := by
      intro hyp
      have : y ∈ ball G S {v₀} k := (mem_ball_iff_exists_path G S {v₀} k y).mpr
        ⟨v₀, ha₂, p₂.takeUntil y hyp, hp₂.takeUntil hyp,
          (SimpleGraph.Walk.length_takeUntil_le_length p₂ hyp).trans hlen₂,
          fun w hw => hsup₂ w (SimpleGraph.Walk.support_takeUntil_subset_support p₂ hyp hw)⟩
      exact hy_not_ball this
    let q₁ : G.Walk v₀ y := p₁.concat hx₁.2.symm
    let q₂ : G.Walk v₀ y := p₂.concat hx₂.2.symm
    have hq_ne : q₁ ≠ q₂ := by
      intro heq
      have hrev : q₁.reverse = q₂.reverse := congrArg SimpleGraph.Walk.reverse heq
      have h1 : q₁.reverse.getVert 1 = x₁ := by simp [q₁]
      have h2 : q₂.reverse.getVert 1 = x₂ := by simp [q₂]
      exact hne12 (h1.symm.trans ((congrArg (fun w => w.getVert 1) hrev).trans h2))
    have hyS : y ∈ S := (mem_nbrSet.mp hy).1
    have hq1_sup : ∀ w ∈ q₁.support, w ∈ S := fun w hw => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl; exact hsup₁ w hw; exact hyS
    have hq2_sup : ∀ w ∈ q₂.support, w ∈ S := fun w hw => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl; exact hsup₂ w hw; exact hyS
    obtain ⟨a, _, c', hc', hc'len, hc'sup⟩ := exists_cycle_of_two_distinct_paths q₁ q₂
      (hp₁.concat hy_not_p1 hx₁.2.symm) (hp₂.concat hy_not_p2 hx₂.2.symm) hq_ne hq1_sup hq2_sup
    have hle := hmin.2.2 a c' hc' hc'sup
    simp only [q₁, q₂, SimpleGraph.Walk.length_concat] at hc'len
    omega
  have hno_edge_same : ∀ k, 1 ≤ k → k + 1 ≤ r → ∀ x ∈ L k, ∀ y ∈ L k, ¬ G.Adj x y := by
    intro k hk1 hkr x hx y hy hadj
    obtain ⟨a₁, ha₁, p₁, hp₁, hlen₁, hsup₁⟩ := (mem_ball_iff_exists_path G S {v₀} k x).mp (hL_sub_ball k hx)
    obtain ⟨a₂, ha₂, p₂, hp₂, hlen₂, hsup₂⟩ := (mem_ball_iff_exists_path G S {v₀} k y).mp (hL_sub_ball k hy)
    have ha₁_eq : a₁ = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₁).1
    have ha₂_eq : a₂ = v₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₂).1
    subst a₁; subst a₂
    have hy_not_p1 : y ∉ p₁.support := by
      intro hyp
      have hxy : y ≠ x := hadj.ne'
      have hlt : (p₁.takeUntil y hyp).length < p₁.length := by
        have h1 := SimpleGraph.Walk.take_spec p₁ hyp
        have h2 : (p₁.takeUntil y hyp).length + (p₁.dropUntil y hyp).length = p₁.length := by
          rw [← SimpleGraph.Walk.length_append, h1]
        have hpos : 0 < (p₁.dropUntil y hyp).length := by
          by_contra h0
          exact hxy (eq_of_walk_length_eq_zero (p₁.dropUntil y hyp) (by omega))
        omega
      have hy_ball : y ∈ ball G S {v₀} (k - 1) := (mem_ball_iff_exists_path G S {v₀} (k - 1) y).mpr
        ⟨v₀, ha₁, p₁.takeUntil y hyp, hp₁.takeUntil hyp, by omega,
          fun w hw => hsup₁ w (SimpleGraph.Walk.support_takeUntil_subset_support p₁ hyp hw)⟩
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact (mem_nbrSet.mp hy).2.1 hy_ball
    let q₁ : G.Walk v₀ y := p₁.concat hadj
    have hq1_len : q₁.length = p₁.length + 1 := SimpleGraph.Walk.length_concat p₁ hadj
    have hp1_eq : p₁.length = k := by
      by_contra hne
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hx_ball : x ∈ ball G S {v₀} k' := (mem_ball_iff_exists_path G S {v₀} k' x).mpr
        ⟨v₀, ha₁, p₁, hp₁, by omega, hsup₁⟩
      exact (mem_nbrSet.mp hx).2.1 hx_ball
    have hq_ne : q₁ ≠ p₂ := fun heq => by
      have := congrArg SimpleGraph.Walk.length heq
      omega
    have hyS : y ∈ S := hL_sub_S k hy
    have hq1_sup : ∀ w ∈ q₁.support, w ∈ S := fun w hw => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl; exact hsup₁ w hw; exact hyS
    obtain ⟨a, _, c', hc', hc'len, hc'sup⟩ := exists_cycle_of_two_distinct_paths q₁ p₂
      (hp₁.concat hy_not_p1 hadj) hp₂ hq_ne hq1_sup hsup₂
    have hle := hmin.2.2 a c' hc' hc'sup
    omega
  have hLk_ge : ∀ k ≤ r, (t - 1) ^ k ≤ (L k).card := by
    intro k hk
    induction k with
    | zero => simp [L]
    | succ k ih =>
      cases k with
      | zero =>
        have hsub : nbrIn G S v₀ ⊆ L (0 + 1) := by
          intro w hw
          rw [mem_nbrIn] at hw
          dsimp [L]
          rw [mem_nbrSet]
          refine ⟨hw.1, ?_, v₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v₀, hv₀⟩, hw.2⟩
          simp only [Finset.mem_inter, Finset.mem_singleton]
          rintro ⟨h, _⟩
          exact hw.2.ne' h
        have h1 : t ≤ (nbrIn G S v₀).card := hdeg v₀ hv₀
        have h2 := Finset.card_le_card hsub
        rw [pow_one]
        omega
      | succ k =>
        have hk_le : k + 1 ≤ r := by omega
        have hchild_ge : ∀ x ∈ L (k + 1), t - 1 ≤ (nbrIn G (L (k + 2)) x).card := by
          intro x hx
          have hxS : x ∈ S := hL_sub_S (k + 1) hx
          have hcov : nbrIn G S x ⊆ nbrIn G (ball G S {v₀} k) x ∪ nbrIn G (L (k + 2)) x := by
            intro y hy
            rw [mem_nbrIn] at hy
            rw [Finset.mem_union, mem_nbrIn, mem_nbrIn]
            by_cases hy_b : y ∈ ball G S {v₀} k
            · exact Or.inl ⟨hy_b, hy.2⟩
            · right
              refine ⟨?_, hy.2⟩
              dsimp [L]
              rw [mem_nbrSet]
              refine ⟨hy.1, ?_, x, hL_sub_ball (k + 1) hx, hy.2⟩
              rw [ball_succ, Finset.mem_union]
              rintro (hyb | hyl)
              · exact hy_b hyb
              · exact hno_edge_same (k + 1) (by omega) hk x hx y hyl hy.2
          have h1 := (hdeg x hxS).trans ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _))
          have h2 := huniq_parent k (by omega) x hx
          omega
        have hdisj : Set.PairwiseDisjoint (L (k + 1) : Set V) (fun x => nbrIn G (L (k + 2)) x) := by
          intro x₁ hx₁ x₂ hx₂ hne12
          change Disjoint (nbrIn G (L (k + 2)) x₁) (nbrIn G (L (k + 2)) x₂)
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          rw [mem_nbrIn] at hy₁ hy₂
          have h2 : ({x₁, x₂} : Finset V) ⊆ nbrIn G (ball G S {v₀} (k + 1)) y := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_nbrIn]
            rcases hz with rfl | rfl
            · exact ⟨hL_sub_ball (k + 1) hx₁, hy₁.2.symm⟩
            · exact ⟨hL_sub_ball (k + 1) hx₂, hy₂.2.symm⟩
          have hc2 : 2 ≤ (nbrIn G (ball G S {v₀} (k + 1)) y).card := by
            have := Finset.card_le_card h2
            rwa [Finset.card_pair hne12] at this
          have hc1 := huniq_parent (k + 1) hk y hy₁.1
          omega
        have hbi_sub : (L (k + 1)).biUnion (fun x => nbrIn G (L (k + 2)) x) ⊆ L (k + 2) := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨x, _, hxy⟩
          exact (mem_nbrIn.mp hxy).1
        have hsum_le : ∑ x ∈ L (k + 1), (nbrIn G (L (k + 2)) x).card ≤ (L (k + 2)).card := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hbi_sub
        have hmul_le : (L (k + 1)).card * (t - 1) ≤ (L (k + 2)).card := by
          calc (L (k + 1)).card * (t - 1)
              = ∑ _x ∈ L (k + 1), (t - 1) := by simp
            _ ≤ ∑ x ∈ L (k + 1), (nbrIn G (L (k + 2)) x).card := Finset.sum_le_sum hchild_ge
            _ ≤ (L (k + 2)).card := hsum_le
        have hih := ih hk_le
        calc (t - 1) ^ (k + 2) = (t - 1) ^ (k + 1) * (t - 1) := by ring
          _ ≤ (L (k + 1)).card * (t - 1) := Nat.mul_le_mul_right _ hih
          _ ≤ (L (k + 2)).card := hmul_le
  have hfinal : (t - 1) ^ r ≤ S.card := (hLk_ge r le_rfl).trans (Finset.card_le_card (hL_sub_S r))
  exact_mod_cast hfinal

omit [DecidableEq V] in
/-- Vertices `c.getVert 0, ..., c.getVert (c.length - 1)` of a cycle `c` are pairwise distinct. -/
lemma cycle_getVert_inj {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length) (heq : c.getVert i = c.getVert j) :
    i = j := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_sup : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, hlen_sup]; omega
  have htail_get : ∀ k (hk : k < c.length), c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
  have hget_last : c.getVert c.length = c.getVert 0 := by
    simp [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · rw [hi0, hj0]
  · subst hi0
    have h1 : c.support.tail[c.length - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [htail_get (c.length - 1) (by omega), htail_get (j - 1) (by omega)]
      have hlen_pos : 0 < c.length := by have := hc.three_le_length; omega
      rw [Nat.sub_add_cancel hlen_pos, Nat.sub_add_cancel (by omega : 1 ≤ j), hget_last, heq]
    have := (List.Nodup.getElem_inj_iff hnd).mp h1
    omega
  · subst hj0
    have h1 : c.support.tail[i - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
      rw [htail_get (i - 1) (by omega), htail_get (c.length - 1) (by omega)]
      have hlen_pos : 0 < c.length := by have := hc.three_le_length; omega
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel hlen_pos, hget_last, heq]
    have := (List.Nodup.getElem_inj_iff hnd).mp h1
    omega
  · have h1 : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [htail_get (i - 1) (by omega), htail_get (j - 1) (by omega),
          Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.sub_add_cancel (by omega : 1 ≤ j), heq]
    have := (List.Nodup.getElem_inj_iff hnd).mp h1
    omega

omit [DecidableEq V] in
/-- Every vertex in `c.support` is `c.getVert k` for some `k < c.length` (when `c.IsCycle`). -/
lemma mem_cycle_support_iff {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {w : V} : w ∈ c.support ↔ ∃ k < c.length, c.getVert k = w := by
  constructor
  · intro hw
    rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨k, hk, rfl⟩
    rw [SimpleGraph.Walk.length_support] at hk
    by_cases hlt : k < c.length
    · exact ⟨k, hlt, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)⟩
    · have hkeq : k = c.length := by omega
      subst hkeq
      refine ⟨0, by have := hc.three_le_length; omega, ?_⟩
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem c le_rfl,
          SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · rintro ⟨k, hk, rfl⟩
    exact SimpleGraph.Walk.getVert_mem_support c k

/-- For `i < c.length` on a cycle `c`, `(c.takeUntil (c.getVert i) _).length = i`. -/
lemma cycle_takeUntil_length {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {i : ℕ} (hi : i < c.length) :
    (c.takeUntil (c.getVert i) (SimpleGraph.Walk.getVert_mem_support c i)).length = i := by
  set k := (c.takeUntil (c.getVert i) (SimpleGraph.Walk.getVert_mem_support c i)).length
  have hget : c.getVert k = c.getVert i :=
    walk_getVert_takeUntil c (SimpleGraph.Walk.getVert_mem_support c i)
  have hle : k ≤ c.length := SimpleGraph.Walk.length_takeUntil_le_length c _
  by_cases hlt : k < c.length
  · exact cycle_getVert_inj hc hlt hi hget
  · have hkeq : k = c.length := by omega
    have h0eq : c.getVert 0 = c.getVert i := by
      calc c.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero c
        _ = c.getVert c.length := (SimpleGraph.Walk.getVert_length c).symm
        _ = c.getVert k := by rw [hkeq]
        _ = c.getVert i := hget
    have hi0 : i = 0 := (cycle_getVert_inj hc (by omega) hi h0eq).symm
    subst hi0
    dsimp [k]
    cases c with
    | nil => rfl
    | cons _ _ => simp [SimpleGraph.Walk.takeUntil]; rfl

/-- Splitting a cycle `c` at `u = c.getVert i` and `w = c.getVert j` (`0 ≤ i < j < c.length`)
into two internally disjoint paths `arc₁, arc₂ : G.Walk u w` of lengths `j - i` and
`c.length - (j - i)` whose supports lie in `c.support` and together cover `c.support`. -/
lemma cycle_arcs {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {i j : ℕ} (hij : i < j) (hj : j < c.length) :
    ∃ (arc₁ arc₂ : G.Walk (c.getVert i) (c.getVert j)),
      arc₁.IsPath ∧ arc₂.IsPath ∧
      arc₁.length = j - i ∧ arc₂.length = c.length - (j - i) ∧
      (∀ z ∈ arc₁.support, z ∈ c.support) ∧
      (∀ z ∈ arc₂.support, z ∈ c.support) ∧
      (∀ z ∈ arc₁.support, z ∈ arc₂.support → z = c.getVert i ∨ z = c.getVert j) ∧
      (∀ z ∈ c.support, z ∈ arc₁.support ∨ z ∈ arc₂.support) := by
  have hi : i < c.length := lt_trans hij hj
  have hu_mem : c.getVert i ∈ c.support := SimpleGraph.Walk.getVert_mem_support c i
  let A := c.takeUntil (c.getVert i) hu_mem
  let B := c.dropUntil (c.getVert i) hu_mem
  have hAB : A.append B = c := SimpleGraph.Walk.take_spec c hu_mem
  have hAlen : A.length = i := cycle_takeUntil_length hc hi
  have hBlen : B.length = c.length - i := by
    have : A.length + B.length = c.length := by rw [← SimpleGraph.Walk.length_append, hAB]
    omega
  have hBget : ∀ k ≤ c.length - i, B.getVert k = c.getVert (i + k) := by
    intro k hk
    have h1 := SimpleGraph.Walk.getVert_append A B (i + k)
    rw [hAB, hAlen] at h1
    rw [if_neg (by omega : ¬ (i + k < i))] at h1
    simpa [Nat.add_sub_cancel_left] using h1.symm
  have hAget : ∀ k ≤ i, A.getVert k = c.getVert k := by
    intro k hk
    by_cases hlt : k < i
    · have h1 := SimpleGraph.Walk.getVert_append A B k
      rw [hAB, hAlen, if_pos hlt] at h1
      exact h1.symm
    · have hkeq : k = i := by omega
      have h1 : A.getVert k = A.getVert A.length := by rw [hAlen, hkeq]
      rw [h1, SimpleGraph.Walk.getVert_length, hkeq]
  have hw_in_B : c.getVert j ∈ B.support := by
    have := SimpleGraph.Walk.getVert_mem_support B (j - i)
    rwa [hBget (j - i) (by omega), Nat.add_sub_cancel' hij.le] at this
  let arc₁ := B.takeUntil (c.getVert j) hw_in_B
  let D := B.dropUntil (c.getVert j) hw_in_B
  have hBD : arc₁.append D = B := SimpleGraph.Walk.take_spec B hw_in_B
  have harc1_len : arc₁.length = j - i := by
    set k := arc₁.length
    have hk_le : k ≤ B.length := SimpleGraph.Walk.length_takeUntil_le_length B hw_in_B
    have hk_get : c.getVert (i + k) = c.getVert j := by
      rw [← hBget k (by omega)]
      exact walk_getVert_takeUntil B hw_in_B
    by_cases hlt : i + k < c.length
    · have := cycle_getVert_inj hc hlt hj hk_get
      omega
    · have hEq : i + k = c.length := by omega
      have h0eq : c.getVert 0 = c.getVert j := by
        calc c.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero c
          _ = c.getVert c.length := (SimpleGraph.Walk.getVert_length c).symm
          _ = c.getVert (i + k) := by rw [hEq]
          _ = c.getVert j := hk_get
      have := cycle_getVert_inj hc (by have := hc.three_le_length; omega) hj h0eq
      omega
  have hDlen : D.length = c.length - j := by
    have : arc₁.length + D.length = B.length := by rw [← SimpleGraph.Walk.length_append, hBD]
    omega
  have harc1_get : ∀ k ≤ j - i, arc₁.getVert k = c.getVert (i + k) := by
    intro k hk
    by_cases hlt : k < j - i
    · have h1 := SimpleGraph.Walk.getVert_append arc₁ D k
      rw [hBD, harc1_len, if_pos hlt] at h1
      rw [← h1, hBget k (by omega)]
    · have hkeq : k = j - i := by omega
      have h1 : arc₁.getVert k = arc₁.getVert arc₁.length := by rw [harc1_len, hkeq]
      rw [h1, SimpleGraph.Walk.getVert_length, hkeq, Nat.add_sub_cancel' hij.le]
  have hDget : ∀ k ≤ c.length - j, D.getVert k = c.getVert (j + k) := by
    intro k hk
    have h1 := SimpleGraph.Walk.getVert_append arc₁ D ((j - i) + k)
    rw [hBD, harc1_len, if_neg (by omega : ¬ ((j - i) + k < j - i))] at h1
    rw [Nat.add_sub_cancel_left] at h1
    rw [← h1, hBget ((j - i) + k) (by omega)]
    congr 1; omega
  let P₂ := D.append A
  let arc₂ := P₂.reverse
  have hP2_len : P₂.length = c.length - (j - i) := by
    simp only [P₂, SimpleGraph.Walk.length_append, hDlen, hAlen]; omega
  have hP2_idx : ∀ k ≤ P₂.length,
      (k < c.length - j ∧ P₂.getVert k = c.getVert (j + k)) ∨
      (c.length - j ≤ k ∧ P₂.getVert k = c.getVert (k - (c.length - j))) := by
    intro k hk
    have h1 := SimpleGraph.Walk.getVert_append D A k
    rw [hDlen] at h1
    by_cases hlt : k < c.length - j
    · left
      rw [if_pos hlt] at h1
      exact ⟨hlt, by dsimp [P₂]; rw [h1, hDget k (by omega)]⟩
    · right
      rw [if_neg hlt] at h1
      exact ⟨by omega, by dsimp [P₂]; rw [h1, hAget (k - (c.length - j)) (by omega)]⟩
  have harc1_path : arc₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro a b heq
    have hsup_len := SimpleGraph.Walk.length_support arc₁
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have ha : a.val ≤ j - i := by omega
    have hb : b.val ≤ j - i := by omega
    have ha' := SimpleGraph.Walk.getVert_eq_support_getElem arc₁ (by omega : a.val ≤ arc₁.length)
    have hb' := SimpleGraph.Walk.getVert_eq_support_getElem arc₁ (by omega : b.val ≤ arc₁.length)
    have hget : arc₁.getVert a.val = arc₁.getVert b.val := by rw [ha', hb']; exact heq
    rw [harc1_get a.val ha, harc1_get b.val hb] at hget
    have hab := cycle_getVert_inj hc (by omega) (by omega) hget
    exact Fin.ext (by omega)
  have hP2_path : P₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro a b heq
    have hsup_len := SimpleGraph.Walk.length_support P₂
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have ha : a.val ≤ P₂.length := by omega
    have hb : b.val ≤ P₂.length := by omega
    have ha' := SimpleGraph.Walk.getVert_eq_support_getElem P₂ ha
    have hb' := SimpleGraph.Walk.getVert_eq_support_getElem P₂ hb
    have hget : P₂.getVert a.val = P₂.getVert b.val := by rw [ha', hb']; exact heq
    rcases hP2_idx a.val ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases hP2_idx b.val hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rw [ha2, hb2] at hget
      have := cycle_getVert_inj hc (by omega) (by omega) hget
      exact Fin.ext (by omega)
    · rw [ha2, hb2] at hget
      have := cycle_getVert_inj hc (by omega) (by omega) hget
      omega
    · rw [ha2, hb2] at hget
      have := cycle_getVert_inj hc (by omega) (by omega) hget
      omega
    · rw [ha2, hb2] at hget
      have := cycle_getVert_inj hc (by omega) (by omega) hget
      exact Fin.ext (by omega)
  refine ⟨arc₁, arc₂, harc1_path, hP2_path.reverse, harc1_len, by simp [arc₂, hP2_len], ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact SimpleGraph.Walk.support_dropUntil_subset_support c hu_mem
      (SimpleGraph.Walk.support_takeUntil_subset_support B hw_in_B hz)
  · intro z hz
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact SimpleGraph.Walk.support_dropUntil_subset_support c hu_mem
        (SimpleGraph.Walk.support_dropUntil_subset_support B hw_in_B hz)
    · exact SimpleGraph.Walk.support_takeUntil_subset_support c hu_mem hz
  · intro z hz1 hz2
    rw [List.mem_iff_getElem] at hz1
    rcases hz1 with ⟨a, ha, rfl⟩
    rw [SimpleGraph.Walk.length_support, harc1_len] at ha
    have hz1_eq : arc₁.support[a] = c.getVert (i + a) := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem arc₁ (by omega), harc1_get a (by omega)]
    rw [hz1_eq] at hz2 ⊢
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, List.mem_iff_getElem] at hz2
    rcases hz2 with ⟨b, hb, hbeq⟩
    rw [SimpleGraph.Walk.length_support, hP2_len] at hb
    have hget : P₂.getVert b = c.getVert (i + a) := by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem P₂ (by omega)]; exact hbeq
    rcases hP2_idx b (by omega) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rw [hb2] at hget
      have hidx := cycle_getVert_inj hc (by omega) (by omega) hget
      right; congr 1; omega
    · rw [hb2] at hget
      have hidx := cycle_getVert_inj hc (by omega) (by omega) hget
      left; congr 1; omega
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := (mem_cycle_support_iff hc).mp hz
    by_cases h1 : i ≤ k ∧ k ≤ j
    · left
      rw [show k = i + (k - i) by omega, ← harc1_get (k - i) (by omega)]
      exact SimpleGraph.Walk.getVert_mem_support arc₁ (k - i)
    · right
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      by_cases h2 : j ≤ k
      · have : c.getVert k = P₂.getVert (k - j) := by
          rcases hP2_idx (k - j) (by omega) with ⟨_, heq⟩ | ⟨hge, _⟩
          · rw [heq]; congr 1; omega
          · omega
        rw [this]; exact SimpleGraph.Walk.getVert_mem_support P₂ (k - j)
      · have hk_lt_i : k < i := by omega
        have : c.getVert k = P₂.getVert ((c.length - j) + k) := by
          rcases hP2_idx ((c.length - j) + k) (by omega) with ⟨hlt, _⟩ | ⟨_, heq⟩
          · omega
          · rw [heq]; congr 1; omega
        rw [this]; exact SimpleGraph.Walk.getVert_mem_support P₂ ((c.length - j) + k)

/-- Cycle distance on `ℤ / g ℤ` for indices `i, j < g`. -/
def cycDist (g i j : ℕ) : ℕ :=
  min (if i ≤ j then j - i else i - j) (g - (if i ≤ j then j - i else i - j))

lemma cycDist_symm (g i j : ℕ) : cycDist g i j = cycDist g j i := by
  dsimp [cycDist]; split_ifs <;> omega

lemma cycDist_self (g i : ℕ) : cycDist g i i = 0 := by
  simp [cycDist]

lemma cycDist_triangle (g i j k : ℕ) (hi : i < g) (hj : j < g) (hk : k < g) :
    cycDist g i k ≤ cycDist g i j + cycDist g j k := by
  dsimp [cycDist]
  split_ifs <;> omega

/-- For a shortest cycle `c` in `G[S]`, any path in `S` between `c.getVert i` and `c.getVert j`
has length at least `cycDist c.length i j`. -/
lemma cycDist_le_path_length {G : SimpleGraph V} {S : Finset V} {v₀ : V} {c : G.Walk v₀ v₀}
    (hmin : IsShortestCycleIn G S v₀ c) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (p : G.Walk (c.getVert i) (c.getVert j)) (hp : p.IsPath) (hsup : ∀ w ∈ p.support, w ∈ S) :
    cycDist c.length i j ≤ p.length := by
  generalize hL : p.length = L
  induction L using Nat.strong_induction_on generalizing i j p with
  | h L ih =>
    by_cases hij : i = j
    · subst hij; rw [cycDist_self]; omega
    by_cases hint_C : ∃ w ∈ p.support, w ∈ c.support ∧ w ≠ c.getVert i ∧ w ≠ c.getVert j
    · rcases hint_C with ⟨w, hwp, hwc, hwi, hwj⟩
      obtain ⟨k, hk, rfl⟩ := (mem_cycle_support_iff hmin.1).mp hwc
      let p₁ := p.takeUntil (c.getVert k) hwp
      let p₂ := p.dropUntil (c.getVert k) hwp
      have hspec := SimpleGraph.Walk.take_spec p hwp
      have hsum : p₁.length + p₂.length = L := by rw [← SimpleGraph.Walk.length_append, hspec, hL]
      have hp1_pos : 0 < p₁.length := by
        by_contra h0
        exact hwi.symm (eq_of_walk_length_eq_zero p₁ (by omega))
      have hp2_pos : 0 < p₂.length := by
        by_contra h0
        exact hwj (eq_of_walk_length_eq_zero p₂ (by omega))
      have h1 := ih p₁.length (by omega) hi hk p₁ (hp.takeUntil hwp)
        (fun z hz => hsup z (SimpleGraph.Walk.support_takeUntil_subset_support p hwp hz)) rfl
      have h2 := ih p₂.length (by omega) hk hj p₂ (hp.dropUntil hwp)
        (fun z hz => hsup z (SimpleGraph.Walk.support_dropUntil_subset_support p hwp hz)) rfl
      have htri := cycDist_triangle c.length i k j hi hk hj
      omega
    · push Not at hint_C
      suffices hlt_case : ∀ {a b : ℕ} (ha : a < c.length) (hb : b < c.length), a < b →
          ∀ (q : G.Walk (c.getVert a) (c.getVert b)), q.IsPath → (∀ w ∈ q.support, w ∈ S) →
          (∀ w ∈ q.support, w ∈ c.support → w = c.getVert a ∨ w = c.getVert b) →
          cycDist c.length a b ≤ q.length by
        by_cases hlt : i < j
        · rw [← hL]
          exact hlt_case hi hj hlt p hp hsup (fun w hwp hwc => by
            by_cases h1 : w = c.getVert i
            · exact Or.inl h1
            · exact Or.inr (hint_C w hwp hwc h1))
        · rw [cycDist_symm, ← hL]
          have := hlt_case hj hi (by omega) p.reverse hp.reverse
            (fun w hw => hsup w (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw))
            (fun w hwp hwc => by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwp
              by_cases h1 : w = c.getVert i
              · exact Or.inr h1
              · exact Or.inl (hint_C w hwp hwc h1))
          simpa using this
      intro a b ha hb hab q hq hqsup hqint
      obtain ⟨arc₁, arc₂, harc1p, harc2p, harc1len, harc2len, harc1sup, harc2sup, _, _⟩ :=
        cycle_arcs hmin.1 hab hb
      have hex_arc : ∃ arc : G.Walk (c.getVert a) (c.getVert b),
          arc.IsPath ∧ arc.length = cycDist c.length a b ∧ ∀ w ∈ arc.support, w ∈ c.support := by
        by_cases hle : b - a ≤ c.length - (b - a)
        · refine ⟨arc₁, harc1p, ?_, harc1sup⟩
          rw [harc1len]; dsimp [cycDist]; rw [if_pos hab.le]; omega
        · refine ⟨arc₂, harc2p, ?_, harc2sup⟩
          rw [harc2len]; dsimp [cycDist]; rw [if_pos hab.le]; omega
      obtain ⟨arc, harcp, harclen, harcsup⟩ := hex_arc
      have hcd_le_half : 2 * cycDist c.length a b ≤ c.length := by
        dsimp [cycDist]; rw [if_pos hab.le]; omega
      have hcd_pos : 1 ≤ cycDist c.length a b := by
        dsimp [cycDist]; rw [if_pos hab.le]; omega
      have hq_pos : 1 ≤ q.length := by
        by_contra h0
        have := cycle_getVert_inj hmin.1 ha hb (eq_of_walk_length_eq_zero q (by omega))
        omega
      by_cases hsum3 : 3 ≤ q.length + arc.length
      · have hcyc := isCycle_append_reverse_of_internally_disjoint q arc hq harcp hsum3
          (fun w hwq hwa => hqint w hwq (harcsup w hwa))
        have hcsup : ∀ w ∈ (q.append arc.reverse).support, w ∈ S := fun w hw => by
          rw [SimpleGraph.Walk.mem_support_append_iff] at hw
          rcases hw with hw | hw
          · exact hqsup w hw
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
            exact hmin.2.1 w (harcsup w hw)
        have hmin_le := hmin.2.2 (c.getVert a) (q.append arc.reverse) hcyc hcsup
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hmin_le
        omega
      · omega

/-- For any shortest cycle `c` in `G[S]`, any vertex `v ∈ S`, and any radius `r`,
at most `4 * r + 1` vertices of `ball G S {v} r` lie on `c`. -/
theorem card_ball_inter_shortest_cycle {G : SimpleGraph V} {S : Finset V} {v₀ : V} {c : G.Walk v₀ v₀}
    (hmin : IsShortestCycleIn G S v₀ c) (v : V) (r : ℕ) :
    (ball G S {v} r ∩ c.support.toFinset).card ≤ 4 * r + 1 := by
  classical
  set A := ball G S {v} r ∩ c.support.toFinset
  by_cases hA : A.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hA
    have hu₀_c : u₀ ∈ c.support := List.mem_toFinset.mp (Finset.mem_inter.mp hu₀).2
    obtain ⟨i₀, hi₀, rfl⟩ := (mem_cycle_support_iff hmin.1).mp hu₀_c
    set g := c.length
    have hg_pos : 0 < g := by have := hmin.1.three_le_length; omega
    let f1 : ℕ → V := fun k => c.getVert ((i₀ + k) % g)
    let f2 : ℕ → V := fun k => c.getVert ((i₀ + g - k % g) % g)
    have hcov : A ⊆ (Finset.range (2 * r + 1)).image f1 ∪ (Finset.Icc 1 (2 * r)).image f2 := by
      intro w hw
      have hw_ball : w ∈ ball G S {v} r := (Finset.mem_inter.mp hw).1
      have hw_c : w ∈ c.support := List.mem_toFinset.mp (Finset.mem_inter.mp hw).2
      obtain ⟨i, hi, rfl⟩ := (mem_cycle_support_iff hmin.1).mp hw_c
      obtain ⟨a₁, ha₁, p₁, _, hlen₁, hsup₁⟩ :=
        (mem_ball_iff_exists_path G S {v} r (c.getVert i₀)).mp (Finset.mem_inter.mp hu₀).1
      obtain ⟨a₂, ha₂, p₂, _, hlen₂, hsup₂⟩ :=
        (mem_ball_iff_exists_path G S {v} r (c.getVert i)).mp hw_ball
      have ha₁_v : a₁ = v := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₁).1
      have ha₂_v : a₂ = v := Finset.mem_singleton.mp (Finset.mem_inter.mp ha₂).1
      subst a₁; subst a₂
      let q := (p₁.reverse.append p₂).bypass
      have hq_len : q.length ≤ 2 * r := by
        calc q.length ≤ (p₁.reverse.append p₂).length := SimpleGraph.Walk.length_bypass_le_length _
          _ = p₁.length + p₂.length := by simp
          _ ≤ r + r := Nat.add_le_add hlen₁ hlen₂
          _ = 2 * r := by omega
      have hq_sup : ∀ z ∈ q.support, z ∈ S := fun z hz => by
        have hz' := SimpleGraph.Walk.support_bypass_subset_support _ hz
        rw [SimpleGraph.Walk.mem_support_append_iff] at hz'
        rcases hz' with hz1 | hz2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz1
          exact hsup₁ z hz1
        · exact hsup₂ z hz2
      have hdist : cycDist g i₀ i ≤ 2 * r :=
        (cycDist_le_path_length hmin hi₀ hi q (SimpleGraph.Walk.bypass_isPath _) hq_sup).trans hq_len
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      dsimp [cycDist] at hdist
      by_cases hle : i₀ ≤ i
      · rw [if_pos hle] at hdist
        by_cases hsmall : i - i₀ ≤ 2 * r
        · left
          refine ⟨i - i₀, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp [f1]; congr 1
          rw [Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hi]
        · right
          have hwrap : g - (i - i₀) ≤ 2 * r := by omega
          have hwrap_pos : 1 ≤ g - (i - i₀) := by omega
          refine ⟨g - (i - i₀), Finset.mem_Icc.mpr ⟨hwrap_pos, hwrap⟩, ?_⟩
          dsimp [f2]; congr 1
          have hmod : (g - (i - i₀)) % g = g - (i - i₀) := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have heq : i₀ + g - (g - (i - i₀)) = i := by omega
          rw [heq, Nat.mod_eq_of_lt hi]
      · rw [if_neg hle] at hdist
        by_cases hsmall : i₀ - i ≤ 2 * r
        · right
          refine ⟨i₀ - i, Finset.mem_Icc.mpr ⟨by omega, hsmall⟩, ?_⟩
          dsimp [f2]; congr 1
          have hmod : (i₀ - i) % g = i₀ - i := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have heq : i₀ + g - (i₀ - i) = i + g := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · left
          have hwrap : g - (i₀ - i) ≤ 2 * r := by omega
          refine ⟨g - (i₀ - i), Finset.mem_range.mpr (by omega), ?_⟩
          dsimp [f1]; congr 1
          have heq : i₀ + (g - (i₀ - i)) = i + g := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    calc A.card ≤ ((Finset.range (2 * r + 1)).image f1 ∪ (Finset.Icc 1 (2 * r)).image f2).card :=
          Finset.card_le_card hcov
      _ ≤ ((Finset.range (2 * r + 1)).image f1).card + ((Finset.Icc 1 (2 * r)).image f2).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.range (2 * r + 1)).card + (Finset.Icc 1 (2 * r)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = (2 * r + 1) + (2 * r) := by simp
      _ = 4 * r + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty]; omega

/-- Splitting an even cycle `c` of length `2 * ℓ₀` into two distinct vertices `x₃, x₄ ∈ V(c)`
connected by internally disjoint paths `R₁, R₂` inside `V(c)` of lengths `ℓ₀ - 1` and `ℓ₀ + 1`. -/
lemma cycSplit_even {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀}
    (hc : c.IsCycle) {ℓ₀ : ℕ} (hlen : c.length = 2 * ℓ₀) :
    ∃ x₃ ∈ c.support, ∃ x₄ ∈ c.support, x₃ ≠ x₄ ∧
      ∃ (R₁ R₂ : G.Walk x₃ x₄),
        R₁.IsPath ∧ R₂.IsPath ∧
        R₁.length = ℓ₀ - 1 ∧ R₂.length = ℓ₀ + 1 ∧
        (∀ z ∈ R₁.support, z ∈ c.support) ∧
        (∀ z ∈ R₂.support, z ∈ c.support) ∧
        (∀ z ∈ R₁.support, z ∈ R₂.support → z = x₃ ∨ z = x₄) := by
  have hg3 : 3 ≤ c.length := hc.three_le_length
  have hℓ₀_ge2 : 2 ≤ ℓ₀ := by omega
  obtain ⟨R₁, R₂, hR1p, hR2p, hR1len, hR2len, hR1sup, hR2sup, hint, _⟩ :=
    cycle_arcs hc (i := 0) (j := ℓ₀ - 1) (by omega) (by omega)
  have hne : c.getVert 0 ≠ c.getVert (ℓ₀ - 1) := fun heq => by
    have := cycle_getVert_inj hc (by omega) (by omega) heq
    omega
  refine ⟨c.getVert 0, SimpleGraph.Walk.getVert_mem_support c 0,
    c.getVert (ℓ₀ - 1), SimpleGraph.Walk.getVert_mem_support c (ℓ₀ - 1), hne,
    R₁, R₂, hR1p, hR2p, by omega, by omega, hR1sup, hR2sup, hint⟩

end PathAndCycleHelpers

end Jsp0083
