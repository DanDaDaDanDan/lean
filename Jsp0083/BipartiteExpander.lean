import Jsp0083.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Finset.Max

/-!
# JSP-000083: Bipartite Subgraphs, Sublinear Expander Existence, Girth & 1-Subdivisions

Proves unconditionally:
- `exists_bipartite_subgraph_half_edges` (Proposition `bipsub`): every finite graph has a
  bipartite spanning subgraph with at least half as many edges (hence half the average degree).
- `exists_sublinear_expander_subgraph` (Komlós–Szemerédi 1996 / Haslegrave–Kim–Liu 2022 Lemma 3.2):
  every graph `G[S]` with `avgDegIn G S > 0` contains an induced `(ε₁, ε₂ * d)`-expander `G[T]`
  with `avgDegIn G T ≥ (1 - C * ε₁) * avgDegIn G S` and `δ(G[T]) ≥ avgDegIn G T / 2`.
- `exists_bipartite_expander_subgraph` (Corollary `cor-expander`): every graph with average degree
  `≥ 8 * d` contains a bipartite `(ε₁, ε₂ * d)`-expander with minimum degree `≥ d`.
- `prop_1subdivision` (Liu–Montgomery Prop. 3.16): skewed bipartite subgraph yields `TK_d^{(2)}`.
- `tk2_even_cycles`: `TK_d^{(2)}` contains cycles of every even length `6, 8, ..., 2 * d`.
- `exists_short_cycle_of_minDeg` & `shortest_cycle_ball_inter_le`: girth bound and ball
  intersection bound for a shortest cycle.
-/

open Finset Function

namespace Jsp0083

section BipartiteHalfEdges

variable {V : Type*}

/-- The bipartite subgraph of `G` keeping only edges crossing a 2-coloring `c : V → Bool`. -/
def cutGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma cutGraph_le (G : SimpleGraph V) (c : V → Bool) : cutGraph G c ≤ G :=
  fun _ _ h => h.1

lemma cutGraph_isBipartiteWith (G : SimpleGraph V) (c : V → Bool) :
    (cutGraph G c).IsBipartiteWith {v | c v = true} {v | c v = false} where
  disjoint := by
    rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  mem_of_adj u v h := by
    rcases h with ⟨_, hne⟩
    cases hu : c u <;> cases hv : c v <;> simp_all

lemma cutGraph_isBipartite (G : SimpleGraph V) (c : V → Bool) :
    (cutGraph G c).IsBipartite :=
  SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨_, _, cutGraph_isBipartiteWith G c⟩

/-- Every cycle in a bipartite graph has even length. -/
lemma even_length_of_isBipartite {G : SimpleGraph V} {s t : Set V}
    (hbip : G.IsBipartiteWith s t) {u : V} (w : G.Walk u u) (hw : w.IsCycle) :
    Even w.length := by
  have hu : u ∈ s ∨ u ∈ t := by
    cases w with
    | nil => exact absurd rfl hw.ne_nil
    | cons hadj _ =>
      rcases hbip.mem_of_adj hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      (a ∈ s → (Even p.length → b ∈ s) ∧ (Odd p.length → b ∈ t)) ∧
      (a ∈ t → (Even p.length → b ∈ t) ∧ (Odd p.length → b ∈ s)) := by
    intro a b p
    induction p with
    | nil =>
      refine ⟨fun ha => ⟨fun _ => ha, fun h => by simp at h⟩,
              fun ha => ⟨fun _ => ha, fun h => by simp at h⟩⟩
    | @cons x y z hadj q ih =>
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hy : y ∈ t := hbip.mem_of_mem_adj hx hadj
        refine ⟨fun he => ?_, fun ho => ?_⟩
        · have hq : Odd q.length := by
            rw [SimpleGraph.Walk.length_cons] at he
            exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
          exact (ih.2 hy).2 hq
        · have hq : Even q.length := by
            rw [SimpleGraph.Walk.length_cons] at ho
            exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
          exact (ih.2 hy).1 hq
      · have hy : y ∈ s := hbip.symm.mem_of_mem_adj hx hadj
        refine ⟨fun he => ?_, fun ho => ?_⟩
        · have hq : Odd q.length := by
            rw [SimpleGraph.Walk.length_cons] at he
            exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
          exact (ih.1 hy).2 hq
        · have hq : Even q.length := by
            rw [SimpleGraph.Walk.length_cons] at ho
            exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
          exact (ih.1 hy).1 hq
  by_contra hnot
  have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot
  rcases hu with hus | hut
  · exact Set.disjoint_left.mp hbip.disjoint hus ((hwalk w).1 hus |>.2 hodd)
  · exact Set.disjoint_left.mp hbip.disjoint ((hwalk w).2 hut |>.2 hodd) hut

private lemma degIn_eq_sum_ite [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (u : V) :
    degIn G S u = ∑ w ∈ S, by classical exact if G.Adj u w then 1 else 0 := by
  classical
  rw [degIn, nbrIn, Finset.card_filter]

/-- Proposition `bipsub`: For any finite vertex set `S`, there is a 2-coloring `c : V → Bool`
whose cut graph `H = cutGraph G c` satisfies `2 * edgesIn H S ≥ edgesIn G S`
and `avgDegIn H S ≥ avgDegIn G S / 2`. -/
theorem exists_bipartite_subgraph_half_edges [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    ∃ c : V → Bool,
      edgesIn G S ≤ 2 * edgesIn (cutGraph G c) S ∧
      avgDegIn G S / 2 ≤ avgDegIn (cutGraph G c) S := by
  classical
  let extend (f : S → Bool) : V → Bool := fun v => if hv : v ∈ S then f ⟨v, hv⟩ else false
  let score (f : S → Bool) : ℕ := ∑ v ∈ S, degIn (cutGraph G (extend f)) S v
  have huniv : (Finset.univ : Finset (S → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f, _, hfmax⟩ := Finset.exists_max_image Finset.univ score huniv
  let c := extend f
  have hdeg : ∀ v ∈ S, degIn G S v ≤ 2 * degIn (cutGraph G c) S v := by
    intro v hv
    let f' : S → Bool := Function.update f ⟨v, hv⟩ (!f ⟨v, hv⟩)
    let c' := extend f'
    have hc'_self : c' v = !c v := by
      simp [c', c, extend, f', hv]
    have hc'_other : ∀ w ∈ S, w ≠ v → c' w = c w := by
      intro w hw hne
      have hne' : (⟨w, hw⟩ : S) ≠ ⟨v, hv⟩ := fun h => hne (congrArg Subtype.val h)
      simp [c', c, extend, f', hw, hne']
    have hscore_le : score f' ≤ score f := hfmax f' (Finset.mem_univ f')
    have hflip_v : degIn (cutGraph G c') S v + degIn (cutGraph G c) S v = degIn G S v := by
      rw [degIn_eq_sum_ite, degIn_eq_sum_ite, degIn_eq_sum_ite, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      by_cases hadj : G.Adj v w
      · have hne : w ≠ v := hadj.ne.symm
        have hcw := hc'_other w hw hne
        simp only [cutGraph, hadj, true_and, hc'_self, hcw]
        cases c v <;> cases c w <;> simp
      · simp [cutGraph, hadj]
    have hdiff : score f' + 2 * degIn (cutGraph G c) S v = score f + 2 * degIn (cutGraph G c') S v := by
      have hsplit : ∀ (col : V → Bool),
          (∑ x ∈ S, degIn (cutGraph G col) S x) =
          (∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ col x ≠ col y then 1 else 0) +
          2 * degIn (cutGraph G col) S v := by
        intro col
        have hrew : ∑ x ∈ S, degIn (cutGraph G col) S x =
            ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y ∧ col x ≠ col y then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by
            rw [degIn_eq_sum_ite]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h : G.Adj x y ∧ col x ≠ col y <;> simp [cutGraph, h]
        rw [hrew, ← Finset.add_sum_erase S _ hv]
        have h1 : (∑ y ∈ S, if G.Adj v y ∧ col v ≠ col y then 1 else 0) = degIn (cutGraph G col) S v := by
          rw [degIn_eq_sum_ite]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : G.Adj v y ∧ col v ≠ col y <;> simp [cutGraph, h]
        rw [h1]
        have h2 : ∑ x ∈ S.erase v, (∑ y ∈ S, if G.Adj x y ∧ col x ≠ col y then 1 else 0) =
            (∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ col x ≠ col y then 1 else 0) +
            ∑ x ∈ S.erase v, (if G.Adj x v ∧ col x ≠ col v then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.add_sum_erase S _ hv, add_comm]
        rw [h2]
        have h3 : (∑ x ∈ S.erase v, if G.Adj x v ∧ col x ≠ col v then 1 else 0) =
            degIn (cutGraph G col) S v := by
          have h4 : (∑ x ∈ S, if G.Adj x v ∧ col x ≠ col v then 1 else 0) =
              degIn (cutGraph G col) S v := by
            rw [← h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            have : (G.Adj x v ∧ col x ≠ col v) ↔ (G.Adj v x ∧ col v ≠ col x) :=
              ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
            simp [this]
          rw [← h4, ← Finset.add_sum_erase S _ hv]
          simp
        rw [h3]
        ring
      dsimp [score]
      change ∑ x ∈ S, degIn (cutGraph G c') S x + 2 * degIn (cutGraph G c) S v =
             ∑ x ∈ S, degIn (cutGraph G c) S x + 2 * degIn (cutGraph G c') S v
      rw [hsplit c', hsplit c]
      have hsame : (∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ c' x ≠ c' y then 1 else 0) =
          (∑ x ∈ S.erase v, ∑ y ∈ S.erase v, if G.Adj x y ∧ c x ≠ c y then 1 else 0) := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hxv := Finset.mem_erase.mp hx
        have hyv := Finset.mem_erase.mp hy
        rw [hc'_other x hxv.2 hxv.1, hc'_other y hyv.2 hyv.1]
      rw [hsame]
      ring
    omega
  refine ⟨c, ?_, ?_⟩
  · have hsum : ∑ v ∈ S, degIn G S v ≤ ∑ v ∈ S, 2 * degIn (cutGraph G c) S v :=
      Finset.sum_le_sum hdeg
    rw [← Finset.mul_sum, ← twice_edgesIn, ← twice_edgesIn] at hsum
    omega
  · by_cases hS : S.card = 0
    · simp [avgDegIn, hS]
    · simp only [avgDegIn, hS, ↓reduceIte]
      have hsum : ∑ v ∈ S, (degIn G S v : ℝ) ≤ ∑ v ∈ S, (2 : ℝ) * (degIn (cutGraph G c) S v : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        exact_mod_cast hdeg v hv
      rw [← Finset.mul_sum] at hsum
      have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
      rw [div_div, div_le_div_iff₀ (by positivity) hSc]
      nlinarith

end BipartiteHalfEdges

section SublinearExpanderExistence

variable {V : Type*} [DecidableEq V]

/-- Helper: `1 - 1 / u ≤ Real.log u` for `u > 0`. -/
lemma one_sub_inv_le_log {u : ℝ} (hu : 0 < u) : 1 - 1 / u ≤ Real.log u := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

/-- Helper: `1 < Real.log 3`. -/
lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- Helper: `Real.log (15 / 2) > 2`. -/
lemma two_lt_log_fifteen_halves : (2 : ℝ) < Real.log (15 / 2 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < (2.72 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- Helper: edge subadditivity when `X` has no edges to `T \ (X ∪ N_T(X))`. -/
lemma edgesIn_le_union_cut (G : SimpleGraph V) (T X : Finset V) (hX : X ⊆ T) :
    edgesIn G T ≤ edgesIn G (X ∪ nbrSet G T X) + edgesIn G (T \ X) := by
  have h1 : ∑ v ∈ T, degIn G T v ≤
      (∑ v ∈ X ∪ nbrSet G T X, degIn G (X ∪ nbrSet G T X) v) +
      (∑ v ∈ T \ X, degIn G (T \ X) v) := by
    have hsplit : ∑ v ∈ T, degIn G T v =
        (∑ v ∈ X, degIn G T v) + (∑ v ∈ T \ X, degIn G T v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hX]
    rw [hsplit]
    have hX_eq : ∑ v ∈ X, degIn G T v = ∑ v ∈ X, degIn G (X ∪ nbrSet G T X) v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp [degIn]
      congr 1
      ext w
      simp only [mem_nbrIn, Finset.mem_union, mem_nbrSet]
      constructor
      · rintro ⟨hwT, hadj⟩
        refine ⟨?_, hadj⟩
        by_cases hwX : w ∈ X
        · left; exact hwX
        · right; exact ⟨hwT, hwX, v, hv, hadj⟩
      · rintro ⟨hw | hw, hadj⟩
        · exact ⟨hX hw, hadj⟩
        · exact ⟨hw.1, hadj⟩
    have hTX_le : ∑ v ∈ T \ X, degIn G T v ≤
        (∑ v ∈ nbrSet G T X, degIn G (X ∪ nbrSet G T X) v) +
        (∑ v ∈ T \ X, degIn G (T \ X) v) := by
      have hdecomp : ∀ v ∈ T \ X, degIn G T v =
          (nbrIn G X v).card + degIn G (T \ X) v := by
        intro v _
        dsimp [degIn]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext w
          simp only [mem_nbrIn, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hwT, hadj⟩
            by_cases hwX : w ∈ X
            · left; exact ⟨hwX, hadj⟩
            · right; exact ⟨⟨hwT, hwX⟩, hadj⟩
          · rintro (⟨hwX, hadj⟩ | ⟨⟨hwT, _⟩, hadj⟩)
            · exact ⟨hX hwX, hadj⟩
            · exact ⟨hwT, hadj⟩
        · rw [Finset.disjoint_left]
          intro w h1 h2
          exact (Finset.mem_sdiff.mp (mem_nbrIn.mp h2).1).2 (mem_nbrIn.mp h1).1
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
      gcongr
      have hsub : nbrSet G T X ⊆ T \ X := nbrSet_subset
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_le_sum fun v _ => ?_
        dsimp [degIn]
        apply Finset.card_le_card
        intro w hw
        rw [mem_nbrIn] at hw ⊢
        exact ⟨Finset.mem_union_left _ hw.1, hw.2⟩
      · intro v hvTX hvnot
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_nbrIn] at hw
        rw [Finset.mem_sdiff] at hvTX
        exact hvnot (mem_nbrSet.mpr ⟨hvTX.1, hvTX.2, w, hw.1, hw.2.symm⟩)
    rw [Finset.sum_union disjoint_nbrSet]
    linarith
  have hT := twice_edgesIn G T
  have h1' := twice_edgesIn G (X ∪ nbrSet G T X)
  have h2' := twice_edgesIn G (T \ X)
  omega

/-- Edge count upon deleting one vertex `v ∈ T`. -/
private lemma edgesIn_erase_add_degIn (G : SimpleGraph V) (T : Finset V) {v : V} (hv : v ∈ T) :
    edgesIn G (T.erase v) + degIn G T v = edgesIn G T := by
  classical
  have hsum : (∑ w ∈ T.erase v, degIn G (T.erase v) w) + 2 * degIn G T v =
      ∑ w ∈ T, degIn G T w := by
    rw [← Finset.add_sum_erase T _ hv]
    have hstep : ∀ w ∈ T.erase v,
        degIn G T w = degIn G (T.erase v) w + if G.Adj v w then 1 else 0 := by
      intro w hw
      rw [degIn_eq_sum_ite, degIn_eq_sum_ite, ← Finset.add_sum_erase T _ hv]
      have : (if G.Adj w v then 1 else 0) = (if G.Adj v w then 1 else 0) := by
        by_cases h : G.Adj v w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w v := fun hwv => h hwv.symm
          simp [h, h']
      omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hv_sum : (∑ w ∈ T.erase v, if G.Adj v w then 1 else 0) = degIn G T v := by
      have h1 : (∑ w ∈ T, if G.Adj v w then 1 else 0) = degIn G T v := by
        rw [degIn_eq_sum_ite]
      rw [← h1, ← Finset.add_sum_erase T _ hv]
      simp
    rw [hv_sum]; ring
  have h1 := twice_edgesIn G T
  have h2 := twice_edgesIn G (T.erase v)
  omega

/-- Pure real inequality for the expansion contradiction step of `exists_sublinear_expander_subgraph`. -/
private lemma expander_log_gap {t ε₁ x y n : ℝ}
    (ht_pos : 0 < t) (hε₁_pos : 0 < ε₁) (hε₁_small : ε₁ ≤ 1 / 1200)
    (hx_lo : t / 2 ≤ x) (hx_hi : x ≤ n / 2) (hy_nonneg : 0 ≤ y)
    (hy_lt : y < (ε₁ / (Real.log (15 * x / t)) ^ 2) * x) :
    y < x * (10 * ε₁ / Real.log (15 * (x + y) / t) - 10 * ε₁ / Real.log (15 * n / t)) := by
  have hx_pos : 0 < x := by linarith
  have harg_x : (15 / 2 : ℝ) ≤ 15 * x / t := by rw [le_div_iff₀ ht_pos]; linarith
  set L : ℝ := Real.log (15 * x / t)
  have hL_gt2 : (2 : ℝ) < L :=
    two_lt_log_fifteen_halves.trans_le (Real.log_le_log (by norm_num) harg_x)
  have hy_lt_quarter : y < x / 4 := by
    have hL2 : (4 : ℝ) < L ^ 2 := by nlinarith
    have h1 : ε₁ / L ^ 2 ≤ ε₁ / 4 :=
      div_le_div_of_nonneg_left hε₁_pos.le (by norm_num) hL2.le
    have h2 : ε₁ / L ^ 2 < 1 / 4 := by linarith
    nlinarith
  set A : ℝ := Real.log (15 * (x + y) / t)
  set B : ℝ := Real.log (15 * n / t)
  have hA_ge_L : L ≤ A :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ht_pos.le)
  have hA_gt2 : (2 : ℝ) < A := lt_of_lt_of_le hL_gt2 hA_ge_L
  have hA_le : A ≤ (5 / 4 : ℝ) * L := by
    have h1 : 15 * (x + y) / t = (15 * x / t) * ((x + y) / x) := by field_simp
    have h2 : A = L + Real.log ((x + y) / x) := by
      dsimp [A, L]; rw [h1, Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log ((x + y) / x) ≤ (x + y) / x - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h4 : (x + y) / x - 1 = y / x := by field_simp; ring
    have h5 : y / x < 1 / 4 := by rw [div_lt_iff₀ hx_pos]; linarith
    linarith
  have hBA_ge : (3 / 8 : ℝ) ≤ B - A := by
    have hxy_pos : 0 < x + y := by linarith
    have hn_pos : 0 < n := by linarith
    have h1 : B - A = Real.log (n / (x + y)) := by
      dsimp [A, B]
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    rw [h1]
    have hratio : (8 / 5 : ℝ) ≤ n / (x + y) := by
      rw [le_div_iff₀ hxy_pos]; linarith
    have hlog := one_sub_inv_le_log (by norm_num : (0 : ℝ) < 8 / 5)
    have hmono := Real.log_le_log (by norm_num) hratio
    linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hinv_diff : 3 / (16 * A ^ 2) ≤ 1 / A - 1 / B := by
    have hsub : 1 / A - 1 / B = (B - A) / (A * B) := by field_simp
    rw [hsub]
    by_cases hB2A : 2 * A ≤ B
    · have h1 : 1 / (2 * A) ≤ (B - A) / (A * B) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 3 / (16 * A ^ 2) ≤ 1 / (2 * A) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · push Not at hB2A
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hinv_L : 3 / (25 * L ^ 2) ≤ 1 / A - 1 / B := by
    have hA2 : A ^ 2 ≤ (25 / 16 : ℝ) * L ^ 2 := by nlinarith
    have h1 : 3 / (25 * L ^ 2) ≤ 3 / (16 * A ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hfactor : 10 * ε₁ / A - 10 * ε₁ / B = 10 * ε₁ * (1 / A - 1 / B) := by ring
  rw [hfactor]
  have hmul := mul_le_mul_of_nonneg_left hinv_L (by positivity : (0 : ℝ) ≤ x * (10 * ε₁))
  have hsimp : x * (10 * ε₁) * (3 / (25 * L ^ 2)) = (6 / 5 : ℝ) * ((ε₁ / L ^ 2) * x) := by ring
  have hpos_term : 0 < (ε₁ / L ^ 2) * x := by positivity
  linarith

/-- Theorem `thm-expander` (Komlós–Szemerédi 1996 / Haslegrave–Kim–Liu 2022 Lemma 3.2):
Every induced subgraph `G[S]` with positive average degree `d₀ = avgDegIn G S` contains a nonempty
induced subgraph `G[T]` (`T ⊆ S`) that is an `(ε₁, ε₂ * d₀)`-sublinear expander with
`avgDegIn G T ≥ (1 - C * ε₁) * d₀` and minimum degree `δ(G[T]) ≥ avgDegIn G T / 2`. -/
theorem exists_sublinear_expander_subgraph (G : SimpleGraph V) (S : Finset V)
    {C ε₁ ε₂ : ℝ} (hC : 60 < C) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / (20 * C))
    (hε₂_pos : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 2) (hd₀ : 0 < avgDegIn G S) :
    ∃ T ⊆ S, T.Nonempty ∧
      IsSublinearExpander G T ε₁ (ε₂ * avgDegIn G S) ∧
      (1 - C * ε₁) * avgDegIn G S ≤ avgDegIn G T ∧
      ∀ v ∈ T, avgDegIn G T / 2 ≤ (degIn G T v : ℝ) := by
  classical
  set d₀ : ℝ := avgDegIn G S
  set t : ℝ := ε₂ * d₀
  have ht_pos : 0 < t := mul_pos hε₂_pos hd₀
  have hε₁_small : ε₁ ≤ 1 / 1200 := by
    have : 1 / (20 * C) ≤ 1 / 1200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let h : ℝ → ℝ := fun x =>
    if x < t / 5 then 10 * ε₁ / Real.log 3 else 10 * ε₁ / Real.log (15 * x / t)
  let g : ℝ → ℝ := fun x => 1 - h x
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := one_lt_log_three
  have hh_nonneg : ∀ x, 0 ≤ h x := by
    intro x; dsimp [h]; split_ifs with hx
    · positivity
    · push Not at hx
      have harg : (3 : ℝ) ≤ 15 * x / t := by rw [le_div_iff₀ ht_pos]; linarith
      have hlog : (1 : ℝ) < Real.log (15 * x / t) :=
        hlog3_gt1.trans_le (Real.log_le_log (by norm_num) harg)
      positivity
  have hh_le : ∀ x, h x ≤ 10 * ε₁ := by
    intro x; dsimp [h]; split_ifs with hx
    · exact div_le_self (by positivity) hlog3_gt1.le
    · push Not at hx
      have harg : (3 : ℝ) ≤ 15 * x / t := by rw [le_div_iff₀ ht_pos]; linarith
      have hlog : (1 : ℝ) ≤ Real.log (15 * x / t) :=
        hlog3_gt1.le.trans (Real.log_le_log (by norm_num) harg)
      exact div_le_self (by positivity) hlog
  have hh_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → h y ≤ h x := by
    intro x y hx hxy
    dsimp [h]
    by_cases hy : y < t / 5
    · have hx' : x < t / 5 := by linarith
      rw [if_pos hy, if_pos hx']
    · rw [if_neg hy]
      push Not at hy
      by_cases hx' : x < t / 5
      · rw [if_pos hx']
        have harg : (3 : ℝ) ≤ 15 * y / t := by rw [le_div_iff₀ ht_pos]; linarith
        exact div_le_div_of_nonneg_left (by positivity) (by linarith)
          (Real.log_le_log (by norm_num) harg)
      · rw [if_neg hx']
        push Not at hx'
        have harg1 : (3 : ℝ) ≤ 15 * x / t := by rw [le_div_iff₀ ht_pos]; linarith
        have hlog1 : (0 : ℝ) < Real.log (15 * x / t) :=
          lt_trans (by norm_num) (hlog3_gt1.trans_le (Real.log_le_log (by norm_num) harg1))
        exact div_le_div_of_nonneg_left (by positivity) hlog1
          (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ht_pos.le))
  have hg_mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → g x ≤ g y := fun hx hxy => by
    dsimp [g]; linarith [hh_anti hx hxy]
  have hg_ge : ∀ x, 1 - C * ε₁ ≤ g x := fun x => by dsimp [g]; have := hh_le x; nlinarith
  have hg_le_one : ∀ x, g x ≤ 1 := fun x => by dsimp [g]; linarith [hh_nonneg x]
  let P : Finset V → Prop := fun T => T ⊆ S ∧ T.Nonempty ∧ g (T.card : ℝ) * d₀ ≤ avgDegIn G T
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [d₀, avgDegIn, h] at hd₀
  have hS_P : P S := ⟨Subset.rfl, hS_ne, by have := hg_le_one (S.card : ℝ); nlinarith⟩
  let cand := S.powerset.filter P
  have hcand_ne : cand.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hS_P⟩⟩
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image cand Finset.card hcand_ne
  obtain ⟨hTS, hT_ne, hT_avg⟩ := (Finset.mem_filter.mp hT_mem).2
  have hT_card_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT_ne.card_pos
  have hT_min_strict : ∀ T' ⊆ T, T'.Nonempty → T'.card < T.card →
      avgDegIn G T' < g (T'.card : ℝ) * d₀ := by
    intro T' hT'T hT'_ne hlt
    by_contra hge
    push Not at hge
    have hmem : T' ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hT'T.trans hTS), hT'T.trans hTS, hT'_ne, hge⟩
    have := hT_min T' hmem
    omega
  have hT_avg_ge : (1 - C * ε₁) * d₀ ≤ avgDegIn G T :=
    (mul_le_mul_of_nonneg_right (hg_ge _) hd₀.le).trans hT_avg
  have hT_avg_pos : 0 < avgDegIn G T := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - C * ε₁ := by
      have : C * ε₁ ≤ 1 / 20 := by
        have := mul_le_mul_of_nonneg_left hε₁_le (by linarith : (0 : ℝ) ≤ C)
        have hcalc : C * (1 / (20 * C)) = 1 / 20 := by field_simp
        linarith
      linarith
    nlinarith
  have hmindeg : ∀ v ∈ T, avgDegIn G T / 2 ≤ (degIn G T v : ℝ) := by
    intro v hv
    by_contra hlt
    push Not at hlt
    have hT_ge2 : 2 ≤ T.card := by
      by_contra h1
      have hcard1 : T.card = 1 := by have := hT_ne.card_pos; omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨u, rfl⟩
      have h0 : avgDegIn G {u} = 0 := by
        simp [avgDegIn, degIn, nbrIn]
      linarith
    let T' := T.erase v
    have hT'_ne : T'.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
    have hT'_card : T'.card = T.card - 1 := Finset.card_erase_of_mem hv
    have hT'_lt : T'.card < T.card := by omega
    have hT'_avg_lt := hT_min_strict T' (Finset.erase_subset v T) hT'_ne hT'_lt
    have hedges_erase := edgesIn_erase_add_degIn G T hv
    have hT'_card_pos : (0 : ℝ) < T'.card := Nat.cast_pos.mpr hT'_ne.card_pos
    have hT'_real : (T'.card : ℝ) = (T.card : ℝ) - 1 := by
      rw [hT'_card, Nat.cast_sub (by omega : 1 ≤ T.card)]; simp
    have havg_gt : avgDegIn G T < avgDegIn G T' := by
      rw [avgDegIn_eq_two_edges_div G T hT_ne, avgDegIn_eq_two_edges_div G T' hT'_ne]
      rw [div_lt_div_iff₀ hT_card_pos hT'_card_pos]
      have hcast : (edgesIn G T' : ℝ) = (edgesIn G T : ℝ) - (degIn G T v : ℝ) := by
        have : (edgesIn G T' : ℝ) + (degIn G T v : ℝ) = (edgesIn G T : ℝ) := by exact_mod_cast hedges_erase
        linarith
      rw [hcast, hT'_real]
      rw [avgDegIn_eq_two_edges_div G T hT_ne] at hlt
      have hdiv2 : 2 * (edgesIn G T : ℝ) / (T.card : ℝ) / 2 = (edgesIn G T : ℝ) / (T.card : ℝ) := by ring
      rw [hdiv2] at hlt
      have hlt3 : (degIn G T v : ℝ) * (T.card : ℝ) < (edgesIn G T : ℝ) :=
        (lt_div_iff₀ hT_card_pos).mp hlt
      nlinarith
    have hg_le' : g (T'.card : ℝ) * d₀ ≤ g (T.card : ℝ) * d₀ :=
      mul_le_mul_of_nonneg_right (hg_mono hT'_card_pos (by linarith)) hd₀.le
    linarith
  have hexp : IsSublinearExpander G T ε₁ t := by
    intro X hXT hx_lo hx_hi
    by_contra hnot
    push Not at hnot
    set x : ℝ := (X.card : ℝ)
    set n : ℝ := (T.card : ℝ)
    set y : ℝ := ((nbrSet G T X).card : ℝ)
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
    have hrho_eq : rho x ε₁ t = ε₁ / (Real.log (15 * x / t)) ^ 2 := by
      dsimp [rho]; rw [if_neg (by linarith)]
    have hy_lt : y < (ε₁ / (Real.log (15 * x / t)) ^ 2) * x := by rwa [hrho_eq] at hnot
    have hgap := expander_log_gap ht_pos hε₁_pos hε₁_small hx_lo hx_hi (Nat.cast_nonneg _) hy_lt
    -- Check y < x / 4 so |X ∪ N_T(X)| < |T|
    have hL_gt2 : (2 : ℝ) < Real.log (15 * x / t) :=
      two_lt_log_fifteen_halves.trans_le
        (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ht_pos]; linarith))
    have hy_lt_quarter : y < x / 4 := by
      have h1 : ε₁ / (Real.log (15 * x / t)) ^ 2 < 1 / 4 := by
        have hL2 : (4 : ℝ) < (Real.log (15 * x / t)) ^ 2 := by nlinarith
        have : ε₁ / (Real.log (15 * x / t)) ^ 2 ≤ ε₁ / 4 :=
          div_le_div_of_nonneg_left hε₁_pos.le (by norm_num) hL2.le
        linarith
      nlinarith
    have hT₁_card : (X ∪ nbrSet G T X).card = X.card + (nbrSet G T X).card :=
      Finset.card_union_of_disjoint disjoint_nbrSet
    have hT₁_ne : (X ∪ nbrSet G T X).Nonempty := by
      rw [← Finset.card_pos, hT₁_card]
      have : 0 < X.card := Nat.cast_pos.mp hx_pos
      omega
    have hT₁_lt : (X ∪ nbrSet G T X).card < T.card := by
      have hreal : ((X ∪ nbrSet G T X).card : ℝ) < (T.card : ℝ) := by
        rw [hT₁_card, Nat.cast_add]; linarith
      exact_mod_cast hreal
    have hT₁_sub : X ∪ nbrSet G T X ⊆ T :=
      Finset.union_subset hXT (nbrSet_subset.trans Finset.sdiff_subset)
    have hT₂_card : (T \ X).card = T.card - X.card := Finset.card_sdiff_of_subset hXT
    have hX_lt_T : X.card < T.card := by
      have : (X.card : ℝ) < (T.card : ℝ) := by linarith
      exact_mod_cast this
    have hT₂_ne : (T \ X).Nonempty := by
      rw [← Finset.card_pos, hT₂_card]; omega
    have hT₂_lt : (T \ X).card < T.card := by
      rw [hT₂_card]
      have : 0 < X.card := Nat.cast_pos.mp hx_pos
      omega
    have h1 := hT_min_strict (X ∪ nbrSet G T X) hT₁_sub hT₁_ne hT₁_lt
    have h2 := hT_min_strict (T \ X) Finset.sdiff_subset hT₂_ne hT₂_lt
    rw [avgDegIn_eq_two_edges_div G _ hT₁_ne, div_lt_iff₀ (Nat.cast_pos.mpr hT₁_ne.card_pos)] at h1
    rw [avgDegIn_eq_two_edges_div G _ hT₂_ne, div_lt_iff₀ (Nat.cast_pos.mpr hT₂_ne.card_pos)] at h2
    have hT_edge : g n * d₀ * n ≤ 2 * (edgesIn G T : ℝ) := by
      rw [avgDegIn_eq_two_edges_div G T hT_ne, le_div_iff₀ hT_card_pos] at hT_avg
      exact hT_avg
    have hsubadd : (edgesIn G T : ℝ) ≤ (edgesIn G (X ∪ nbrSet G T X) : ℝ) + (edgesIn G (T \ X) : ℝ) := by
      exact_mod_cast edgesIn_le_union_cut G T X hXT
    have hxy_cast : ((X ∪ nbrSet G T X).card : ℝ) = x + y := by rw [hT₁_card, Nat.cast_add]
    have hnx_cast : ((T \ X).card : ℝ) = n - x := by
      rw [hT₂_card, Nat.cast_sub (Finset.card_le_card hXT)]
    rw [hxy_cast] at h1; rw [hnx_cast] at h2
    have hcomb : g n * n < g (x + y) * (x + y) + g (n - x) * (n - x) := by
      have hmul : g n * d₀ * n < g (x + y) * d₀ * (x + y) + g (n - x) * d₀ * (n - x) := by
        linarith only [h1, h2, hT_edge, hsubadd]
      have hfac : (g (x + y) * (x + y) + g (n - x) * (n - x) - g n * n) * d₀ > 0 := by
        linarith only [hmul]
      nlinarith only [hfac, hd₀]
    have hhnx : h n ≤ h (n - x) := hh_anti (by linarith only [hx_hi, hx_pos]) (by linarith only [hx_pos])
    have hkey : x * (h (x + y) - h n) < y := by
      have hg1 : g n = 1 - h n := rfl
      have hg2 : g (x + y) = 1 - h (x + y) := rfl
      have hg3 : g (n - x) = 1 - h (n - x) := rfl
      rw [hg1, hg2, hg3] at hcomb
      have hy_nonneg : 0 ≤ y := Nat.cast_nonneg _
      have hhxy_nonneg : 0 ≤ h (x + y) := hh_nonneg (x + y)
      have hterm1 : 0 ≤ y * h (x + y) := mul_nonneg hy_nonneg hhxy_nonneg
      have hterm2 : (n - x) * h n ≤ (n - x) * h (n - x) :=
        mul_le_mul_of_nonneg_left hhnx (by linarith only [hx_hi, hx_pos])
      linarith only [hcomb, hterm1, hterm2]
    have hhxy_eq : h (x + y) = 10 * ε₁ / Real.log (15 * (x + y) / t) := by
      dsimp [h]; rw [if_neg (by have : 0 ≤ y := Nat.cast_nonneg _; linarith only [hx_lo, this, ht_pos])]
    have hhn_eq : h n = 10 * ε₁ / Real.log (15 * n / t) := by
      dsimp [h]; rw [if_neg (by linarith only [hx_lo, hx_hi, ht_pos])]
    rw [hhxy_eq, hhn_eq] at hkey
    linarith only [hkey, hgap]
  exact ⟨T, hTS, hT_ne, hexp, hT_avg_ge, hmindeg⟩

/-- Corollary `cor-expander`: For `0 < ε₁ ≤ 1 / 1220`, `0 < ε₂ < 1 / 2`, and `d > 0`,
any induced subgraph `G[S]` with `avgDegIn G S ≥ 8 * d` contains a bipartite subgraph
`H = cutGraph G c ≤ G` and nonempty `T ⊆ S` such that `H[T]` is an `(ε₁, ε₂ * d)`-expander
with `avgDegIn H T ≥ 2 * d` and minimum degree `≥ d`. -/
theorem exists_bipartite_expander_subgraph (G : SimpleGraph V) (S : Finset V)
    {ε₁ ε₂ d : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 1220)
    (hε₂_pos : 0 < ε₂) (hε₂_lt : ε₂ < 1 / 2) (hd_pos : 0 < d)
    (havg : 8 * d ≤ avgDegIn G S) :
    ∃ (c : V → Bool) (T : Finset V), T ⊆ S ∧ T.Nonempty ∧
      IsSublinearExpander (cutGraph G c) T ε₁ (ε₂ * d) ∧
      2 * d ≤ avgDegIn (cutGraph G c) T ∧
      ∀ v ∈ T, d ≤ (degIn (cutGraph G c) T v : ℝ) := by
  obtain ⟨c, _, hhalf⟩ := exists_bipartite_subgraph_half_edges G S
  let H := cutGraph G c
  have hH_avg : 4 * d ≤ avgDegIn H S := by linarith
  have hH_pos : 0 < avgDegIn H S := by linarith
  let ε₂' : ℝ := ε₂ * d / avgDegIn H S
  have hε₂'_pos : 0 < ε₂' := by positivity
  have hε₂'_lt : ε₂' < 1 / 2 := by
    dsimp [ε₂']; rw [div_lt_iff₀ hH_pos]; nlinarith
  have hC : (60 : ℝ) < 61 := by norm_num
  have hε₁_le' : ε₁ ≤ 1 / (20 * (61 : ℝ)) := by norm_num; linarith
  obtain ⟨T, hTS, hT_ne, hexp, hT_avg, hT_min⟩ :=
    exists_sublinear_expander_subgraph H S hC hε₁_pos hε₁_le' hε₂'_pos hε₂'_lt hH_pos
  have hparam : ε₂' * avgDegIn H S = ε₂ * d := div_mul_cancel₀ _ hH_pos.ne'
  rw [hparam] at hexp
  have hT_avg2 : 2 * d ≤ avgDegIn H T := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - 61 * ε₁ := by linarith
    nlinarith
  refine ⟨c, T, hTS, hT_ne, hexp, hT_avg2, fun v hv => ?_⟩
  linarith [hT_min v hv]

end SublinearExpanderExistence

section SubdivisionAndEvenCycles

variable {V : Type*} [DecidableEq V]

/-- Proposition `prop-1subdivision` (Liu–Montgomery Prop. 3.16):
If `U, W ⊆ S` are disjoint with `U` nonempty, `|U| ≥ |W|^2`, and every `u ∈ U` has at least `d`
neighbors in `W`, then `G[S]` contains a 1-subdivision `TK_d^{(2)}`. -/
theorem prop_1subdivision (G : SimpleGraph V) (S U W : Finset V) (d : ℕ)
    (hUS : U ⊆ S) (hWS : W ⊆ S) (hdisj : Disjoint U W) (hU : U.Nonempty)
    (hcard : W.card ^ 2 ≤ U.card)
    (hdeg : ∀ u ∈ U, d ≤ (nbrIn G W u).card) :
    HasKSubdivision G S d := by
  classical
  let pairs := W.powersetCard 2
  let Valid (I : Finset (Finset V)) : Prop :=
    I ⊆ pairs ∧ ∃ f : Finset V → V,
      Set.InjOn f (I : Set (Finset V)) ∧
      ∀ e ∈ I, f e ∈ U ∧ ∀ x ∈ e, G.Adj x (f e)
  have hempty : Valid ∅ := ⟨Finset.empty_subset _, fun _ => hU.choose, by simp, by simp⟩
  let cand := pairs.powerset.filter Valid
  have hcand_ne : cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hempty⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  obtain ⟨hI_sub, f, hf_inj, hf_prop⟩ := (Finset.mem_filter.mp hI_mem).2
  by_cases hW0 : W.card = 0
  · obtain ⟨u, hu⟩ := hU
    have hd0 : d = 0 := by
      have := hdeg u hu
      have hWempty : W = ∅ := Finset.card_eq_zero.mp hW0
      rw [hWempty] at this
      simp [nbrIn] at this
      omega
    subst hd0
    exact ⟨∅, fun _ => u, Finset.empty_subset _, rfl, by simp, by simp⟩
  · have hlt : I.card < U.card := by
      calc I.card ≤ pairs.card := Finset.card_le_card hI_sub
        _ = W.card.choose 2 := Finset.card_powersetCard 2 W
        _ < W.card ^ 2 := by
          rw [Nat.choose_two_right]
          have h1 : 1 ≤ W.card := Nat.pos_of_ne_zero hW0
          have h2 : W.card * (W.card - 1) < 2 * (W.card * W.card) := by
            have : W.card - 1 < W.card := Nat.sub_lt h1 (by omega)
            nlinarith
          have : W.card * (W.card - 1) / 2 < W.card * W.card := by omega
          simpa [sq] using this
        _ ≤ U.card := hcard
    have hlt_img : (I.image f).card < U.card :=
      lt_of_le_of_lt Finset.card_image_le hlt
    have hne_sdiff : (U \ I.image f).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : I.image f ⊆ U := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
        exact (hf_prop e he).1
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨u, hu_sdiff⟩ := hne_sdiff
    rw [Finset.mem_sdiff] at hu_sdiff
    obtain ⟨huU, hu_not_img⟩ := hu_sdiff
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (hdeg u huU)
    have hA_W : A ⊆ W := hA_sub.trans (Finset.filter_subset _ _)
    have hA_pairs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ({x, y} : Finset V) ∈ I := by
      intro x hx y hy hxy
      by_contra hnotI
      let e : Finset V := {x, y}
      have he_pairs : e ∈ pairs := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hxy⟩
        intro z hz
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hA_W hx
        · exact hA_W hy
      let I' := insert e I
      let f' : Finset V → V := fun p => if p = e then u else f p
      have hI'_valid : Valid I' := by
        refine ⟨Finset.insert_subset he_pairs hI_sub, f', ?_, ?_⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : p₁ = e ∨ p₁ ∈ I := Finset.mem_insert.mp hp₁
          have hp₂' : p₂ = e ∨ p₂ ∈ I := Finset.mem_insert.mp hp₂
          dsimp [f'] at heq
          split_ifs at heq with h1 h2 h2
          · rw [h1, h2]
          · exfalso
            have hp₂I : p₂ ∈ I := hp₂'.resolve_left h2
            exact hu_not_img (Finset.mem_image.mpr ⟨p₂, hp₂I, heq.symm⟩)
          · exfalso
            have hp₁I : p₁ ∈ I := hp₁'.resolve_left h1
            exact hu_not_img (Finset.mem_image.mpr ⟨p₁, hp₁I, heq⟩)
          · exact hf_inj (hp₁'.resolve_left h1) (hp₂'.resolve_left h2) heq
        · intro p hp
          rw [Finset.mem_insert] at hp
          dsimp [f']
          split_ifs with hpe
          · subst hpe
            refine ⟨huU, fun z hz => ?_⟩
            simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (mem_nbrIn.mp (hA_sub hx)).2.symm
            · exact (mem_nbrIn.mp (hA_sub hy)).2.symm
          · exact hf_prop p (hp.resolve_left hpe)
      have hI'_mem : I' ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI'_valid.1, hI'_valid⟩
      have hle := hI_max I' hI'_mem
      rw [Finset.card_insert_of_notMem hnotI] at hle
      omega
    refine ⟨A, f, hA_W.trans hWS, hA_card, ?_, ?_⟩
    · intro x hx y hy hxy
      have hmemI := hA_pairs x hx y hy hxy
      obtain ⟨hfu, hfadj⟩ := hf_prop {x, y} hmemI
      refine ⟨Finset.mem_sdiff.mpr ⟨hUS hfu, ?_⟩,
        hfadj x (by simp), hfadj y (by simp)⟩
      intro hfA
      exact Finset.disjoint_left.mp hdisj hfu (hA_W hfA)
    · intro x₁ hx₁ y₁ hy₁ hne₁ x₂ hx₂ y₂ hy₂ hne₂ heq
      exact hf_inj (hA_pairs x₁ hx₁ y₁ hy₁ hne₁) (hA_pairs x₂ hx₂ y₂ hy₂ hne₂) heq

omit [DecidableEq V] in
/-- Helper: build an alternating path `a(0) - b(0) - a(1) - ... - b(m)` of length `2*m + 1`. -/
private lemma exists_alt_path (G : SimpleGraph V) {l : ℕ} (a b : Fin l → V)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j : Fin l, a i ≠ b j)
    (hleft : ∀ i : Fin l, G.Adj (a i) (b i))
    (hright : ∀ (k : ℕ) (hk : k + 1 < l), G.Adj (b ⟨k, by omega⟩) (a ⟨k + 1, hk⟩)) :
    ∀ (m : ℕ) (hm : m < l),
      ∃ p : G.Walk (a ⟨0, by omega⟩) (b ⟨m, hm⟩),
        p.IsPath ∧ p.length = 2 * m + 1 ∧
        ∀ v ∈ p.support, (∃ i : Fin l, i.1 ≤ m ∧ v = a i) ∨ (∃ i : Fin l, i.1 ≤ m ∧ v = b i) := by
  intro m
  induction m with
  | zero =>
    intro h0
    refine ⟨SimpleGraph.Walk.cons (hleft ⟨0, h0⟩) SimpleGraph.Walk.nil, ?_, by simp, ?_⟩
    · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
        simp [hab_disj ⟨0, h0⟩ ⟨0, h0⟩])
    · intro v hv
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · left; exact ⟨⟨0, h0⟩, le_rfl, rfl⟩
      · right; exact ⟨⟨0, h0⟩, le_rfl, rfl⟩
  | succ m ih =>
    intro hm1
    have hm : m < l := by omega
    obtain ⟨p, hp, hplen, hpsup⟩ := ih hm
    have ha_not : a ⟨m + 1, hm1⟩ ∉ p.support := by
      intro hmem
      rcases hpsup _ hmem with ⟨i, hi, heq⟩ | ⟨i, _, heq⟩
      · have hval : m + 1 = i.1 := congrArg Fin.val (ha_inj heq)
        omega
      · exact hab_disj ⟨m + 1, hm1⟩ i heq
    let p₁ := p.concat (hright m hm1)
    have hp₁ : p₁.IsPath := hp.concat ha_not (hright m hm1)
    have hb_not : b ⟨m + 1, hm1⟩ ∉ p₁.support := by
      intro hmem
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | heq
      · rcases hpsup _ hmem with ⟨i, _, heq⟩ | ⟨i, hi, heq⟩
        · exact hab_disj i ⟨m + 1, hm1⟩ heq.symm
        · have hval : m + 1 = i.1 := congrArg Fin.val (hb_inj heq)
          omega
      · exact hab_disj ⟨m + 1, hm1⟩ ⟨m + 1, hm1⟩ heq.symm
    refine ⟨p₁.concat (hleft ⟨m + 1, hm1⟩), hp₁.concat hb_not (hleft ⟨m + 1, hm1⟩), ?_, ?_⟩
    · simp [p₁, hplen]; omega
    · intro v hv
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · rcases hpsup v hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · left; exact ⟨i, by omega, rfl⟩
          · right; exact ⟨i, by omega, rfl⟩
        · left; exact ⟨⟨m + 1, hm1⟩, le_rfl, rfl⟩
      · right; exact ⟨⟨m + 1, hm1⟩, le_rfl, rfl⟩

/-- If `G[S]` contains `TK_d^{(2)}`, then `G` contains cycles of every even length `2 * l` for `3 ≤ l ≤ d`. -/
theorem tk2_even_cycles (G : SimpleGraph V) (S : Finset V) {d : ℕ}
    (hsub : HasKSubdivision G S d) :
    ∀ l ∈ Finset.Icc 3 d, 2 * l ∈ cycleLengths G := by
  classical
  rcases hsub with ⟨A, sub, hAS, hA_card, hsub_prop, hsub_inj⟩
  intro l hl
  rw [Finset.mem_Icc] at hl
  obtain ⟨hl3, hld⟩ := hl
  obtain ⟨B, hBA, hB_card⟩ := Finset.exists_subset_card_eq (hld.trans_eq hA_card.symm)
  let e : Fin l ≃ B := (Fintype.equivFinOfCardEq (by simp [hB_card])).symm
  let a : Fin l → V := fun i => (e i).1
  have ha_mem : ∀ i : Fin l, a i ∈ A := fun i => hBA (e i).2
  have ha_inj : Function.Injective a := fun i j hij => e.injective (Subtype.ext hij)
  have hl_pos : 0 < l := by omega
  let next (i : Fin l) : Fin l := ⟨(i.1 + 1) % l, Nat.mod_lt _ hl_pos⟩
  have hne_next : ∀ i : Fin l, a i ≠ a (next i) := by
    intro i h
    have hi := ha_inj h
    have hval : i.1 = (i.1 + 1) % l := congrArg Fin.val hi
    by_cases hlast : i.1 + 1 < l
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : i.1 + 1 = l := by omega
      rw [this, Nat.mod_self] at hval; omega
  let b : Fin l → V := fun i => sub {a i, a (next i)}
  have hb_notin_A : ∀ i, b i ∉ A := fun i =>
    (Finset.mem_sdiff.mp (hsub_prop _ (ha_mem i) _ (ha_mem (next i)) (hne_next i)).1).2
  have hb_adj_left : ∀ i, G.Adj (a i) (b i) := fun i =>
    (hsub_prop _ (ha_mem i) _ (ha_mem (next i)) (hne_next i)).2.1
  have hb_adj_right : ∀ i, G.Adj (b i) (a (next i)) := fun i =>
    (hsub_prop _ (ha_mem i) _ (ha_mem (next i)) (hne_next i)).2.2.symm
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hset := hsub_inj _ (ha_mem i) _ (ha_mem (next i)) (hne_next i)
      _ (ha_mem j) _ (ha_mem (next j)) (hne_next j) hij
    have hmem1 : a i ∈ ({a j, a (next j)} : Finset V) := by rw [← hset]; simp
    have hmem2 : a (next i) ∈ ({a j, a (next j)} : Finset V) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · exact ha_inj h1
    · rcases hmem2 with h2 | h2
      · have h1v : i.1 = (j.1 + 1) % l := congrArg Fin.val (ha_inj h1)
        have h2v : (i.1 + 1) % l = j.1 := congrArg Fin.val (ha_inj h2)
        have hi_lt : i.1 < l := i.2
        have hj_lt : j.1 < l := j.2
        by_cases hjl : j.1 + 1 < l
        · rw [Nat.mod_eq_of_lt hjl] at h1v
          by_cases hil : i.1 + 1 < l
          · rw [Nat.mod_eq_of_lt hil] at h2v; omega
          · have : i.1 + 1 = l := by omega
            rw [this, Nat.mod_self] at h2v; omega
        · have : j.1 + 1 = l := by omega
          rw [this, Nat.mod_self] at h1v
          have hil : i.1 + 1 < l := by omega
          rw [Nat.mod_eq_of_lt hil] at h2v; omega
      · exact absurd (ha_inj (h1.trans h2.symm)) (fun h => hne_next i (congrArg a h))
  have hab_disj : ∀ i j : Fin l, a i ≠ b j := fun i j heq =>
    hb_notin_A j (heq ▸ ha_mem i)
  have hright_step : ∀ (k : ℕ) (hk : k + 1 < l), G.Adj (b ⟨k, by omega⟩) (a ⟨k + 1, hk⟩) := by
    intro k hk
    have hnext_eq : next ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext; simp [next, Nat.mod_eq_of_lt hk]
    exact hnext_eq ▸ hb_adj_right ⟨k, by omega⟩
  obtain ⟨p, hp, hplen, _⟩ :=
    exists_alt_path G a b ha_inj hb_inj hab_disj hb_adj_left hright_step (l - 1) (by omega)
  have hlast_next : next ⟨l - 1, by omega⟩ = ⟨0, hl_pos⟩ := by
    apply Fin.ext; dsimp [next]
    have : l - 1 + 1 = l := by omega
    rw [this, Nat.mod_self]
  have hclose : G.Adj (a ⟨0, hl_pos⟩) (b ⟨l - 1, by omega⟩) :=
    (hlast_next ▸ hb_adj_right ⟨l - 1, by omega⟩).symm
  have hcyc := cycle_of_adj_and_path G hclose p hp (by rw [hplen]; omega)
  rw [hplen] at hcyc
  have heq : 2 * (l - 1) + 1 + 1 = 2 * l := by omega
  rwa [heq] at hcyc

end SubdivisionAndEvenCycles

end Jsp0083
