import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

/-!
# JSP-000083 (Erdős Problem #65): Core Definitions & Basic Lemmas

Defines:
- `Jsp0083.cycleLengths` (matching `FormalConjecturesForMathlib`'s `SimpleGraph.cycleLengths` verbatim)
- `Jsp0083.cycleLengthsFinset`, `Jsp0083.harmonicCycleSum`, `Jsp0083.harmonicEvenSum`
- Bridge lemmas between `finsum` (`∑ᶠ`) and `Finset.sum`, and cycle lengths via `Walk.IsCycle`
- Harmonic sum inequalities (`harmonic_interval_lower_bound`, `harmonicEvenSum_le_half_log`)
- Graph neighborhood/ball operators inside a vertex subset `S : Finset V`
- Sublinear expanders (`rho`, `IsSublinearExpander`), limited contact (`HasLimitedContact`),
  vertex expansions (`IsExpansion`), adjusters (`IsAdjuster`), and 1-subdivisions (`HasKSubdivision`).
-/

open Finset Function

namespace Jsp0083

section CycleLengths

variable {V : Type*} (G : SimpleGraph V)

/-- The set of lengths of cycles in `G`, matching `SimpleGraph.cycleLengths` verbatim. -/
def cycleLengths (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

lemma mem_cycleLengths_iff {m : ℕ} :
    m ∈ cycleLengths G ↔ ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m :=
  Iff.rfl

lemma cycleLengths_mono {G H : SimpleGraph V} (h : G ≤ H) :
    cycleLengths G ⊆ cycleLengths H := by
  rintro m ⟨a, w, hw, rfl⟩
  exact ⟨a, w.map (SimpleGraph.Hom.ofLE h), hw.map Function.injective_id, by simp⟩

lemma three_le_of_mem_cycleLengths {m : ℕ} (hm : m ∈ cycleLengths G) : 3 ≤ m := by
  rcases hm with ⟨a, w, hw, rfl⟩
  exact hw.three_le_length

lemma mem_cycleLengths_le_card [Fintype V] {m : ℕ} (hm : m ∈ cycleLengths G) :
    m ≤ Fintype.card V := by
  rcases hm with ⟨a, w, hw, rfl⟩
  have hnd : w.support.tail.Nodup := hw.support_nodup
  have hlen : w.support.tail.length = w.length := by
    have h1 := w.length_support
    have h2 : w.support.length = w.support.tail.length + 1 := by
      cases hs : w.support with
      | nil => exact absurd hs w.support_ne_nil
      | cons _ tl => simp
    omega
  rw [← hlen]
  exact hnd.length_le_card

lemma cycleLengths_subset_Icc [Fintype V] :
    cycleLengths G ⊆ (Finset.Icc 3 (Fintype.card V) : Set ℕ) := by
  intro m hm
  simp only [Finset.coe_Icc, Set.mem_Icc]
  exact ⟨three_le_of_mem_cycleLengths G hm, mem_cycleLengths_le_card G hm⟩

lemma cycleLengths_finite [Fintype V] : (cycleLengths G).Finite :=
  (Finset.Icc 3 (Fintype.card V)).finite_toSet.subset (cycleLengths_subset_Icc G)

/-- The finite set of cycle lengths of a finite graph `G`. -/
noncomputable def cycleLengthsFinset [Fintype V] (G : SimpleGraph V) : Finset ℕ :=
  (cycleLengths_finite G).toFinset

@[simp]
lemma mem_cycleLengthsFinset [Fintype V] {m : ℕ} :
    m ∈ cycleLengthsFinset G ↔ m ∈ cycleLengths G :=
  Set.Finite.mem_toFinset _

/-- Harmonic sum of cycle lengths of a finite graph `G`. -/
noncomputable def harmonicCycleSum [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ l ∈ cycleLengthsFinset G, (1 : ℝ) / l

/-- Bridge lemma: `∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a` agrees with `harmonicCycleSum G`. -/
lemma finsum_cycleLengths_eq_harmonicCycleSum [Fintype V] :
    (∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a) = harmonicCycleSum G := by
  classical
  have hfin : (cycleLengths G).Finite := cycleLengths_finite G
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rfl

lemma harmonicCycleSum_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    harmonicCycleSum G ≤ harmonicCycleSum H := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [mem_cycleLengthsFinset] at hm ⊢
    exact cycleLengths_mono h hm
  · intro i _ _
    positivity

lemma harmonicCycleSum_ge_of_subset [Fintype V] (S : Finset ℕ)
    (hS : ∀ m ∈ S, m ∈ cycleLengths G) :
    ∑ l ∈ S, (1 : ℝ) / l ≤ harmonicCycleSum G := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [mem_cycleLengthsFinset]
    exact hS m hm
  · intro i _ _
    positivity

/-- The target harmonic even sum `∑_{l=2}^k 1/(2l)` of `K_{k, n-k}`. -/
noncomputable def harmonicEvenSum (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 k, (1 : ℝ) / (2 * l)

/-- Even cycle from a path between adjacent vertices. -/
lemma cycle_of_adj_and_path {u v : V} (hadj : G.Adj u v)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    p.length + 1 ∈ cycleLengths G := by
  refine ⟨v, SimpleGraph.Walk.cons hadj.symm p, ?_, by simp⟩
  have hne : u ≠ v := hadj.ne
  have hne_edges : s(v, u) ∉ p.edges := by
    intro hmem
    -- If s(v, u) ∈ p.edges, since p is a path from u to v, p must be a single edge u -- v, contradicting hlen ≥ 2.
    cases p with
    | nil => simp at hlen
    | @cons _ w _ hadj1 q =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmemq
      · have hwv : w = v := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h1.symm hne
          · exact h1.symm
        subst hwv
        have hqnil : q.Nil := SimpleGraph.Walk.isPath_iff_nil.mp hp.of_cons
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.Nil.length_eq_zero hqnil] at hlen
        omega
      · have hu_in : u ∈ q.support := by
          have := SimpleGraph.Walk.fst_mem_support_of_mem_edges q (Sym2.eq_swap ▸ hmemq)
          exact this
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hu_in
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_cons]
    exact ⟨hp.isTrail, hne_edges⟩
  · simpa using hp.support_nodup

end CycleLengths

section HarmonicBounds

/-- Standard elementary bound: for `n ≥ 1`, `log ((n + 1) / n) ≤ 1 / n`. -/
lemma log_succ_div_le_inv {n : ℕ} (hn : 1 ≤ n) :
    Real.log (((n : ℝ) + 1) / n) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : (((n : ℝ) + 1) / n) = 1 + 1 / (n : ℝ) := by field_simp
  rw [h1]
  have hpos : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
  have := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Lower bound on harmonic sum over `Finset.Icc a b` (`1 ≤ a ≤ b`):
`Real.log ((b + 1 : ℝ) / a) ≤ ∑ i ∈ Finset.Icc a b, (1 : ℝ) / i`. -/
lemma log_le_harmonic_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / a) ≤ ∑ i ∈ Finset.Icc a b, (1 : ℝ) / i := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact log_succ_div_le_inv ha
  | succ m hm ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ha_pos : (0 : ℝ) < a := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep := log_succ_div_le_inv hm1
    have hlog : Real.log ((((m + 1 : ℕ) : ℝ) + 1) / a) =
        Real.log (((m : ℝ) + 1) / a) + Real.log ((((m + 1 : ℕ) : ℝ) + 1) / (m + 1 : ℕ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [hlog]
    linarith

/-- Lower bound on even harmonic sum over `Finset.Icc a b`:
`(1 / 2) * Real.log ((b + 1 : ℝ) / a) ≤ ∑ l ∈ Finset.Icc a b, (1 : ℝ) / (2 * l)`. -/
lemma half_log_le_harmonic_even_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * Real.log (((b : ℝ) + 1) / a) ≤
      ∑ l ∈ Finset.Icc a b, (1 : ℝ) / (2 * (l : ℝ)) := by
  have h := log_le_harmonic_Icc ha hab
  have heq : ∑ l ∈ Finset.Icc a b, (1 : ℝ) / (2 * (l : ℝ)) =
      (1 / 2 : ℝ) * ∑ l ∈ Finset.Icc a b, (1 : ℝ) / (l : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [heq]
  linarith

/-- Lower bound for a subset of cycle lengths that hits `{2*l - 1, 2*l}` for every `l ∈ [a, b]`. -/
lemma harmonicCycleSum_ge_of_even_or_pred {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hcov : ∀ l ∈ Finset.Icc a b, 2 * l ∈ cycleLengths G ∨ 2 * l - 1 ∈ cycleLengths G) :
    (1 / 2 : ℝ) * Real.log (((b : ℝ) + 1) / a) ≤ harmonicCycleSum G := by
  classical
  -- Choose for each l ∈ [a, b] a witness f(l) ∈ {2l, 2l - 1} ∩ cycleLengths G.
  let f : ℕ → ℕ := fun l => if 2 * l ∈ cycleLengths G then 2 * l else 2 * l - 1
  have hf_mem : ∀ l ∈ Finset.Icc a b, f l ∈ cycleLengths G := by
    intro l hl
    dsimp [f]
    split_ifs with h
    · exact h
    · exact (hcov l hl).resolve_left h
  have hf_inj : Set.InjOn f (Finset.Icc a b : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    have hx_le : 2 * x - 1 ≤ f x ∧ f x ≤ 2 * x := by
      dsimp [f]; split_ifs <;> omega
    have hy_le : 2 * y - 1 ≤ f y ∧ f y ≤ 2 * y := by
      dsimp [f]; split_ifs <;> omega
    omega
  have hf_le : ∀ l ∈ Finset.Icc a b, (1 : ℝ) / (2 * (l : ℝ)) ≤ (1 : ℝ) / (f l : ℝ) := by
    intro l hl
    simp only [Finset.mem_Icc] at hl
    have hl_pos : (0 : ℝ) < (f l : ℝ) := by
      have : 1 ≤ f l := by dsimp [f]; split_ifs <;> omega
      exact_mod_cast this
    have hle : (f l : ℝ) ≤ 2 * (l : ℝ) := by
      have : f l ≤ 2 * l := by dsimp [f]; split_ifs <;> omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le hl_pos hle
  calc (1 / 2 : ℝ) * Real.log (((b : ℝ) + 1) / a)
      ≤ ∑ l ∈ Finset.Icc a b, (1 : ℝ) / (2 * (l : ℝ)) :=
        half_log_le_harmonic_even_Icc (by omega) hab
    _ ≤ ∑ l ∈ Finset.Icc a b, (1 : ℝ) / (f l : ℝ) :=
        Finset.sum_le_sum hf_le
    _ = ∑ m ∈ (Finset.Icc a b).image f, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_image (by intro x hx y hy h; exact hf_inj hx hy h)]
    _ ≤ harmonicCycleSum G := by
        apply harmonicCycleSum_ge_of_subset
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨l, hl, rfl⟩
        exact hf_mem l hl

end HarmonicBounds

section InducedNeighborhoodsAndBalls

variable {V : Type*} [DecidableEq V]

/-- Vertices in `S` adjacent to `u` in `G`. -/
noncomputable def nbrIn (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V :=
  by classical exact S.filter (fun v => G.Adj u v)

/-- Degree of `u` inside vertex subset `S`. -/
noncomputable def degIn (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ :=
  (nbrIn G S u).card

/-- External neighborhood of `A` inside `S`: vertices in `S \ A` adjacent to some vertex of `A`. -/
noncomputable def nbrSet (G : SimpleGraph V) (S A : Finset V) : Finset V :=
  by classical exact (S \ A).filter (fun v => ∃ u ∈ A, G.Adj u v)

omit [DecidableEq V] in
lemma mem_nbrIn {G : SimpleGraph V} {S : Finset V} {u v : V} :
    v ∈ nbrIn G S u ↔ v ∈ S ∧ G.Adj u v := by
  classical simp [nbrIn]

lemma mem_nbrSet {G : SimpleGraph V} {S A : Finset V} {v : V} :
    v ∈ nbrSet G S A ↔ v ∈ S ∧ v ∉ A ∧ ∃ u ∈ A, G.Adj u v := by
  classical simp [nbrSet, and_assoc]

lemma nbrSet_subset {G : SimpleGraph V} {S A : Finset V} :
    nbrSet G S A ⊆ S \ A := by
  classical exact Finset.filter_subset _ _

lemma disjoint_nbrSet {G : SimpleGraph V} {S A : Finset V} :
    Disjoint A (nbrSet G S A) := by
  rw [Finset.disjoint_left]
  intro x hx hmem
  exact (mem_nbrSet.mp hmem).2.1 hx

lemma nbrSet_mono_left {G : SimpleGraph V} {S₁ S₂ A : Finset V} (h : S₁ ⊆ S₂) :
    nbrSet G S₁ A ⊆ nbrSet G S₂ A := by
  intro v hv
  rw [mem_nbrSet] at hv ⊢
  exact ⟨h hv.1, hv.2⟩

lemma nbrSet_union_subset {G : SimpleGraph V} {S A B : Finset V} :
    nbrSet G S (A ∪ B) ⊆ nbrSet G S A ∪ nbrSet G S B := by
  intro v hv
  rw [mem_nbrSet] at hv
  rcases hv with ⟨hvS, hvAB, u, huAB, hadj⟩
  rw [Finset.mem_union] at hvAB huAB ⊢
  push Not at hvAB
  rcases huAB with huA | huB
  · left; exact mem_nbrSet.mpr ⟨hvS, hvAB.1, u, huA, hadj⟩
  · right; exact mem_nbrSet.mpr ⟨hvS, hvAB.2, u, huB, hadj⟩

lemma nbrSet_biUnion_subset {ι : Type*} [DecidableEq ι] {G : SimpleGraph V} {S : Finset V}
    (I : Finset ι) (f : ι → Finset V) :
    nbrSet G S (I.biUnion f) ⊆ I.biUnion (fun i => nbrSet G S (f i)) := by
  intro v hv
  rw [mem_nbrSet] at hv
  rcases hv with ⟨hvS, hvnot, u, hu, hadj⟩
  rw [Finset.mem_biUnion] at hu ⊢
  rcases hu with ⟨i, hi, hui⟩
  refine ⟨i, hi, mem_nbrSet.mpr ⟨hvS, ?_, u, hui, hadj⟩⟩
  intro hvi
  exact hvnot (Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩)

/-- Ball of radius `r` around `A` inside `S`. -/
noncomputable def ball (G : SimpleGraph V) (S A : Finset V) : ℕ → Finset V
  | 0 => A ∩ S
  | r + 1 => ball G S A r ∪ nbrSet G S (ball G S A r)

@[simp]
lemma ball_zero (G : SimpleGraph V) (S A : Finset V) :
    ball G S A 0 = A ∩ S := rfl

lemma ball_succ (G : SimpleGraph V) (S A : Finset V) (r : ℕ) :
    ball G S A (r + 1) = ball G S A r ∪ nbrSet G S (ball G S A r) := rfl

lemma ball_subset_S (G : SimpleGraph V) (S A : Finset V) (r : ℕ) :
    ball G S A r ⊆ S := by
  induction r with
  | zero => exact Finset.inter_subset_right
  | succ r ih =>
    rw [ball_succ]
    exact Finset.union_subset ih (nbrSet_subset.trans Finset.sdiff_subset)

lemma subset_ball_zero {G : SimpleGraph V} {S A : Finset V} (hA : A ⊆ S) :
    A ⊆ ball G S A 0 := by
  rw [ball_zero, Finset.inter_eq_left.mpr hA]

lemma ball_subset_ball_succ (G : SimpleGraph V) (S A : Finset V) (r : ℕ) :
    ball G S A r ⊆ ball G S A (r + 1) :=
  Finset.subset_union_left

lemma ball_mono_radius (G : SimpleGraph V) (S A : Finset V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ball G S A r₁ ⊆ ball G S A r₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (ball_subset_ball_succ G S A _)

lemma ball_mono_S {G : SimpleGraph V} {S₁ S₂ A : Finset V} (h : S₁ ⊆ S₂) (r : ℕ) :
    ball G S₁ A r ⊆ ball G S₂ A r := by
  induction r with
  | zero => exact Finset.inter_subset_inter_left h
  | succ r ih =>
    intro v hv
    rw [ball_succ, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · left; exact ih hv
    · rw [mem_nbrSet] at hv
      by_cases hmem : v ∈ ball G S₂ A r
      · left; exact hmem
      · right
        rcases hv with ⟨hvS1, _, u, hu, hadj⟩
        exact mem_nbrSet.mpr ⟨h hvS1, hmem, u, ih hu, hadj⟩

lemma ball_mono_A {G : SimpleGraph V} {S A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) (r : ℕ) :
    ball G S A₁ r ⊆ ball G S A₂ r := by
  induction r with
  | zero => exact Finset.inter_subset_inter_right h
  | succ r ih =>
    intro v hv
    rw [ball_succ, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · left; exact ih hv
    · rw [mem_nbrSet] at hv
      by_cases hmem : v ∈ ball G S A₂ r
      · left; exact hmem
      · right
        rcases hv with ⟨hvS, _, u, hu, hadj⟩
        exact mem_nbrSet.mpr ⟨hvS, hmem, u, ih hu, hadj⟩

lemma card_ball_succ (G : SimpleGraph V) (S A : Finset V) (r : ℕ) :
    (ball G S A (r + 1)).card = (ball G S A r).card + (nbrSet G S (ball G S A r)).card := by
  rw [ball_succ, Finset.card_union_of_disjoint disjoint_nbrSet]

lemma ball_add (G : SimpleGraph V) (S A : Finset V) (r₁ r₂ : ℕ) :
    ball G S A (r₁ + r₂) = ball G S (ball G S A r₁) r₂ := by
  induction r₂ with
  | zero =>
    simp [ball_zero, Finset.inter_eq_left.mpr (ball_subset_S G S A r₁)]
  | succ r₂ ih =>
    rw [← Nat.add_assoc, ball_succ, ball_succ, ih]

/-- Characterization of `ball G S A r` in terms of paths inside `S` of length `≤ r`. -/
lemma mem_ball_iff_exists_path (G : SimpleGraph V) (S A : Finset V) (r : ℕ) (v : V) :
    v ∈ ball G S A r ↔
      ∃ u ∈ A ∩ S, ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ r ∧ ∀ w ∈ p.support, w ∈ S := by
  induction r generalizing v with
  | zero =>
    constructor
    · intro hv
      refine ⟨v, hv, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, le_rfl, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact (Finset.mem_inter.mp hv).2
    · rintro ⟨u, hu, p, _, hlen, _⟩
      cases p with
      | nil => exact hu
      | cons _ _ => simp at hlen
  | succ r ih =>
    constructor
    · intro hv
      rw [ball_succ, Finset.mem_union] at hv
      rcases hv with hv | hv
      · rcases (ih v).mp hv with ⟨u, hu, p, hp, hlen, hsup⟩
        exact ⟨u, hu, p, hp, by omega, hsup⟩
      · rw [mem_nbrSet] at hv
        rcases hv with ⟨hvS, hvnot, x, hx, hadj⟩
        rcases (ih x).mp hx with ⟨u, hu, p, hp, hlen, hsup⟩
        have hv_not_p : v ∉ p.support := by
          intro hvp
          have hball : v ∈ ball G S A r := by
            rw [ih]
            let q := p.takeUntil v hvp
            refine ⟨u, hu, q, hp.takeUntil hvp, ?_, ?_⟩
            · exact (SimpleGraph.Walk.length_takeUntil_le_length p hvp).trans hlen
            · intro w hw
              exact hsup w (SimpleGraph.Walk.support_takeUntil_subset_support p hvp hw)
          exact hvnot hball
        refine ⟨u, hu, p.concat hadj, hp.concat hv_not_p hadj, ?_, ?_⟩
        · simp; omega
        · intro w hw
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hsup w hw
          · exact hvS
    · rintro ⟨u, hu, p, hp, hlen, hsup⟩
      cases hcases : p.length with
      | zero =>
        cases p with
        | nil =>
          exact ball_mono_radius G S A (Nat.zero_le _) hu
        | cons _ _ => simp at hcases
      | succ m =>
        -- Take the penultimate vertex of p
        have hne : ¬ p.Nil := by
          intro hnil
          rw [SimpleGraph.Walk.Nil.length_eq_zero hnil] at hcases
          omega
        -- Induct via reverse: p.reverse starts with an edge from v to some x
        cases hrev : p.reverse with
        | nil =>
          have : p.reverse.length = 0 := by rw [hrev]; rfl
          rw [SimpleGraph.Walk.length_reverse] at this
          omega
        | @cons _ x _ hadj q =>
          have hq_len : q.length ≤ r := by
            have h1 : (SimpleGraph.Walk.cons hadj q).length = p.length := by
              rw [← hrev, SimpleGraph.Walk.length_reverse]
            simp only [SimpleGraph.Walk.length_cons] at h1
            omega
          have hq_path : q.reverse.IsPath := by
            have hrp : p.reverse.IsPath := hp.reverse
            rw [hrev] at hrp
            exact hrp.of_cons.reverse
          have hq_sup : ∀ w ∈ q.reverse.support, w ∈ S := by
            intro w hw
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
            have : w ∈ p.reverse.support := by
              rw [hrev, SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ hw
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            exact hsup w this
          have hx_ball : x ∈ ball G S A r := by
            rw [ih]
            exact ⟨u, hu, q.reverse, hq_path, by simpa using hq_len, hq_sup⟩
          by_cases hv_ball : v ∈ ball G S A r
          · exact ball_subset_ball_succ G S A r hv_ball
          · rw [ball_succ, Finset.mem_union]
            right
            exact mem_nbrSet.mpr ⟨hsup v (SimpleGraph.Walk.end_mem_support p), hv_ball, x, hx_ball, hadj.symm⟩

/-- If `ball G S A r₁` and `ball G S B r₂` intersect, there is a path in `S` from `A` to `B`
of length at most `r₁ + r₂`. -/
lemma exists_path_of_ball_inter {G : SimpleGraph V} {S A B : Finset V} {r₁ r₂ : ℕ}
    (h : (ball G S A r₁ ∩ ball G S B r₂).Nonempty) :
    ∃ u ∈ A ∩ S, ∃ v ∈ B ∩ S, ∃ p : G.Walk u v,
      p.IsPath ∧ p.length ≤ r₁ + r₂ ∧ ∀ w ∈ p.support, w ∈ S := by
  rcases h with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  rcases (mem_ball_iff_exists_path G S A r₁ x).mp hx.1 with ⟨u, hu, p₁, _, hlen₁, hsup₁⟩
  rcases (mem_ball_iff_exists_path G S B r₂ x).mp hx.2 with ⟨v, hv, p₂, _, hlen₂, hsup₂⟩
  let q := (p₁.append p₂.reverse).bypass
  refine ⟨u, hu, v, hv, q, SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
  · calc q.length ≤ (p₁.append p₂.reverse).length := SimpleGraph.Walk.length_bypass_le_length _
      _ = p₁.length + p₂.length := by simp
      _ ≤ r₁ + r₂ := Nat.add_le_add hlen₁ hlen₂
  · intro w hw
    have hw' := SimpleGraph.Walk.support_bypass_subset_support _ hw
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw'
    rcases hw' with hw1 | hw2
    · exact hsup₁ w hw1
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
      exact hsup₂ w hw2

/-- Minimal subpath from `A` to `B`: internal vertices avoid `A ∪ B`, preserving support subset and length bound. -/
lemma exists_minimal_path_between {G : SimpleGraph V} {S A B : Finset V}
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (p : G.Walk u v) (hp : p.IsPath)
    (hsup : ∀ w ∈ p.support, w ∈ S) :
    ∃ u' ∈ A, ∃ v' ∈ B, ∃ q : G.Walk u' v',
      q.IsPath ∧ q.length ≤ p.length ∧
      (∀ w ∈ q.support, w ∈ S) ∧
      (∀ w ∈ q.support, w ∈ A → w = u') ∧
      (∀ w ∈ q.support, w ∈ B → w = v') := by
  classical
  -- Strong induction on p.length
  generalize hL : p.length = L
  induction L using Nat.strong_induction_on generalizing u v p with
  | h L ih =>
    by_cases hA_int : ∃ w ∈ p.support, w ∈ A ∧ w ≠ u
    · rcases hA_int with ⟨w, hwp, hwA, hwu⟩
      let q := p.dropUntil w hwp
      have hq_len : q.length < L := by
        have h1 := SimpleGraph.Walk.take_spec p hwp
        have h2 : (p.takeUntil w hwp).length + q.length = p.length := by
          rw [← SimpleGraph.Walk.length_append, h1]
        have hpos : 0 < (p.takeUntil w hwp).length := by
          cases ht : p.takeUntil w hwp with
          | nil => exact absurd rfl hwu
          | cons _ _ => simp
        omega
      rcases ih q.length hq_len hwA hv q (hp.dropUntil hwp)
        (fun x hx => hsup x (SimpleGraph.Walk.support_dropUntil_subset_support p hwp hx)) rfl with
        ⟨u', hu', v', hv', r, hrp, hrlen, hrsup, hrA, hrB⟩
      exact ⟨u', hu', v', hv', r, hrp, hrlen.trans (le_of_lt hq_len), hrsup, hrA, hrB⟩
    · by_cases hB_int : ∃ w ∈ p.support, w ∈ B ∧ w ≠ v
      · rcases hB_int with ⟨w, hwp, hwB, hwv⟩
        let q := p.takeUntil w hwp
        have hq_len : q.length < L := by
          have h1 := SimpleGraph.Walk.take_spec p hwp
          have h2 : q.length + (p.dropUntil w hwp).length = p.length := by
            rw [← SimpleGraph.Walk.length_append, h1]
          have hpos : 0 < (p.dropUntil w hwp).length := by
            cases hd : p.dropUntil w hwp with
            | nil => exact absurd rfl hwv
            | cons _ _ => simp
          omega
        rcases ih q.length hq_len hu hwB q (hp.takeUntil hwp)
          (fun x hx => hsup x (SimpleGraph.Walk.support_takeUntil_subset_support p hwp hx)) rfl with
          ⟨u', hu', v', hv', r, hrp, hrlen, hrsup, hrA, hrB⟩
        exact ⟨u', hu', v', hv', r, hrp, hrlen.trans (le_of_lt hq_len), hrsup, hrA, hrB⟩
      · push Not at hA_int hB_int
        exact ⟨u, hu, v, hv, p, hp, hL.le, hsup, hA_int, hB_int⟩

end InducedNeighborhoodsAndBalls

section ExpanderAndAdjusterDefs

variable {V : Type*} [DecidableEq V]

/-- Sublinear expansion function `ρ(x, ε₁, t)` from Komlós–Szemerédi / Liu–Montgomery. -/
noncomputable def rho (x ε₁ t : ℝ) : ℝ :=
  if x < t / 5 then 0 else ε₁ / (Real.log (15 * x / t)) ^ 2

/-- Induced subgraph `G[S]` is an `(ε₁, t)`-sublinear expander. -/
def IsSublinearExpander (G : SimpleGraph V) (S : Finset V) (ε₁ t : ℝ) : Prop :=
  ∀ X ⊆ S, t / 2 ≤ (X.card : ℝ) → (X.card : ℝ) ≤ (S.card : ℝ) / 2 →
    rho (X.card : ℝ) ε₁ t * (X.card : ℝ) ≤ ((nbrSet G S X).card : ℝ)

/-- Edge count of the induced subgraph `G[S]`. -/
noncomputable def edgesIn (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (∑ v ∈ S, degIn G S v) / 2

omit [DecidableEq V] in
lemma twice_edgesIn (G : SimpleGraph V) (S : Finset V) :
    2 * edgesIn G S = ∑ v ∈ S, degIn G S v := by
  classical
  -- Sum of degrees in G[S] is even since adjacency is symmetric and irreflexive.
  have heven : Even (∑ v ∈ S, degIn G S v) := by
    let H : SimpleGraph S := G.induce (S : Set V)
    have hdeg : ∀ v : S, degIn G S v.1 = H.degree v := by
      intro v
      dsimp [degIn, nbrIn, SimpleGraph.degree, SimpleGraph.neighborFinset]
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1
      ext x
      simp [H, and_comm]
    have hsum : ∑ v ∈ S, degIn G S v = ∑ v : S, H.degree v := by
      rw [← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun v _ => hdeg v
    rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact ⟨H.edgeFinset.card, by ring⟩
  rcases heven with ⟨m, hm⟩
  dsimp [edgesIn]
  omega

/-- Average degree of the induced subgraph `G[S]`. -/
noncomputable def avgDegIn (G : SimpleGraph V) (S : Finset V) : ℝ :=
  if S.card = 0 then 0 else (∑ v ∈ S, (degIn G S v : ℝ)) / (S.card : ℝ)

omit [DecidableEq V] in
lemma avgDegIn_eq_two_edges_div (G : SimpleGraph V) (S : Finset V) (hS : S.Nonempty) :
    avgDegIn G S = 2 * (edgesIn G S : ℝ) / (S.card : ℝ) := by
  have hne : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  rw [avgDegIn, if_neg hne]
  have h2 := twice_edgesIn G S
  have hcast : (∑ v ∈ S, (degIn G S v : ℝ)) = 2 * (edgesIn G S : ℝ) := by
    exact_mod_cast h2.symm
  rw [hcast]

/-- Vertex set `A` has `k`-limited contact with `Z` inside `S`. -/
def HasLimitedContact (G : SimpleGraph V) (S A Z : Finset V) (k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (nbrSet G S (ball G (S \ Z) A (i - 1)) ∩ Z).card ≤ k * i

/-- `F` is a `(D, m)`-expansion of `v` inside `S`. -/
def IsExpansion (G : SimpleGraph V) (S F : Finset V) (v : V) (D m : ℕ) : Prop :=
  F ⊆ S ∧ v ∈ F ∧ F.card = D ∧ F ⊆ ball G F {v} m

/-- `(v₁, F₁, v₂, F₂, A)` is a `(D, m, k)`-adjuster inside `S`. -/
structure IsAdjuster (G : SimpleGraph V) (S : Finset V) (D m k : ℕ) where
  v₁ : V
  F₁ : Finset V
  v₂ : V
  F₂ : Finset V
  A : Finset V
  hF₁_sub : F₁ ⊆ S
  hF₂_sub : F₂ ⊆ S
  hA_sub : A ⊆ S
  hdisj₁₂ : Disjoint F₁ F₂
  hdisj₁A : Disjoint F₁ A
  hdisj₂A : Disjoint F₂ A
  hexp₁ : IsExpansion G S F₁ v₁ D m
  hexp₂ : IsExpansion G S F₂ v₂ D m
  hA_card : A.card ≤ 10 * m * k
  baseLen : ℕ
  hpaths : ∀ i ≤ k, ∃ p : G.Walk v₁ v₂,
    p.IsPath ∧ p.length = baseLen + 2 * i ∧ ∀ w ∈ p.support, w ∈ A ∪ {v₁, v₂}

/-- `G[S]` contains a 1-subdivision of `K_d` (`TK_d^{(2)}`). -/
def HasKSubdivision (G : SimpleGraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∃ (A : Finset V) (sub : Finset V → V),
    A ⊆ S ∧ A.card = d ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → sub {x, y} ∈ S \ A ∧ G.Adj x (sub {x, y}) ∧ G.Adj y (sub {x, y})) ∧
    (∀ x₁ ∈ A, ∀ y₁ ∈ A, x₁ ≠ y₁ → ∀ x₂ ∈ A, ∀ y₂ ∈ A, x₂ ≠ y₂ →
      sub {x₁, y₁} = sub {x₂, y₂} → ({x₁, y₁} : Finset V) = {x₂, y₂})

end ExpanderAndAdjusterDefs

end Jsp0083
