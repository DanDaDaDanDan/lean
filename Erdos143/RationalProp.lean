import Erdos143.Basic
import Erdos143.AnalyticNT
import Erdos143.Bipartite
import Erdos143.Behrend
import Erdos143.GCDGraphs
import Erdos143.GCDStructure

/-!
# Key Propositions for Rationals and Reals (Sections 5 & 6 of KLL25)

Implements:
- `params2001`: `GCDParams` with `θ = 2.001` (`τ = 0.001`) and `M = exp 4`
- `iterate_step_1`, `iterate_step_2_denominators`: iterated GCD-graph extraction
- `hFn` & `core_sum_bound`: unified bound for `S₁` and `S₂` via Behrend's corollary and Halberstam–Richert
- `key_proposition_for_rationals` (Proposition 5.2 / Section 6 of KLL25)
- `key_proposition` (Proposition 2.10 / Section 5 of KLL25)
-/

namespace Erdos143

open Finset Nat Real GCDGraph
open scoped Classical

/-! ### Part 1: GCD Parameters and Iterated Subgraph Extraction -/

/-- Canonical parameters for Section 6 of KLL25: `θ = 2.001` (`τ = 0.001`), `M = exp 4`. -/
noncomputable def params2001 : GCDParams where
  θ := 2001 / 1000
  M := Real.exp 4
  hτ_pos := by norm_num
  hτ_lt := by norm_num
  hM := by linarith [Real.add_one_le_exp (4 : ℝ)]

lemma params2001_τ : params2001.τ = 1 / 1000 := by
  simp only [GCDParams.τ, params2001]; norm_num

/-- Transitivity of `IsExactSubgraph`. -/
lemma GCDGraph.IsExactSubgraph.trans {G₁ G₂ G₃ : GCDGraph}
    (h12 : G₁.IsExactSubgraph G₂) (h23 : G₂.IsExactSubgraph G₃) :
    G₁.IsExactSubgraph G₃ := by
  refine ⟨h12.1.trans h23.1, fun p hp => ?_⟩
  rw [mem_sdiff] at hp
  by_cases hp2 : p ∈ G₂.P
  · rw [h12.1.2.2.1 p hp2, h12.1.2.2.2 p hp2]
    have h := h23.2 p (mem_sdiff.mpr ⟨hp2, hp.2⟩)
    exact ⟨fun v hv => h.1 v (h12.1.1.2.1 hv), fun w hw => h.2 w (h12.1.1.2.2.1 hw)⟩
  · exact h12.2 p (mem_sdiff.mpr ⟨hp.1, hp2⟩)

/-- Transitivity of `IsNumExactSubgraph`. -/
lemma GCDGraph.IsNumExactSubgraph.trans {G₁ G₂ G₃ : GCDGraph}
    (h12 : G₁.IsNumExactSubgraph G₂) (h23 : G₂.IsNumExactSubgraph G₃) :
    G₁.IsNumExactSubgraph G₃ := by
  refine ⟨h12.1.trans h23.1, fun p hp => ?_⟩
  rw [mem_sdiff] at hp
  by_cases hp2 : p ∈ G₂.P
  · rw [h12.1.2.2.1 p hp2, h12.1.2.2.2 p hp2]
    have h := h23.2 p (mem_sdiff.mpr ⟨hp2, hp.2⟩)
    exact ⟨fun v hv => h.1 v (h12.1.1.2.1 hv), fun w hw => h.2 w (h12.1.1.2.2.1 hw)⟩
  · exact h12.2 p (mem_sdiff.mpr ⟨hp.1, hp2⟩)

/-- Iterated Phase 1 (`prop:SmallPrimes` + repeated `prop:IterationStep1`):
Starting from a non-trivial GCD graph `G` with `G.P = ∅`, produces a maximal exact GCD subgraph `G₁`
with `R(G₁) ⊆ {p > C₆}`, `R^♭(G₁) = ∅`, and `q(G₁) ≥ M^U * (q(G) / C₇)`. -/
lemma iterate_step_1 (P : GCDParams) {G : GCDGraph} (hG : G.NonTrivial) (hP0 : G.P = ∅) :
    ∃ G₁ : GCDGraph, G₁.IsExactSubgraph G ∧ G₁.NonTrivial ∧ G₁.IsMaximal P.θ ∧
      (∀ p ∈ G₁.R, P.C₆ < (p : ℝ)) ∧ G₁.RFlat P = ∅ ∧
      P.M ^ (G₁.P.filter (fun p : ℕ => P.C₆ < (p : ℝ) ∧ G₁.f p ≠ G₁.g p)).card *
        (G.quality P.θ / P.C₇) ≤ G₁.quality P.θ := by
  obtain ⟨G₀, hG₀_ex, hG₀_nt, hG₀_P, hG₀_R, hG₀_q⟩ := GCDGraph.small_primes_prop (P := P) hG
  obtain ⟨G₀', hG₀'_ex, hG₀'_P, hG₀'_f, hG₀'_g, hG₀'_max, hG₀'_q⟩ := G₀.exists_maximal_gcd_subgraph P.θ
  have hG₀'_nt : G₀'.NonTrivial := GCDGraph.nonTrivial_of_quality_pos (θ := P.θ) (by linarith [P.θ_gt_two])
    (lt_of_lt_of_le (div_pos (GCDGraph.quality_pos_of_nonTrivial _ hG) P.C₇_pos) (hG₀_q.trans hG₀'_q))
  have hG₀'_R : ∀ p ∈ G₀'.R, P.C₆ < (p : ℝ) := fun p hp =>
    hG₀_R p (GCDGraph.R_subset_of_subgraph hG₀'_ex.1 hp)
  have hG₀'_smallP : ∀ p ∈ G₀'.P, (p : ℝ) ≤ P.C₆ := fun p hp => by
    rw [hG₀'_P] at hp
    have h1 := hG₀_P hp
    rw [hP0, empty_union, mem_filter] at h1
    exact h1.2
  -- Strong induction on `n = H.R.card`:
  suffices hind : ∀ n : ℕ, ∀ H : GCDGraph, H.NonTrivial → H.IsMaximal P.θ →
      (∀ p ∈ H.R, P.C₆ < (p : ℝ)) → H.R.card ≤ n →
      ∃ H' : GCDGraph, H'.IsExactSubgraph H ∧ H'.NonTrivial ∧ H'.IsMaximal P.θ ∧
        (∀ p ∈ H'.R, P.C₆ < (p : ℝ)) ∧ H'.RFlat P = ∅ ∧
        (∀ p ∈ H'.P \ H.P, P.C₆ < (p : ℝ)) ∧
        P.M ^ ((H'.P \ H.P).filter (fun p => H'.f p ≠ H'.g p)).card * H.quality P.θ ≤ H'.quality P.θ by
    obtain ⟨G₁, hG₁_ex, hG₁_nt, hG₁_max, hG₁_R, hG₁_flat, hG₁_bigP, hG₁_q⟩ :=
      hind G₀'.R.card G₀' hG₀'_nt hG₀'_max hG₀'_R le_rfl
    have hfilt_eq : G₁.P.filter (fun p : ℕ => P.C₆ < (p : ℝ) ∧ G₁.f p ≠ G₁.g p) =
        (G₁.P \ G₀'.P).filter (fun p => G₁.f p ≠ G₁.g p) := by
      ext p; simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hp1, hbig, hne⟩
        exact ⟨⟨hp1, fun hp0 => by linarith [hG₀'_smallP p hp0]⟩, hne⟩
      · rintro ⟨⟨hp1, hnot0⟩, hne⟩
        exact ⟨hp1, hG₁_bigP p (mem_sdiff.mpr ⟨hp1, hnot0⟩), hne⟩
    refine ⟨G₁, hG₁_ex.trans (hG₀'_ex.trans hG₀_ex), hG₁_nt, hG₁_max, hG₁_R, hG₁_flat, ?_⟩
    rw [hfilt_eq]
    have hq0 : G.quality P.θ / P.C₇ ≤ G₀'.quality P.θ := hG₀_q.trans hG₀'_q
    exact (mul_le_mul_of_nonneg_left hq0 (pow_nonneg (by linarith [P.hM]) _)).trans hG₁_q
  intro n
  induction n with
  | zero =>
    intro H hH hmax hR hcard
    have hRemp : H.R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hflat : H.RFlat P = ∅ := by simp [GCDGraph.RFlat, hRemp]
    refine ⟨H, ⟨GCDGraph.IsSubgraph.refl H, fun p hp => by simp at hp⟩, hH, hmax, hR, hflat,
      fun p hp => by simp at hp, by simp⟩
  | succ n ih =>
    intro H hH hmax hR hcard
    by_cases hflat : (H.RFlat P).Nonempty
    · obtain ⟨H₁, hH₁_ex, hH₁_nt, hH₁_max, _, hH₁_Psub, hH₁_Rss, hH₁_q⟩ :=
        GCDGraph.iteration_step_1 (P := P) hH hR hflat
      have hH₁_R : ∀ p ∈ H₁.R, P.C₆ < (p : ℝ) := fun p hp => hR p (hH₁_Rss.1 hp)
      have hcard₁ : H₁.R.card ≤ n := by
        have := Finset.card_lt_card hH₁_Rss; omega
      obtain ⟨H', hH'_ex, hH'_nt, hH'_max, hH'_R, hH'_flat, hH'_bigP, hH'_q⟩ :=
        ih H₁ hH₁_nt hH₁_max hH₁_R hcard₁
      have hH₁_bigP : ∀ p ∈ H₁.P \ H.P, P.C₆ < (p : ℝ) := fun p hp => by
        rw [mem_sdiff] at hp
        have h1 := hH₁_Psub hp.1
        rw [mem_union] at h1
        exact hR p (h1.resolve_left hp.2)
      have hdisj : Disjoint ((H'.P \ H₁.P).filter (fun p => H'.f p ≠ H'.g p))
          ((H₁.P \ H.P).filter (fun p => H₁.f p ≠ H₁.g p)) :=
        Finset.disjoint_left.mpr fun p h1 h2 =>
          (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_sdiff.mp (mem_filter.mp h2).1).1
      have hunion : (H'.P \ H.P).filter (fun p => H'.f p ≠ H'.g p) =
          (H'.P \ H₁.P).filter (fun p => H'.f p ≠ H'.g p) ∪
          (H₁.P \ H.P).filter (fun p => H₁.f p ≠ H₁.g p) := by
        ext p; simp only [mem_filter, mem_sdiff, mem_union]
        constructor
        · rintro ⟨⟨hp', hnotH⟩, hne⟩
          by_cases hp1 : p ∈ H₁.P
          · right
            rw [hH'_ex.1.2.2.1 p hp1, hH'_ex.1.2.2.2 p hp1] at hne
            exact ⟨⟨hp1, hnotH⟩, hne⟩
          · exact Or.inl ⟨⟨hp', hp1⟩, hne⟩
        · rintro (⟨⟨hp', hnot1⟩, hne⟩ | ⟨⟨hp1, hnotH⟩, hne⟩)
          · exact ⟨⟨hp', fun hH_mem => hnot1 (hH₁_ex.1.2.1 hH_mem)⟩, hne⟩
          · refine ⟨⟨hH'_ex.1.2.1 hp1, hnotH⟩, ?_⟩
            rwa [hH'_ex.1.2.2.1 p hp1, hH'_ex.1.2.2.2 p hp1]
      refine ⟨H', hH'_ex.trans hH₁_ex, hH'_nt, hH'_max, hH'_R, hH'_flat, fun p hp => ?_, ?_⟩
      · rw [mem_sdiff] at hp
        by_cases hp1 : p ∈ H₁.P
        · exact hH₁_bigP p (mem_sdiff.mpr ⟨hp1, hp.2⟩)
        · exact hH'_bigP p (mem_sdiff.mpr ⟨hp.1, hp1⟩)
      · rw [hunion, card_union_of_disjoint hdisj, pow_add, mul_assoc]
        calc P.M ^ ((H'.P \ H₁.P).filter (fun p => H'.f p ≠ H'.g p)).card *
              (P.M ^ ((H₁.P \ H.P).filter (fun p => H₁.f p ≠ H₁.g p)).card * H.quality P.θ)
            ≤ P.M ^ ((H'.P \ H₁.P).filter (fun p => H'.f p ≠ H'.g p)).card * H₁.quality P.θ :=
              mul_le_mul_of_nonneg_left hH₁_q (pow_nonneg (by linarith [P.hM]) _)
          _ ≤ H'.quality P.θ := hH'_q
    · rw [Finset.not_nonempty_iff_eq_empty] at hflat
      refine ⟨H, ⟨GCDGraph.IsSubgraph.refl H, fun p hp => by simp at hp⟩, hH, hmax, hR, hflat,
        fun p hp => by simp at hp, by simp⟩

/-- Iterated Phase 2 (repeated `prop:IterationStep2-denominators`):
Starting from a maximal structured GCD graph `G₂` with `R(G₂) ⊆ {p > C₆}`, produces a maximal
structured numerator-exact GCD subgraph `G₃` with `R_-(G₃) = ∅`. -/
lemma iterate_step_2_denominators (P : GCDParams) {G₂ : GCDGraph} (hG₂ : G₂.NonTrivial)
    (hmax : G₂.IsMaximal P.θ) (hstruct : G₂.IsStructured) (hR_big : ∀ p ∈ G₂.R, P.C₆ < (p : ℝ)) :
    ∃ G₃ : GCDGraph, G₃.IsNumExactSubgraph G₂ ∧ G₃.NonTrivial ∧ G₃.IsMaximal P.θ ∧
      G₃.IsStructured ∧ G₃.RNeg = ∅ ∧ G₃.P \ G₂.P ⊆ G₂.R ∧
      (∀ p ∈ G₃.P \ G₂.P, G₃.f p ≤ 0 ∧ G₃.g p ≤ 0) ∧
      G₂.quality P.θ * ∏ p ∈ G₃.P \ G₂.P,
        (1 - (if G₃.f p = G₃.g p ∧ G₃.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
        (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G₃.quality P.θ := by
  suffices hind : ∀ n : ℕ, ∀ H : GCDGraph, H.NonTrivial → H.IsMaximal P.θ → H.IsStructured →
      (∀ p ∈ H.R, P.C₆ < (p : ℝ)) → H.RNeg.card ≤ n →
      ∃ H' : GCDGraph, H'.IsNumExactSubgraph H ∧ H'.NonTrivial ∧ H'.IsMaximal P.θ ∧
        H'.IsStructured ∧ H'.RNeg = ∅ ∧ H'.P \ H.P ⊆ H.R ∧
        (∀ p ∈ H'.P \ H.P, H'.f p ≤ 0 ∧ H'.g p ≤ 0) ∧
        H.quality P.θ * ∏ p ∈ H'.P \ H.P,
          (1 - (if H'.f p = H'.g p ∧ H'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
          (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ H'.quality P.θ by
    exact hind G₂.RNeg.card G₂ hG₂ hmax hstruct hR_big le_rfl
  intro n
  induction n with
  | zero =>
    intro H hH hmax' hstr hR hcard
    have hemp : H.RNeg = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨H, ⟨GCDGraph.IsSubgraph.refl H, fun p hp => by simp at hp⟩, hH, hmax', hstr, hemp,
      by simp, fun p hp => by simp at hp, by simp⟩
  | succ n ih =>
    intro H hH hmax' hstr hR hcard
    by_cases hneg : H.RNeg.Nonempty
    · obtain ⟨H₁, hH₁_ne, hH₁_nt, hH₁_max, _, hH₁_Psub, hH₁_Rneg, _, hH₁_fg, hH₁_q⟩ :=
        GCDGraph.iteration_step_2_denominators (P := P) hH hmax' hstr hR hneg
      have hH₁_str : H₁.IsStructured := hstr.of_subgraph hH₁_ne.1
      have hH₁_R : ∀ p ∈ H₁.R, P.C₆ < (p : ℝ) := fun p hp =>
        hR p (GCDGraph.R_subset_of_subgraph hH₁_ne.1 hp)
      have hcard₁ : H₁.RNeg.card ≤ n := by
        have := Finset.card_lt_card hH₁_Rneg; omega
      obtain ⟨H', hH'_ne, hH'_nt, hH'_max, hH'_str, hH'_neg, hH'_Psub, hH'_fg, hH'_q⟩ :=
        ih H₁ hH₁_nt hH₁_max hH₁_str hH₁_R hcard₁
      have hdisj : Disjoint (H'.P \ H₁.P) (H₁.P \ H.P) :=
        Finset.disjoint_left.mpr fun p h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
      have hunion : H'.P \ H.P = (H'.P \ H₁.P) ∪ (H₁.P \ H.P) := by
        ext p; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hp', hnotH⟩
          by_cases hp1 : p ∈ H₁.P
          · exact Or.inr ⟨hp1, hnotH⟩
          · exact Or.inl ⟨hp', hp1⟩
        · rintro (⟨hp', hnot1⟩ | ⟨hp1, hnotH⟩)
          · exact ⟨hp', fun hH_mem => hnot1 (hH₁_ne.1.2.1 hH_mem)⟩
          · exact ⟨hH'_ne.1.2.1 hp1, hnotH⟩
      have hH₁_sdiff_R : H₁.P \ H.P ⊆ H.R := fun p hp => by
        rw [mem_sdiff] at hp
        have h1 := hH₁_Psub hp.1
        rw [mem_union] at h1
        exact (mem_filter.mp (h1.resolve_left hp.2)).1
      refine ⟨H', hH'_ne.trans hH₁_ne, hH'_nt, hH'_max, hH'_str, hH'_neg, ?_, ?_, ?_⟩
      · rw [hunion]
        exact union_subset (hH'_Psub.trans (GCDGraph.R_subset_of_subgraph hH₁_ne.1)) hH₁_sdiff_R
      · intro p hp
        rw [hunion, mem_union] at hp
        rcases hp with hp1 | hp2
        · exact hH'_fg p hp1
        · have hp1' : p ∈ H₁.P := (mem_sdiff.mp hp2).1
          rw [hH'_ne.1.2.2.1 p hp1', hH'_ne.1.2.2.2 p hp1']
          exact hH₁_fg p hp2
      · rw [hunion, prod_union hdisj]
        have hcongr : ∏ p ∈ H₁.P \ H.P,
              (1 - (if H'.f p = H'.g p ∧ H'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
              (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) =
            ∏ p ∈ H₁.P \ H.P,
              (1 - (if H₁.f p = H₁.g p ∧ H₁.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
              (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
          refine prod_congr rfl fun p hp => ?_
          have hp1 := (mem_sdiff.mp hp).1
          rw [hH'_ne.1.2.2.1 p hp1, hH'_ne.1.2.2.2 p hp1]
        rw [hcongr]
        have hprod_nn : 0 ≤ ∏ p ∈ H'.P \ H₁.P,
            (1 - (if H'.f p = H'.g p ∧ H'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := prod_nonneg fun p hp => by
          have hp_big : P.C₆ < (p : ℝ) := hH₁_R p (hH'_Psub hp)
          have hp2 : (2 : ℝ) ≤ p := by linarith [P.C₆_ge_C₂, P.C₂_ge]
          have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
            calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hp2
              _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [P.τ_pos])
          have h1 : 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
          exact mul_nonneg (sq_nonneg _) (by linarith)
        calc H.quality P.θ * ((∏ p ∈ H'.P \ H₁.P, _) * (∏ p ∈ H₁.P \ H.P, _))
            = (H.quality P.θ * ∏ p ∈ H₁.P \ H.P, _) * (∏ p ∈ H'.P \ H₁.P, _) := by ring
          _ ≤ H₁.quality P.θ * (∏ p ∈ H'.P \ H₁.P, _) := mul_le_mul_of_nonneg_right hH₁_q hprod_nn
          _ ≤ H'.quality P.θ := hH'_q
    · rw [Finset.not_nonempty_iff_eq_empty] at hneg
      refine ⟨H, ⟨GCDGraph.IsSubgraph.refl H, fun p hp => by simp at hp⟩, hH, hmax', hstr, hneg,
        by simp, fun p hp => by simp at hp, by simp⟩

/-- Uniform lower bound `∏_{p ∈ S} (1 - 1 / p^{1 + τ/4}) ≥ exp(-2)` for `S ⊆ {p > C₆}`. -/
lemma prod_one_sub_rpow_ge (P : GCDParams) {S : Finset ℕ} (hS : ∀ p ∈ S, P.C₆ < (p : ℝ)) :
    Real.exp (-2) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
  have hterm_pos : ∀ p ∈ S, 0 < 1 - 1 / (p : ℝ) ^ (1 + P.τ / 4) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by linarith [hS p hp, P.C₆_ge_C₂, P.C₂_ge]
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
      calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hp2
        _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [P.τ_pos])
    have : 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := prod_pos hterm_pos
  rw [← Real.exp_log hprod_pos, Real.log_prod (fun p hp => (hterm_pos p hp).ne')]
  refine Real.exp_le_exp.mpr ?_
  have hterm_log : ∀ p ∈ S, -2 * (p : ℝ) ^ (-(1 + P.τ / 4)) ≤ Real.log (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by linarith [hS p hp, P.C₆_ge_C₂, P.C₂_ge]
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
      calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hp2
        _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [P.τ_pos])
    set t := 1 / (p : ℝ) ^ (1 + P.τ / 4)
    have ht0 : 0 ≤ t := by positivity
    have ht_half : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
    have hlo := (log_one_sub_bounds ht0 ht_half).1
    have ht_eq : (p : ℝ) ^ (-(1 + P.τ / 4)) = t := by
      simp only [t, one_div, Real.rpow_neg (by linarith : (0 : ℝ) ≤ p)]
    rw [ht_eq]
    nlinarith
  have hsum_le : ∑ p ∈ S, (p : ℝ) ^ (-(1 + P.τ / 4)) ≤ 1 := by
    have h1 := sum_rpow_neg_one_add_le (S := S) (x := P.C₆) (c := P.τ / 4)
      (by linarith [P.C₆_ge_C₂, P.C₂_ge]) (by linarith [P.τ_pos]) (by linarith [P.τ_lt]) hS
    refine h1.trans ?_
    have hC₆_pos : 0 < P.C₆ := by linarith [P.C₆_ge_C₂, P.C₂_ge]
    have hC₂_pos : 0 < P.C₂ := by linarith [P.C₂_ge]
    have hτ_pos := P.τ_pos
    rw [div_le_one (by positivity)]
    have hC₆_pow : P.C₂ ^ (2 : ℝ) ≤ P.C₆ ^ (P.τ / 4) := by
      calc P.C₂ ^ (2 : ℝ) ≤ P.C₂ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by norm_num)
        _ = (P.C₂ ^ (10 / P.τ)) ^ (P.τ / 4) := by
            rw [← Real.rpow_mul hC₂_pos.le]; congr 1; field_simp [hτ_pos.ne']; norm_num
        _ ≤ P.C₆ ^ (P.τ / 4) := Real.rpow_le_rpow (by positivity) P.C₆_ge_C₂_pow (by positivity)
    have hC₂_τ : 8 / P.τ ≤ P.C₂ ^ (2 : ℝ) := by
      have hC₁ : 8 / P.τ ≤ P.C₁ := by simp only [GCDParams.C₁]; exact div_le_div_of_nonneg_right (by norm_num) hτ_pos.le
      have hC₂_big : P.C₁ ≤ P.C₂ := by
        simp only [GCDParams.C₂]
        have h1 := P.C₁_ge; have h2 := P.hM
        have hcub : P.C₁ ≤ P.C₁ ^ 3 := by nlinarith [sq_nonneg P.C₁]
        nlinarith
      have hsq : P.C₂ ≤ P.C₂ ^ (2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one P.C₂]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by norm_num)
      linarith
    have h8 : 8 / P.τ ≤ P.C₆ ^ (P.τ / 4) := hC₂_τ.trans hC₆_pow
    rw [div_le_iff₀ hτ_pos] at h8
    linarith
  calc -2 ≤ -2 * ∑ p ∈ S, (p : ℝ) ^ (-(1 + P.τ / 4)) := by linarith
    _ = ∑ p ∈ S, -2 * (p : ℝ) ^ (-(1 + P.τ / 4)) := mul_sum ..
    _ ≤ ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := sum_le_sum hterm_log

/-! ### Part 2: Multiplicative Weight `h(n)` and Core Sum Bound for `S₁, S₂` -/

/-- The multiplicative weight `h(n) = ∏_{p ∣ n, p > z} exp(4z/p)` from Section 6 of KLL25. -/
noncomputable def hFn (z : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), Real.exp (4 * z / p)

lemma hFn_isBoundedMult {z : ℝ} (_hz : 1 ≤ z) : IsBoundedMult (hFn z) (Real.exp 4) where
  map_zero := by simp [hFn]
  map_one := by simp [hFn]
  nonneg := fun n => by
    dsimp [hFn]; split_ifs
    · rfl
    · exact prod_nonneg fun _ _ => (Real.exp_pos _).le
  map_mul_coprime := fun a b hcop => by
    dsimp [hFn]
    rcases eq_or_ne a 0 with rfl | ha0; simp
    rcases eq_or_ne b 0 with rfl | hb0; simp
    rw [if_neg (mul_ne_zero ha0 hb0), if_neg ha0, if_neg hb0]
    have hdisj : Disjoint (a.primeFactors.filter (fun p : ℕ => z < (p : ℝ)))
        (b.primeFactors.filter (fun p : ℕ => z < (p : ℝ))) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        (Nat.mem_primeFactors.mp (mem_filter.mp h1).1).1.not_dvd_one
          (Nat.dvd_gcd (Nat.mem_primeFactors.mp (mem_filter.mp h1).1).2.1
            (Nat.mem_primeFactors.mp (mem_filter.mp h2).1).2.1 |>.trans (by rw [hcop.gcd_eq_one]))
    rw [Nat.primeFactors_mul ha0 hb0, filter_union, prod_union hdisj]
  prime_pow_le := fun p a hp ha => by
    dsimp [hFn]
    rw [if_neg (pow_ne_zero a hp.ne_zero), Nat.primeFactors_pow p (by omega), hp.primeFactors]
    by_cases hgt : z < (p : ℝ)
    · have : ({p} : Finset ℕ).filter (fun r : ℕ => z < (r : ℝ)) = {p} := by ext r; simp; rintro rfl; exact hgt
      rw [this, prod_singleton]
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)]; nlinarith
    · have : ({p} : Finset ℕ).filter (fun r : ℕ => z < (r : ℝ)) = ∅ := by ext r; simp; rintro rfl; exact le_of_not_gt hgt
      rw [this, prod_empty]
      exact Real.one_le_exp (by norm_num)

lemma hFn_ge_one {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : n ≠ 0) : 1 ≤ hFn z n := by
  dsimp [hFn]; rw [if_neg hn]
  exact Finset.one_le_prod fun p _ => Real.one_le_exp (by positivity)

lemma hFn_prime (z : ℝ) {p : ℕ} (hp : p.Prime) :
    hFn z p = if z < (p : ℝ) then Real.exp (4 * z / p) else 1 := by
  dsimp [hFn]; rw [if_neg hp.ne_zero, hp.primeFactors]
  split_ifs with hgt
  · have : ({p} : Finset ℕ).filter (fun r : ℕ => z < (r : ℝ)) = {p} := by ext r; simp; rintro rfl; exact hgt
    rw [this, prod_singleton]
  · have : ({p} : Finset ℕ).filter (fun r : ℕ => z < (r : ℝ)) = ∅ := by ext r; simp; rintro rfl; exact le_of_not_gt hgt
    rw [this, prod_empty]

lemma hFn_eq_exp_sum {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    hFn z n = Real.exp (4 * z * ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p) := by
  dsimp [hFn]; rw [if_neg hn, ← Real.exp_sum, mul_sum]
  congr 1; refine sum_congr rfl fun p _ => by ring

/-- Uniform bound `∑_{p ≤ N} (h(p) - 1) / p ≤ 8 * exp 4` (`Eq:hfunction_average`). -/
lemma sum_hFn_sub_one_div_p_le {z : ℝ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ p ∈ primesLE N, (hFn z p - 1) / p ≤ 8 * Real.exp 4 := by
  -- Bound each term by `4 * exp 4 * z / p^2` for `p > z` and `0` for `p ≤ z`
  have hterm : ∀ p ∈ primesLE N, (hFn z p - 1) / p ≤
      if z < (p : ℝ) then 4 * Real.exp 4 * z / (p : ℝ) ^ 2 else 0 := by
    intro p hp
    have hpp := (mem_primesLE.mp hp).2
    rw [hFn_prime z hpp]
    split_ifs with hgt
    · have ht_le : 4 * z / (p : ℝ) ≤ 4 := by rw [div_le_iff₀ (by exact_mod_cast hpp.pos : (0 : ℝ) < p)]; nlinarith
      have hexp_sub : Real.exp (4 * z / p) - 1 ≤ (4 * z / p) * Real.exp 4 := by
        have h1 := Real.add_one_le_exp (-(4 * z / (p : ℝ)))
        rw [Real.exp_neg] at h1
        have hpos : 0 < Real.exp (4 * z / p) := Real.exp_pos _
        have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at h2
        have h3 : Real.exp (4 * z / p) - 1 ≤ (4 * z / p) * Real.exp (4 * z / p) := by linarith
        exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht_le) (by positivity))
      calc (Real.exp (4 * z / p) - 1) / p ≤ ((4 * z / p) * Real.exp 4) / p :=
            div_le_div_of_nonneg_right hexp_sub (by positivity)
        _ = 4 * Real.exp 4 * z / (p : ℝ) ^ 2 := by ring
    · simp
  -- Bound `∑_{n ∈ Icc (⌊z⌋₊ + 1) N} 1 / n^2 ≤ 1 / ⌊z⌋₊ ≤ 2 / z`
  set M := ⌊z⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hz)
  have hM_ge : z / 2 ≤ (M : ℝ) := by
    have h1 : z < (M : ℝ) + 1 := Nat.lt_floor_add_one z
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have htel : ∑ n ∈ Icc (M + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
    rcases lt_or_ge N (M + 1) with hlt | hge
    · rw [Icc_eq_empty_of_lt hlt, sum_empty]; positivity
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
      rw [hk]
      have hstep : ∀ n ∈ Icc (M + 1) (k + (M + 1)),
          (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := fun n hn => by
        have hn2 : (2 : ℝ) ≤ n := by have := (mem_Icc.mp hn).1; exact_mod_cast (by omega : 2 ≤ n)
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have hsum_tel : ∀ j : ℕ, ∑ n ∈ Icc (M + 1) (j + (M + 1)), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (M : ℝ) - 1 / ((j + (M + 1) : ℕ) : ℝ) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show j + 1 + (M + 1) = (j + (M + 1)) + 1 by omega,
              sum_Icc_succ_top (by omega : M + 1 ≤ j + (M + 1) + 1), ih]
          have : (((j + (M + 1) + 1 : ℕ) : ℝ) - 1) = ((j + (M + 1) : ℕ) : ℝ) := by push_cast; ring
          rw [this]; ring
      calc ∑ n ∈ Icc (M + 1) (k + (M + 1)), (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Icc (M + 1) (k + (M + 1)), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := sum_le_sum hstep
        _ = 1 / (M : ℝ) - 1 / ((k + (M + 1) : ℕ) : ℝ) := hsum_tel k
        _ ≤ 1 / (M : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((k + (M + 1) : ℕ) : ℝ) by positivity]
  have hsub : (primesLE N).filter (fun p : ℕ => z < (p : ℝ)) ⊆ Icc (M + 1) N := fun p hp => by
    rw [mem_filter, mem_primesLE] at hp
    refine mem_Icc.mpr ⟨?_, hp.1.1⟩
    have : M < p := Nat.floor_lt (by linarith) |>.mpr hp.2
    omega
  calc ∑ p ∈ primesLE N, (hFn z p - 1) / p
      ≤ ∑ p ∈ primesLE N, if z < (p : ℝ) then 4 * Real.exp 4 * z / (p : ℝ) ^ 2 else 0 := sum_le_sum hterm
    _ = ∑ p ∈ (primesLE N).filter (fun p : ℕ => z < (p : ℝ)), 4 * Real.exp 4 * z * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        rw [← sum_filter]; refine sum_congr rfl fun p _ => by ring
    _ = 4 * Real.exp 4 * z * ∑ p ∈ (primesLE N).filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 :=
        (mul_sum _ _ _).symm
    _ ≤ 4 * Real.exp 4 * z * ∑ n ∈ Icc (M + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ 4 * Real.exp 4 * z * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left htel (by positivity)
    _ ≤ 4 * Real.exp 4 * z * (2 / z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
    _ = 8 * Real.exp 4 := by field_simp; ring

/-- `eq:controlled loss of Euler factors`: For `x ≥ exp(exp 4)`, `Z = exp(sqrt(log log x))`,
and `1 ≤ M ≤ x`, we have `∏_{p ∣ M, p > Z} (1 - 1/p)⁻¹ ≤ C * sqrt(log log x)`. -/
lemma prod_inv_one_sub_gt_Z_le :
    ∃ C > 0, ∀ {x : ℝ}, Real.exp (Real.exp 4) ≤ x →
      ∀ {M : ℕ}, 1 ≤ M → (M : ℝ) ≤ x →
        let Z := Real.exp (Real.sqrt (Real.log (Real.log x)))
        ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹ ≤
          C * Real.sqrt (Real.log (Real.log x)) := by
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  refine ⟨2 * Real.exp (4 + 2 * C₂), by positivity, fun {x} hx {M} hM1 hMx => ?_⟩
  intro Z
  have hlx : Real.exp 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hllx : 4 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hlx; rwa [Real.log_exp] at this
  have hsq : 2 ≤ Real.sqrt (Real.log (Real.log x)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hllx
  have hZ2 : 2 ≤ Z := (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
    (Real.exp_le_exp.mpr hsq)
  have hx3 : 3 ≤ x := (by linarith [Real.add_one_le_exp (4 : ℝ), Real.add_one_le_exp (Real.exp 4)] : (3 : ℝ) ≤ Real.exp (Real.exp 4)).trans hx
  -- Convert product to `exp(∑_{p ∣ M, p > Z} (1/p + 2/p^2))`
  have hprod_le : ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp (∑ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p + 2) := by
    have hfac : ∀ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)),
        (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2) := fun p hp => by
      have hpp := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have ht_half : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have hlo := (log_one_sub_bounds (by positivity) ht_half).1
      have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
      rw [← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
      refine Real.exp_le_exp.mpr ?_
      have : 2 * ((1 : ℝ) / p) ^ 2 = 2 / (p : ℝ) ^ 2 := by ring
      linarith
    calc ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹
        ≤ ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), Real.exp ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2) :=
          prod_le_prod (fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
            have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            exact inv_nonneg.mpr (by linarith)) hfac
      _ = Real.exp (∑ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), ((1 : ℝ) / p + 2 / (p : ℝ) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p + 2) := by
          rw [sum_add_distrib]
          refine Real.exp_le_exp.mpr (add_le_add le_rfl ?_)
          have hsub : M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)) ⊆ primesLE M := fun p hp => by
            have hm := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
            exact mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) hm.2.1, hm.1⟩
          have h2 : ∑ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (2 : ℝ) / (p : ℝ) ^ 2 =
              2 * ∑ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [h2]
          have h1 := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_prime_inv_sq_le M)
          linarith
  have hsum_gt := sum_inv_p_primeFactors_gt_le hM1 hx3 hMx (Z := Z)
  have hsum_primes : ∑ p ∈ (primesLE ⌊Real.log x + 2⌋₊).filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p ≤
      Real.log (2 * Real.sqrt (Real.log (Real.log x))) + 2 * C₂ := by
    by_cases hle : Real.log x + 2 ≤ Z
    · have hemp : (primesLE ⌊Real.log x + 2⌋₊).filter (fun p : ℕ => Z < (p : ℝ)) = ∅ := by
        ext p; simp only [mem_filter, mem_primesLE, notMem_empty, iff_false, not_and, not_lt]
        intro ⟨hp1, _⟩
        exact (Nat.cast_le.mpr hp1).trans ((Nat.floor_le (by linarith [Real.exp_pos 4])).trans hle)
      rw [hemp, sum_empty]
      have : 0 ≤ Real.log (2 * Real.sqrt (Real.log (Real.log x))) := Real.log_nonneg (by linarith)
      linarith
    · push Not at hle
      have hsub : (primesLE ⌊Real.log x + 2⌋₊).filter (fun p : ℕ => Z < (p : ℝ)) =
          primesLE ⌊Real.log x + 2⌋₊ \ primesLE ⌊Z⌋₊ := by
        ext p; simp only [mem_filter, mem_sdiff, mem_primesLE]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, h2⟩, fun h => by linarith [(Nat.cast_le.mpr h.1).trans (Nat.floor_le (by linarith))]⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          by_contra h4; push Not at h4; exact h3 ⟨Nat.le_floor h4, h2⟩
      rw [hsub]
      have hinc : primesLE ⌊Z⌋₊ ⊆ primesLE ⌊Real.log x + 2⌋₊ := fun p hp =>
        mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans (Nat.floor_mono hle.le), (mem_primesLE.mp hp).2⟩
      have hdiff : ∑ p ∈ primesLE ⌊Real.log x + 2⌋₊ \ primesLE ⌊Z⌋₊, (1 : ℝ) / p =
          ∑ p ∈ primesLE ⌊Real.log x + 2⌋₊, (1 : ℝ) / p - ∑ p ∈ primesLE ⌊Z⌋₊, (1 : ℝ) / p := by
        have := sum_sdiff hinc (f := fun p : ℕ => (1 : ℝ) / p); linarith
      rw [hdiff]
      have hm1 := (abs_le.mp (hM2 (Real.log x + 2) (by linarith))).2
      have hm2 := (abs_le.mp (hM2 Z hZ2)).1
      have hlogZ : Real.log Z = Real.sqrt (Real.log (Real.log x)) := Real.log_exp _
      have hlx_gt2 : 2 ≤ Real.log x := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans hlx
      have hlog_add : Real.log (Real.log x + 2) ≤ 2 * Real.log (Real.log x) := by
        have h1 : Real.log x + 2 ≤ 2 * Real.log x := by linarith
        calc Real.log (Real.log x + 2) ≤ Real.log (2 * Real.log x) := Real.log_le_log (by linarith) h1
          _ = Real.log 2 + Real.log (Real.log x) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 2 * Real.log (Real.log x) := by linarith [Real.log_two_lt_d9]
      have hdiv_eq : 2 * Real.log (Real.log x) / Real.sqrt (Real.log (Real.log x)) =
          2 * Real.sqrt (Real.log (Real.log x)) := by
        have hpos : 0 < Real.sqrt (Real.log (Real.log x)) := by linarith
        rw [div_eq_iff hpos.ne']
        have : Real.sqrt (Real.log (Real.log x)) * Real.sqrt (Real.log (Real.log x)) = Real.log (Real.log x) :=
          Real.mul_self_sqrt (by linarith)
        nlinarith
      have hlog_comp : Real.log (Real.log (Real.log x + 2)) - Real.log (Real.log Z) ≤
          Real.log (2 * Real.sqrt (Real.log (Real.log x))) := by
        rw [hlogZ, ← Real.log_div (Real.log_pos (by linarith)).ne' (by linarith), ← hdiv_eq]
        exact Real.log_le_log (div_pos (Real.log_pos (by linarith)) (by linarith))
          (div_le_div_of_nonneg_right hlog_add (by linarith))
      linarith
  calc ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹
      ≤ Real.exp (Real.log (2 * Real.sqrt (Real.log (Real.log x))) + (4 + 2 * C₂)) :=
        hprod_le.trans (Real.exp_le_exp.mpr (by linarith))
    _ = 2 * Real.exp (4 + 2 * C₂) * Real.sqrt (Real.log (Real.log x)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; ring

/-- Exact identity over pairs of disjoint subsets of `S` (used for `S'_{1,1}`):
`∑_{A ⊆ S} ∑_{B ⊆ S \ A} (∏_{p ∈ A} u p) * (∏_{p ∈ B} v p) * (∏_{p ∈ S \ (A ∪ B)} w p) = ∏_{p ∈ S} (u p + v p + w p)`. -/
lemma sum_disjoint_pairs_prod {S : Finset ℕ} (u v w : ℕ → ℝ) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset,
      (∏ p ∈ A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ S \ (A ∪ B), w p) =
    ∏ p ∈ S, (u p + v p + w p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, ← ih]
    -- Partition `(insert a s).powerset` into `a ∉ A` and `a ∈ A`
    have hsplit_A : ∑ A ∈ (insert a s).powerset, ∑ B ∈ (insert a s \ A).powerset,
          (∏ p ∈ A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ insert a s \ (A ∪ B), w p) =
        ∑ A ∈ s.powerset, ∑ B ∈ (insert a s \ A).powerset,
          (∏ p ∈ A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ insert a s \ (A ∪ B), w p) +
        ∑ A ∈ s.powerset, ∑ B ∈ (insert a s \ insert a A).powerset,
          (∏ p ∈ insert a A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ insert a s \ (insert a A ∪ B), w p) := by
      rw [powerset_insert, sum_union (Finset.disjoint_left.mpr fun A h1 h2 => by
        obtain ⟨A', _, rfl⟩ := mem_image.mp h2
        exact ha (mem_powerset.mp h1 (mem_insert_self a A')))]
      congr 1
      rw [sum_image (fun A₁ hA₁ A₂ hA₂ heq => by
        have h1 : a ∉ A₁ := fun h => ha (mem_powerset.mp hA₁ h)
        have h2 : a ∉ A₂ := fun h => ha (mem_powerset.mp hA₂ h)
        ext x; constructor <;> intro hx
        · have hx' : x ∈ insert a A₂ := heq ▸ mem_insert_of_mem hx
          rcases mem_insert.mp hx' with rfl | hx2; exact absurd hx h1; exact hx2
        · have hx' : x ∈ insert a A₁ := heq.symm ▸ mem_insert_of_mem hx
          rcases mem_insert.mp hx' with rfl | hx1; exact absurd hx h2; exact hx1)]
    rw [hsplit_A]
    -- Term 2 (`a ∈ A`): `insert a s \ insert a A = s \ A`
    have hterm2 : ∑ A ∈ s.powerset, ∑ B ∈ (insert a s \ insert a A).powerset,
          (∏ p ∈ insert a A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ insert a s \ (insert a A ∪ B), w p) =
        u a * ∑ A ∈ s.powerset, ∑ B ∈ (s \ A).powerset,
          (∏ p ∈ A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ s \ (A ∪ B), w p) := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (mem_powerset.mp hA h)
      have hsdiff1 : insert a s \ insert a A = s \ A := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨rfl | hxs, hnot⟩; exact absurd (Or.inl rfl) hnot; exact ⟨hxs, fun h => hnot (Or.inr h)⟩
        · rintro ⟨hxs, hnot⟩; exact ⟨Or.inr hxs, fun h => by rcases h with rfl | h'; exact ha hxs; exact hnot h'⟩
      rw [hsdiff1, mul_sum]
      refine sum_congr rfl fun B hB => ?_
      have hsdiff2 : insert a s \ (insert a A ∪ B) = s \ (A ∪ B) := by
        ext x; simp only [mem_sdiff, mem_union, mem_insert]
        constructor
        · rintro ⟨rfl | hxs, hnot⟩; exact absurd (Or.inl (Or.inl rfl)) hnot
          exact ⟨hxs, fun h => hnot (h.elim (fun hA' => Or.inl (Or.inr hA')) Or.inr)⟩
        · rintro ⟨hxs, hnot⟩; exact ⟨Or.inr hxs, fun h => by
            rcases h with (rfl | hA') | hB'; exact ha hxs; exact hnot (Or.inl hA'); exact hnot (Or.inr hB')⟩
      rw [hsdiff2, prod_insert haA]; ring
    -- Term 1 (`a ∉ A`): `insert a s \ A = insert a (s \ A)`, split `B` into `a ∉ B` and `a ∈ B`!
    have hterm1 : ∑ A ∈ s.powerset, ∑ B ∈ (insert a s \ A).powerset,
          (∏ p ∈ A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ insert a s \ (A ∪ B), w p) =
        (v a + w a) * ∑ A ∈ s.powerset, ∑ B ∈ (s \ A).powerset,
          (∏ p ∈ A, u p) * (∏ p ∈ B, v p) * (∏ p ∈ s \ (A ∪ B), w p) := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (mem_powerset.mp hA h)
      have hsdiff1 : insert a s \ A = insert a (s \ A) := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨rfl | hxs, hnot⟩; exact Or.inl rfl; exact Or.inr ⟨hxs, hnot⟩
        · rintro (rfl | ⟨hxs, hnot⟩); exact ⟨Or.inl rfl, haA⟩; exact ⟨Or.inr hxs, hnot⟩
      have ha_sA : a ∉ s \ A := fun h => ha (mem_sdiff.mp h).1
      rw [hsdiff1, powerset_insert, sum_union (Finset.disjoint_left.mpr fun B h1 h2 => by
        obtain ⟨B', _, rfl⟩ := mem_image.mp h2
        exact ha_sA (mem_powerset.mp h1 (mem_insert_self a B')))]
      rw [sum_image (fun B₁ hB₁ B₂ hB₂ heq => by
        have h1 : a ∉ B₁ := fun h => ha_sA (mem_powerset.mp hB₁ h)
        have h2 : a ∉ B₂ := fun h => ha_sA (mem_powerset.mp hB₂ h)
        ext x; constructor <;> intro hx
        · have hx' : x ∈ insert a B₂ := heq ▸ mem_insert_of_mem hx
          rcases mem_insert.mp hx' with rfl | hx2; exact absurd hx h1; exact hx2
        · have hx' : x ∈ insert a B₁ := heq.symm ▸ mem_insert_of_mem hx
          rcases mem_insert.mp hx' with rfl | hx1; exact absurd hx h2; exact hx1)]
      rw [add_mul, mul_sum, mul_sum, add_comm]
      congr 1
      · refine sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha_sA (mem_powerset.mp hB h)
        have hsdiff2 : insert a s \ (A ∪ insert a B) = s \ (A ∪ B) := by
          ext x; simp only [mem_sdiff, mem_union, mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hnot⟩; exact absurd (Or.inr (Or.inl rfl)) hnot
            exact ⟨hxs, fun h => hnot (h.elim Or.inl (fun hB' => Or.inr (Or.inr hB')))⟩
          · rintro ⟨hxs, hnot⟩; exact ⟨Or.inr hxs, fun h => by
              rcases h with hA' | (rfl | hB'); exact hnot (Or.inl hA'); exact ha hxs; exact hnot (Or.inr hB')⟩
        rw [hsdiff2, prod_insert haB]; ring
      · refine sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha_sA (mem_powerset.mp hB h)
        have hsdiff2 : insert a s \ (A ∪ B) = insert a (s \ (A ∪ B)) := by
          ext x; simp only [mem_sdiff, mem_union, mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hnot⟩; exact Or.inl rfl; exact Or.inr ⟨hxs, hnot⟩
          · rintro (rfl | ⟨hxs, hnot⟩); exact ⟨Or.inl rfl, fun h => h.elim haA haB⟩; exact ⟨Or.inr hxs, hnot⟩
        have ha_sAB : a ∉ s \ (A ∪ B) := fun h => ha (mem_sdiff.mp h).1
        rw [hsdiff2, prod_insert ha_sAB]; ring
    rw [hterm1, hterm2]; ring

set_option maxHeartbeats 1600000 in
/-- Unified core sum bound (`eq:key-prop3 rephrasing 4` in Section 6 of KLL25), applied identically
to both `S₁` and `S₂`. -/
lemma core_sum_bound :
    ∃ C > 0, ∀ {x z X : ℝ}, 3 ≤ x → 1 ≤ z → 0 < X →
      ∀ {N J_neg D_num D_den : ℕ}, 1 ≤ N → 1 ≤ J_neg → 1 ≤ D_num → 1 ≤ D_den →
        (J_neg : ℝ) ≤ x → N.Coprime J_neg →
      ∀ {R_set : Finset ℚ}, IsNumeratorPrimitive (R_set : Set ℚ) →
      ∀ {Tuples : Finset (ℕ × ℕ × ℕ × ℕ)},
        (∀ t ∈ Tuples,
          let A_pos := t.1; let A_neg := t.2.1; let a' := t.2.2.1; let q' := t.2.2.2
          1 ≤ A_pos ∧ 1 ≤ A_neg ∧ 1 ≤ a' ∧ 1 ≤ q' ∧
          A_pos * A_neg ∣ (∏ p ∈ N.primeFactors, p) ∧
          (((N * A_pos / A_neg) * a' : ℕ) : ℝ) ≤ x ∧
          (A_neg : ℝ) * q' ≤ 4 * X ∧
          (a' * q').Coprime N ∧ a'.Coprime J_neg ∧
          (((a' * D_num * (N * A_pos / A_neg) : ℕ) : ℚ) / ((q' * D_den : ℕ) : ℚ)) ∈ R_set ∧
          (a' * D_num * (N * A_pos / A_neg)).Coprime (q' * D_den)) →
        ∑ t ∈ Tuples,
          hFn z t.1 * hFn z t.2.1 * hFn z t.2.2.1 * hFn z t.2.2.2 / ((t.1 : ℝ) * (t.2.2.1 : ℝ)) ≤
        C * X * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) := by
  obtain ⟨C_beh, hCbeh_pos, hbeh⟩ := behrend_corollary (B := Real.exp 4) (C₀ := 2)
    (by linarith [Real.add_one_le_exp (4 : ℝ)]) (by norm_num)
  obtain ⟨C_m1, hCm1_pos, hm1⟩ := mult_sum_le_exp_sub (Real.exp 4) (by linarith [Real.add_one_le_exp (4 : ℝ)])
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := mult_sum_le_exp_sub (2 * Real.exp 4) (by linarith [Real.add_one_le_exp (4 : ℝ)])
  obtain ⟨C_Z, hCZ_pos, hZ_prod⟩ := prod_inv_one_sub_gt_Z_le
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  set K_h : ℝ := 8 * Real.exp 4
  set K_1 : ℝ := C_beh * Real.exp K_h
  set K_S11 : ℝ := 4 * C_m1 * C_Z * Real.exp (K_h + 2 + 2 * K_h + 1)
  set K_S12 : ℝ := max (4 * C_m2 * Real.exp (K_h + 2 * Real.exp 4)) (8 * Real.exp 4) *
    (Real.exp (2 * Real.exp 4 + K_h + C₂)) * Real.exp K_h
  set K_scale : ℝ := Real.exp 4 / Real.log 3
  set K_tot : ℝ := K_1 * (K_S11 + K_S12) * K_scale
  refine ⟨K_tot, by positivity, fun {x z X} hx hz hX {N J_neg D_num D_den} hN hJ hDn hDd hJx hNJ {R_set} hRprim {Tuples} hT => ?_⟩
  -- Replace `x` by `x' = max x (exp(exp 4))` so `log log x' ≥ 4` always!
  set x' : ℝ := max x (Real.exp (Real.exp 4))
  have hx_le_x' : x ≤ x' := le_max_left _ _
  have hx'_big : Real.exp (Real.exp 4) ≤ x' := le_max_right _ _
  have hlx' : Real.exp 4 ≤ Real.log x' := by
    have := Real.log_le_log (Real.exp_pos _) hx'_big; rwa [Real.log_exp] at this
  have hllx' : 4 ≤ Real.log (Real.log x') := by
    have := Real.log_le_log (Real.exp_pos _) hlx'; rwa [Real.log_exp] at this
  have hsq_ge2 : 2 ≤ Real.sqrt (Real.log (Real.log x')) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hllx'
  have hlogx'_le : Real.log x' ≤ K_scale * Real.log x := by
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlx : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    rcases le_total x (Real.exp (Real.exp 4)) with hle | hge
    · simp only [x']; rw [max_eq_right hle, Real.log_exp]
      simp only [K_scale]
      rw [div_mul_eq_mul_div, le_div_iff₀ hl3]
      exact mul_le_mul_of_nonneg_left hlx (Real.exp_pos 4).le
    · simp only [x']; rw [max_eq_left hge]
      have hK1 : 1 ≤ K_scale := by
        simp only [K_scale]; rw [one_le_div hl3]
        have : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith [Real.add_one_le_exp (4 : ℝ)]
      exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hK1
  have hJ_prod_nn : 0 ≤ ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    linarith [one_div_le_one_div_of_le (by norm_num) hp2]
  -- Helper: squarefree divisors of `N_star`
  set N_star := ∏ p ∈ N.primeFactors, p
  have hN_star_pos : 1 ≤ N_star := prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hN_star_dvd : N_star ∣ N := Nat.prod_primeFactors_dvd N
  have hN_star_pf : N_star.primeFactors = N.primeFactors := by
    have haux : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).primeFactors = S := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert p s hp ih =>
        intro hS
        have hpp := hS p (mem_insert_self p s)
        have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
        have hs_ne : (∏ q ∈ s, q) ≠ 0 := (prod_pos fun q hq => (hs_pr q hq).pos).ne'
        rw [prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hs_ne, hpp.primeFactors, ih hs_pr]
        ext q; simp
    exact haux N.primeFactors fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hN_star_sqf : Squarefree N_star := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hpp hdvd
    have hN_star_ne : N_star ≠ 0 := by omega
    have hsq : p ^ 2 ∣ N_star := by simpa [sq] using hdvd
    have hfac := (hpp.pow_dvd_iff_le_factorization hN_star_ne).mp hsq
    have h1 : N_star.factorization p ≤ 1 := by
      rw [Nat.factorization_prod (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      have : ∀ q ∈ N.primeFactors, q.factorization p = if q = p then 1 else 0 := fun q hq => by
        rw [(Nat.mem_primeFactors.mp hq).1.factorization]
        by_cases heq : q = p
        · subst heq; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm heq), heq]
      rw [sum_congr rfl this, sum_ite_eq']
      split_ifs <;> omega
    omega
  -- Helper: if `A_pos * A_neg ∣ N_star`, then `A_neg ∣ N`, `A_pos.Coprime A_neg`, and `(N * A_pos / A_neg).primeFactors ⊆ N.primeFactors`
  have hdiv_props : ∀ A_pos A_neg : ℕ, A_pos * A_neg ∣ N_star →
      A_neg ∣ N ∧ A_pos.Coprime A_neg ∧ (N * A_pos / A_neg).primeFactors ⊆ N.primeFactors ∧
      1 ≤ N * A_pos / A_neg := fun A_pos A_neg hdvd => by
    have hA_pos_ne : A_pos ≠ 0 := fun h => by rw [h, zero_mul] at hdvd; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
    have hA_neg_ne : A_neg ≠ 0 := fun h => by rw [h, mul_zero] at hdvd; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
    have hA_neg_dvd : A_neg ∣ N := (dvd_mul_left A_neg A_pos).trans (hdvd.trans hN_star_dvd)
    have hcop : A_pos.Coprime A_neg := by
      refine Nat.coprime_of_dvd fun p hpp hp1 hp2 => ?_
      have hsq : p * p ∣ N_star := (mul_dvd_mul hp1 hp2).trans hdvd
      exact hpp.not_isUnit (hN_star_sqf p hsq)
    have hmul_div : N * A_pos / A_neg = (N / A_neg) * A_pos := by
      rw [Nat.div_mul_right_comm hA_neg_dvd]
    have hpos : 1 ≤ N * A_pos / A_neg := by
      rw [hmul_div]
      have h1 : 1 ≤ N / A_neg := Nat.div_pos (Nat.le_of_dvd (by omega) hA_neg_dvd) (by omega)
      exact Nat.mul_pos h1 (Nat.pos_of_ne_zero hA_pos_ne)
    have hpf_sub : (N * A_pos / A_neg).primeFactors ⊆ N.primeFactors := by
      intro p hp
      rw [hmul_div, Nat.mem_primeFactors] at hp
      have hpp := hp.1
      rcases hpp.dvd_mul.mp hp.2.1 with h1 | h2
      · exact Nat.mem_primeFactors.mpr ⟨hpp, h1.trans (Nat.div_dvd_of_dvd hA_neg_dvd), by omega⟩
      · exact Nat.mem_primeFactors.mpr ⟨hpp, h2.trans ((dvd_mul_right A_pos A_neg).trans (hdvd.trans hN_star_dvd)), by omega⟩
    exact ⟨hA_neg_dvd, hcop, hpf_sub, hpos⟩
  -- Group `Tuples` by `(A_pos, A_neg, q')` using fibers `Triples`
  set Triples : Finset (ℕ × ℕ × ℕ) := Tuples.image (fun t => (t.1, t.2.1, t.2.2.2))
  have hgroup : ∑ t ∈ Tuples,
        hFn z t.1 * hFn z t.2.1 * hFn z t.2.2.1 * hFn z t.2.2.2 / ((t.1 : ℝ) * (t.2.2.1 : ℝ)) =
      ∑ u ∈ Triples, (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
        ∑ a' ∈ (Tuples.filter (fun t => (t.1, t.2.1, t.2.2.2) = u)).image (fun t => t.2.2.1),
          hFn z a' / (a' : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℕ × ℕ × ℕ => (t.1, t.2.1, t.2.2.2))
      (fun t ht => mem_image_of_mem _ ht)]
    refine sum_congr rfl fun u _ => ?_
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1)
        ↑(Tuples.filter (fun t => (t.1, t.2.1, t.2.2.2) = u)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (mem_filter.mp ht₁).2
      have h2 := (mem_filter.mp ht₂).2
      have h12 : (t₁.1, t₁.2.1, t₁.2.2.2) = (t₂.1, t₂.2.1, t₂.2.2.2) := h1.trans h2.symm
      rcases t₁ with ⟨a1, b1, c1, d1⟩; rcases t₂ with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at h12 heq ⊢
      exact ⟨h12.1, h12.2.1, heq, h12.2.2⟩
    rw [sum_image hinj, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have hu := (mem_filter.mp ht).2
    rcases u with ⟨u1, u2, u3⟩; rcases t with ⟨a1, b1, c1, d1⟩
    simp only [Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl, rfl⟩
    ring
  -- Step A: Apply `behrend_corollary` to each inner sum over `a'`!
  have hStepA : ∀ u ∈ Triples,
      ∑ a' ∈ (Tuples.filter (fun t => (t.1, t.2.1, t.2.2.2) = u)).image (fun t => t.2.2.1),
        hFn z a' / (a' : ℝ) ≤
      K_1 * (Real.log x' / Real.sqrt (Real.log (Real.log x'))) *
        (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) *
        (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) := by
    intro u hu
    obtain ⟨t₀, ht₀, rfl⟩ := mem_image.mp hu
    set A_pos := t₀.1; set A_neg := t₀.2.1; set q' := t₀.2.2.2
    set A_set := (Tuples.filter (fun t => (t.1, t.2.1, t.2.2.2) = (A_pos, A_neg, q'))).image (fun t => t.2.2.1)
    have ht₀p := hT t₀ ht₀
    have ⟨hAneg_dvd, _, hM_pf_sub, hM_pos⟩ := hdiv_props A_pos A_neg ht₀p.2.2.2.2.1
    set M := N * A_pos / A_neg
    set q_cop := M * J_neg
    have hqcop_pos : 1 ≤ q_cop := Nat.mul_pos hM_pos hJ
    have hM_le_x' : (M : ℝ) ≤ x' := by
      have h1 : (M : ℝ) ≤ ((M * t₀.2.2.1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right M ht₀p.2.2.1
      exact h1.trans (ht₀p.2.2.2.2.2.1.trans hx_le_x')
    have hqcop_le : (q_cop : ℝ) ≤ x' ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
      push_cast [q_cop]
      exact mul_le_mul hM_le_x' (hJx.trans hx_le_x') (by positivity) (by linarith [hx_le_x'])
    have hA_prim : IsPrimitive (A_set : Set ℕ) := by
      refine ⟨fun a ha => ?_, fun a ha b hb hne hdvd => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
        exact (hT t (mem_filter.mp ht).1).2.2.1
      · obtain ⟨ta, hta, rfl⟩ := mem_image.mp ha
        obtain ⟨tb, htb, rfl⟩ := mem_image.mp hb
        have hpa := hT ta (mem_filter.mp hta).1
        have hpb := hT tb (mem_filter.mp htb).1
        have heqa := (mem_filter.mp hta).2
        have heqb := (mem_filter.mp htb).2
        simp only [Prod.mk.injEq] at heqa heqb
        rcases heqa with ⟨ha1, ha2, ha4⟩
        rcases heqb with ⟨hb1, hb2, hb4⟩
        have hprim_q := hRprim (q' * D_den) (Nat.mul_pos ht₀p.2.2.2.1 hDd)
        have hmem_a : ta.2.2.1 * D_num * M ∈ {n : ℕ | 1 ≤ n ∧ n.Coprime (q' * D_den) ∧ ((n : ℚ) / ((q' * D_den : ℕ) : ℚ)) ∈ (R_set : Set ℚ)} := by
          refine ⟨Nat.mul_pos (Nat.mul_pos hpa.2.2.1 hDn) hM_pos, ?_, ?_⟩
          · simp only [M]; rw [← ha1, ← ha2, ← ha4]; exact hpa.2.2.2.2.2.2.2.2.2.2
          · simp only [M]; rw [← ha1, ← ha2, ← ha4]; exact hpa.2.2.2.2.2.2.2.2.2.1
        have hmem_b : tb.2.2.1 * D_num * M ∈ {n : ℕ | 1 ≤ n ∧ n.Coprime (q' * D_den) ∧ ((n : ℚ) / ((q' * D_den : ℕ) : ℚ)) ∈ (R_set : Set ℚ)} := by
          refine ⟨Nat.mul_pos (Nat.mul_pos hpb.2.2.1 hDn) hM_pos, ?_, ?_⟩
          · simp only [M]; rw [← hb1, ← hb2, ← hb4]; exact hpb.2.2.2.2.2.2.2.2.2.2
          · simp only [M]; rw [← hb1, ← hb2, ← hb4]; exact hpb.2.2.2.2.2.2.2.2.2.1
        have hne_num : ta.2.2.1 * D_num * M ≠ tb.2.2.1 * D_num * M := fun h => by
          have : ta.2.2.1 * (D_num * M) = tb.2.2.1 * (D_num * M) := by linarith
          exact hne (Nat.mul_right_cancel (Nat.mul_pos hDn hM_pos) this)
        exact hprim_q.2 _ hmem_a _ hmem_b hne_num (mul_dvd_mul_right (mul_dvd_mul_right hdvd D_num) M)
    have hA_sub : ∀ a ∈ A_set, x' / x' ≤ (a : ℝ) ∧ (a : ℝ) ≤ x' := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
      have hpt := hT t (mem_filter.mp ht).1
      have h1 : (t.2.2.1 : ℝ) ≤ (((N * t.1 / t.2.1) * t.2.2.1 : ℕ) : ℝ) := by
        have hMt := (hdiv_props t.1 t.2.1 hpt.2.2.2.2.1).2.2.2
        exact_mod_cast Nat.le_mul_of_pos_left t.2.2.1 hMt
      refine ⟨?_, h1.trans (hpt.2.2.2.2.2.1.trans hx_le_x')⟩
      rw [div_self (by linarith [hx_le_x'])]
      exact_mod_cast hpt.2.2.1
    have hA_cop : A_set.filter (fun a => a.Coprime q_cop) = A_set := by
      refine filter_true_of_mem fun a ha => ?_
      obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
      have hpt := hT t (mem_filter.mp ht).1
      have ha_cop_N : t.2.2.1.Coprime N := (Nat.coprime_mul_iff_left.mp hpt.2.2.2.2.2.2.2.1).1
      have ha_cop_M : t.2.2.1.Coprime M := by
        refine Nat.coprime_of_dvd fun p hpp hp1 hp2 => ?_
        have hpN : p ∈ N.primeFactors := hM_pf_sub (Nat.mem_primeFactors.mpr ⟨hpp, hp2, by omega⟩)
        exact hpp.not_dvd_one (Nat.dvd_gcd hp1 (Nat.mem_primeFactors.mp hpN).2.1 |>.trans (by rw [ha_cop_N.gcd_eq_one]))
      exact ha_cop_M.mul_right hpt.2.2.2.2.2.2.2.2.1
    have hbeh_app := hbeh (hFn_isBoundedMult hz) (fun p hp => hFn_ge_one (z := z) (by linarith) hp.ne_zero)
      hA_prim (by linarith [hx_le_x'] : 3 ≤ x') le_rfl hA_sub hqcop_pos hqcop_le
    rw [hA_cop] at hbeh_app
    -- Convert `totient q_cop / q_cop` to product of `(1 - 1/p)` over `J_neg` and `M`:
    have htot_eq : (Nat.totient q_cop : ℝ) / q_cop =
        (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) := by
      have hrat := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q_cop)
      push_cast at hrat
      have hdiv : (Nat.totient q_cop : ℝ) / q_cop = ∏ p ∈ q_cop.primeFactors, (1 - (1 : ℝ) / p) := by
        rw [hrat, mul_div_cancel_left₀ _ (by positivity)]
        exact prod_congr rfl fun p _ => by rw [one_div]
      rw [hdiv, Nat.primeFactors_mul (by omega) (by omega)]
      have hdisj : Disjoint M.primeFactors J_neg.primeFactors := Finset.disjoint_left.mpr fun p h1 h2 => by
        have hpN := hM_pf_sub h1
        have hpp := (Nat.mem_primeFactors.mp hpN).1
        exact hpp.not_dvd_one (Nat.dvd_gcd (Nat.mem_primeFactors.mp hpN).2.1 (Nat.mem_primeFactors.mp h2).2.1 |>.trans
          (by rw [hNJ.gcd_eq_one]))
      rw [prod_union hdisj, mul_comm]
    rw [htot_eq] at hbeh_app
    have hexp_h : Real.exp (∑ p ∈ primesLE ⌊x'⌋₊, (hFn z p - 1) / p) ≤ Real.exp K_h :=
      Real.exp_le_exp.mpr (sum_hFn_sub_one_div_p_le hz ⌊x'⌋₊)
    have hM_prod_nn : 0 ≤ ∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith [one_div_le_one_div_of_le (by norm_num) hp2]
    have hpref_nn : 0 ≤ C_beh * ((∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p))) *
        (Real.log x' / Real.sqrt (Real.log (Real.log x'))) :=
      mul_nonneg (mul_nonneg hCbeh_pos.le (mul_nonneg hJ_prod_nn hM_prod_nn))
        (div_nonneg (Real.log_nonneg (by linarith [hx_le_x'])) (Real.sqrt_nonneg _))
    calc ∑ a' ∈ A_set, hFn z a' / (a' : ℝ)
        ≤ C_beh * ((∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p))) *
            (Real.log x' / Real.sqrt (Real.log (Real.log x'))) * Real.exp K_h :=
          hbeh_app.trans (mul_le_mul_of_nonneg_left hexp_h hpref_nn)
      _ = K_1 * (Real.log x' / Real.sqrt (Real.log (Real.log x'))) *
            (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) *
            (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) := by simp only [K_1]; ring
  -- Now bound `S₁' = ∑ u ∈ Triples, (h(u.1) * h(u.2.1) * h(u.2.2) / u.1) * ∏_{p ∣ N*u.1/u.2.1} (1 - 1/p)`
  -- by `(K_S11 + K_S12) * X * sqrt(log log x')`!
  set Z : ℝ := Real.exp (Real.sqrt (Real.log (Real.log x')))
  have hZ2 : 2 ≤ Z := (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
    (Real.exp_le_exp.mpr hsq_ge2)
  have hS1'_bound : ∑ u ∈ Triples, (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
        (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) ≤
      (K_S11 + K_S12) * X * Real.sqrt (Real.log (Real.log x')) := by
    rw [← sum_filter_add_sum_filter_not Triples (fun u => Z < (u.2.2 : ℝ))]
    -- Subsum 1: `S'_{1,1}` (`q' > Z`)
    have hS11 : ∑ u ∈ Triples.filter (fun u => Z < (u.2.2 : ℝ)),
          (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
          (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) ≤
        K_S11 * X * Real.sqrt (Real.log (Real.log x')) := by
      set Pairs1 := (Triples.filter (fun u => Z < (u.2.2 : ℝ))).image (fun u => (u.1, u.2.1))
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ℕ × ℕ × ℕ => (u.1, u.2.1))
        (fun u hu => mem_image_of_mem _ hu)]
      have hpair_bound : ∀ v ∈ Pairs1,
          ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = v),
            (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
            (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) ≤
          4 * C_m1 * C_Z * Real.exp (K_h + 2) * X * Real.sqrt (Real.log (Real.log x')) *
            ((hFn z v.1 * hFn z v.2 / ((v.1 : ℝ) * (v.2 : ℝ))) *
              ∏ p ∈ N.primeFactors \ (v.1.primeFactors ∪ v.2.primeFactors), (1 - (1 : ℝ) / p) ^ 2) := by
        intro v hv
        obtain ⟨u₀, hu₀, rfl⟩ := mem_image.mp hv
        have hu₀T := (mem_filter.mp hu₀).1
        have hu₀Z : Z < (u₀.2.2 : ℝ) := (mem_filter.mp hu₀).2
        obtain ⟨t₀, ht₀, hu₀_eq⟩ := mem_image.mp hu₀T
        have ht₀p := hT t₀ ht₀
        have hv1 : u₀.1 = t₀.1 := by rw [← hu₀_eq]
        have hv2 : u₀.2.1 = t₀.2.1 := by rw [← hu₀_eq]
        have hv3 : u₀.2.2 = t₀.2.2.2 := by rw [← hu₀_eq]
        set A_pos := u₀.1; set A_neg := u₀.2.1
        have hdvd_N : A_pos * A_neg ∣ N_star := by rw [hv1, hv2]; exact ht₀p.2.2.2.2.1
        have hApos1 : 1 ≤ A_pos := by rw [hv1]; exact ht₀p.1
        have hAneg1 : 1 ≤ A_neg := by rw [hv2]; exact ht₀p.2.1
        have ⟨hAneg_dvd, hcop_A, hM_pf_sub, hM_pos⟩ := hdiv_props A_pos A_neg hdvd_N
        set M := N * A_pos / A_neg
        have hM_le_x' : (M : ℝ) ≤ x' := by
          have h1 : (M : ℝ) ≤ ((M * t₀.2.2.1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_mul_of_pos_right M ht₀p.2.2.1
          have h2 : ((M * t₀.2.2.1 : ℕ) : ℝ) ≤ x := by
            simp only [M, A_pos, A_neg, hv1, hv2]; exact ht₀p.2.2.2.2.2.1
          exact h1.trans (h2.trans hx_le_x')
        -- Bound `∑ q' h(q')` over the fiber via `mult_sum_le_exp_sub` at `B_lim = 4 * X / A_neg > Z ≥ 2`!
        set B_lim := 4 * X / (A_neg : ℝ)
        have hZ_lt_B : Z < B_lim := by
          have h1 : (A_neg : ℝ) * (u₀.2.2 : ℝ) ≤ 4 * X := by rw [hv2, hv3]; exact ht₀p.2.2.2.2.2.2.1
          have h2 : (u₀.2.2 : ℝ) ≤ B_lim := (le_div_iff₀ (by positivity)).mpr (by linarith)
          linarith
        have hB2 : 2 ≤ B_lim := by linarith
        let g : ℕ → ℝ := fun n => if n.Coprime M then hFn z n else 0
        have hg : IsBoundedMult g (Real.exp 4) := {
          map_zero := by simp [g, (hFn_isBoundedMult hz).map_zero]
          map_one := by simp [g, (hFn_isBoundedMult hz).map_one]
          nonneg := fun n => by dsimp [g]; split_ifs; exact (hFn_isBoundedMult hz).nonneg n; rfl
          map_mul_coprime := fun a b hcop => by
            dsimp [g]
            by_cases ha : a.Coprime M <;> by_cases hb : b.Coprime M
            · rw [if_pos (ha.mul_left hb), if_pos ha, if_pos hb, (hFn_isBoundedMult hz).map_mul_coprime a b hcop]
            · rw [if_neg (fun h => hb (Nat.coprime_mul_iff_left.mp h).2), if_pos ha, if_neg hb, mul_zero]
            · rw [if_neg (fun h => ha (Nat.coprime_mul_iff_left.mp h).1), if_neg ha, zero_mul]
            · rw [if_neg (fun h => ha (Nat.coprime_mul_iff_left.mp h).1), if_neg ha, zero_mul]
          prime_pow_le := fun p a hpp ha => by
            dsimp [g]; split_ifs
            · exact (hFn_isBoundedMult hz).prime_pow_le p a hpp ha
            · exact (Real.exp_pos 4).le
        }
        have hq_sum : ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg)),
              hFn z u.2.2 ≤
            C_m1 * B_lim * Real.exp (K_h + 2) * ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p) := by
          set Q_fib := ((Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg))).image (fun u => u.2.2)
          have hinj : Set.InjOn (fun u : ℕ × ℕ × ℕ => u.2.2)
              ↑((Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg))) := by
            intro u₁ hu₁ u₂ hu₂ heq
            have h1 := (mem_filter.mp hu₁).2; have h2 := (mem_filter.mp hu₂).2
            rcases u₁ with ⟨a1, b1, c1⟩; rcases u₂ with ⟨a2, b2, c2⟩
            simp only [Prod.mk.injEq] at h1 h2 heq ⊢
            exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm, heq⟩
          have hsub : Q_fib ⊆ Icc 1 ⌊B_lim⌋₊ := fun q hq => by
            obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
            have huT := (mem_filter.mp (mem_filter.mp hu).1).1
            have hu_eq := (mem_filter.mp hu).2
            obtain ⟨t, ht, rfl⟩ := mem_image.mp huT
            have hpt := hT t ht
            simp only [Prod.mk.injEq] at hu_eq
            refine mem_Icc.mpr ⟨hpt.2.2.2.1, Nat.le_floor ?_⟩
            rw [le_div_iff₀ (by positivity)]
            have : (t.2.1 : ℝ) * (t.2.2.2 : ℝ) ≤ 4 * X := hpt.2.2.2.2.2.2.1
            rw [hu_eq.2] at this; linarith
          have hQ_eq : ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg)),
                hFn z u.2.2 = ∑ q ∈ Q_fib, g q := by
            rw [sum_image hinj]
            refine sum_congr rfl fun u hu => ?_
            have huT := (mem_filter.mp (mem_filter.mp hu).1).1
            obtain ⟨t, ht, rfl⟩ := mem_image.mp huT
            have hpt := hT t ht
            have hq_cop_N : t.2.2.2.Coprime N := (Nat.coprime_mul_iff_left.mp hpt.2.2.2.2.2.2.2.1).2
            have hq_cop_M : t.2.2.2.Coprime M := by
              refine Nat.coprime_of_dvd fun p hpp hp1 hp2 => ?_
              have hpN := hM_pf_sub (Nat.mem_primeFactors.mpr ⟨hpp, hp2, by omega⟩)
              exact hpp.not_dvd_one (Nat.dvd_gcd hp1 (Nat.mem_primeFactors.mp hpN).2.1 |>.trans (by rw [hq_cop_N.gcd_eq_one]))
            dsimp [g]; rw [if_pos hq_cop_M]
          rw [hQ_eq]
          have h1 := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg.nonneg _).trans (hm1 g hg B_lim hB2)
          -- Bound `∑_{p ≤ B_lim} (g p - 1)/p ≤ K_h - ∑_{p ∣ M, p ≤ Z} 1/p`:
          have hsum_g : ∑ p ∈ primesLE ⌊B_lim⌋₊, (g p - 1) / p ≤
              K_h - ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 : ℝ) / p := by
            have hsplit : ∑ p ∈ primesLE ⌊B_lim⌋₊, (g p - 1) / p ≤
                ∑ p ∈ primesLE ⌊B_lim⌋₊, (hFn z p - 1) / p -
                ∑ p ∈ (primesLE ⌊B_lim⌋₊).filter (fun p => p ∣ M), (1 : ℝ) / p := by
              rw [sum_filter, ← sum_sub_distrib]
              refine sum_le_sum fun p hp => ?_
              have hpp := (mem_primesLE.mp hp).2
              by_cases hdvd : p ∣ M
              · have hnc : ¬ p.Coprime M := fun hc => hpp.not_dvd_one (Nat.dvd_gcd dvd_rfl hdvd |>.trans (by rw [hc.gcd_eq_one]))
                simp only [g, if_neg hnc, if_pos hdvd]
                have hge1 := hFn_ge_one (z := z) (by linarith) hpp.ne_zero
                have h1 : (0 - 1 : ℝ) / p = -(1 / p) := by ring
                have h2 : (0 : ℝ) ≤ (hFn z p - 1) / p := div_nonneg (by linarith) (by positivity)
                linarith
              · have hc : p.Coprime M := hpp.coprime_iff_not_dvd.mpr hdvd
                simp only [g, if_pos hc, if_neg hdvd, sub_zero]; rfl
            have hsubM : M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) ⊆ (primesLE ⌊B_lim⌋₊).filter (fun p => p ∣ M) := by
              intro p hp
              rw [mem_filter, Nat.mem_primeFactors] at hp
              exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨Nat.le_floor (hp.2.trans hZ_lt_B.le), hp.1.1⟩, hp.1.2.1⟩
            have hleM := sum_le_sum_of_subset_of_nonneg hsubM (f := fun p : ℕ => (1 : ℝ) / p) fun _ _ _ => by positivity
            have hKh := sum_hFn_sub_one_div_p_le hz ⌊B_lim⌋₊
            linarith
          have hexp_prod : Real.exp (-∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 : ℝ) / p) ≤
              Real.exp 2 * ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p) := by
            have hprod_pos : 0 < ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p) :=
              prod_pos fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
                linarith [one_div_le_one_div_of_le (by norm_num) hp2]
            rw [← Real.exp_log hprod_pos, ← Real.exp_add, Real.log_prod (fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
              linarith [one_div_le_one_div_of_le (by norm_num) hp2])]
            refine Real.exp_le_exp.mpr ?_
            have hterm : ∀ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z),
                -((1 : ℝ) / p) ≤ Real.log (1 - (1 : ℝ) / p) + 2 / (p : ℝ) ^ 2 := fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
              have hlo := (log_one_sub_bounds (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)).1
              have : 2 * ((1 : ℝ) / p) ^ 2 = 2 / (p : ℝ) ^ 2 := by ring
              linarith
            have hsq : ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
              have hsub2 : M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z) ⊆ primesLE M := fun p hp => by
                have hm := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
                exact mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) hm.2.1, hm.1⟩
              have h2 : ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (2 : ℝ) / (p : ℝ) ^ 2 =
                  2 * ∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 : ℝ) / (p : ℝ) ^ 2 := by
                rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
              rw [h2]
              have h1 := (sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity).trans (sum_prime_inv_sq_le M)
              linarith
            have hsum_t := sum_le_sum hterm
            rw [sum_add_distrib, sum_neg_distrib] at hsum_t
            linarith
          calc ∑ q ∈ Q_fib, g q
              ≤ C_m1 * B_lim * Real.exp (K_h + (-∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 : ℝ) / p)) :=
                h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
            _ = C_m1 * B_lim * Real.exp K_h * Real.exp (-∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 : ℝ) / p) := by
                rw [Real.exp_add]; ring
            _ ≤ C_m1 * B_lim * Real.exp K_h * (Real.exp 2 * ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p)) :=
                mul_le_mul_of_nonneg_left hexp_prod (by positivity)
            _ = C_m1 * B_lim * Real.exp (K_h + 2) * ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p) := by
                rw [Real.exp_add]; ring
        -- Combine `hq_sum` with `hZ_prod` and `∏_{p ∣ M} (1 - 1/p)^2 ≤ ∏_{p ∈ N.pf \ (A_pos.pf ∪ A_neg.pf)} (1 - 1/p)^2`!
        have hM_prod_split : (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
              (∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p)) ≤
            C_Z * Real.sqrt (Real.log (Real.log x')) *
              ∏ p ∈ N.primeFactors \ (A_pos.primeFactors ∪ A_neg.primeFactors), (1 - (1 : ℝ) / p) ^ 2 := by
          have hsp := prod_filter_mul_prod_filter_not M.primeFactors (fun p : ℕ => (p : ℝ) ≤ Z) (fun p => 1 - (1 : ℝ) / p)
          have hgt_eq : M.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z) = M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)) := by
            ext p; simp [not_le]
          rw [hgt_eq] at hsp
          have hgt_pos : 0 < ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p) :=
            prod_pos fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
              linarith [one_div_le_one_div_of_le (by norm_num) hp2]
          have hrew : ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p) =
              (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
              (∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹) := by
            rw [prod_inv_distrib, ← hsp, mul_assoc, mul_inv_cancel₀ hgt_pos.ne', mul_one]
          rw [hrew]
          have hsq_M : (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) =
              ∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p) ^ 2 := by
            rw [← prod_mul_distrib]; exact prod_congr rfl fun _ _ => (sq _).symm
          have hsub_sdiff : N.primeFactors \ (A_pos.primeFactors ∪ A_neg.primeFactors) ⊆ M.primeFactors := by
            intro p hp
            rw [mem_sdiff, mem_union, Nat.mem_primeFactors] at hp
            have hpp := hp.1.1
            have hp_not_neg : ¬ p ∣ A_neg := fun h => hp.2 (Or.inr (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩))
            have hp_dvd_div : p ∣ N / A_neg := by
              have hmul : A_neg * (N / A_neg) = N := Nat.mul_div_cancel' hAneg_dvd
              exact (hpp.dvd_mul.mp (hmul.symm ▸ hp.1.2.1)).resolve_left hp_not_neg
            have hM_eq : M = (N / A_neg) * A_pos := (Nat.div_mul_right_comm hAneg_dvd A_pos).symm
            exact Nat.mem_primeFactors.mpr ⟨hpp, by rw [hM_eq]; exact hp_dvd_div.trans (dvd_mul_right _ _), by omega⟩
          have hprod_mono : ∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p) ^ 2 ≤
              ∏ p ∈ N.primeFactors \ (A_pos.primeFactors ∪ A_neg.primeFactors), (1 - (1 : ℝ) / p) ^ 2 := by
            rw [← prod_sdiff hsub_sdiff]
            refine mul_le_of_le_one_left (prod_nonneg fun _ _ => sq_nonneg _) ?_
            exact prod_le_one (fun _ _ => sq_nonneg _) (fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.two_le
              have h1 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
              have h2 : 0 ≤ 1 - (1 : ℝ) / p := by linarith
              have h3 : 1 - (1 : ℝ) / p ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
              nlinarith)
          have hZ_app := hZ_prod hx'_big hM_pos hM_le_x'
          calc (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
                ((∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
                  ∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹)
              = (∏ p ∈ M.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 - (1 : ℝ) / p)⁻¹) *
                (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p) ^ 2) := by rw [← hsq_M]; ring
            _ ≤ (C_Z * Real.sqrt (Real.log (Real.log x'))) *
                (∏ p ∈ N.primeFactors \ (A_pos.primeFactors ∪ A_neg.primeFactors), (1 - (1 : ℝ) / p) ^ 2) :=
              mul_le_mul hZ_app hprod_mono (prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have hfac_out : ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg)),
              (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
              (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) =
            (hFn z A_pos * hFn z A_neg / (A_pos : ℝ)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
            ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg)),
              hFn z u.2.2 := by
          rw [mul_sum]
          refine sum_congr rfl fun u hu => ?_
          have heq := (mem_filter.mp hu).2
          rcases u with ⟨u1, u2, u3⟩; simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩; ring
        rw [hfac_out]
        have hM_nn : 0 ≤ ∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
          linarith [one_div_le_one_div_of_le (by norm_num) hp2]
        have hA_nn : 0 ≤ hFn z A_pos * hFn z A_neg / (A_pos : ℝ) :=
          div_nonneg (mul_nonneg ((hFn_isBoundedMult hz).nonneg _) ((hFn_isBoundedMult hz).nonneg _)) (by positivity)
        calc (hFn z A_pos * hFn z A_neg / (A_pos : ℝ)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
              ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = (A_pos, A_neg)), hFn z u.2.2
            ≤ (hFn z A_pos * hFn z A_neg / (A_pos : ℝ)) * (∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) *
              (C_m1 * B_lim * Real.exp (K_h + 2) * ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p)) :=
              mul_le_mul_of_nonneg_left hq_sum (mul_nonneg hA_nn hM_nn)
          _ = (4 * C_m1 * Real.exp (K_h + 2) * X * (hFn z A_pos * hFn z A_neg / ((A_pos : ℝ) * (A_neg : ℝ)))) *
              ((∏ p ∈ M.primeFactors, (1 - (1 : ℝ) / p)) * ∏ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), (1 - (1 : ℝ) / p)) := by
              simp only [B_lim]; ring
          _ ≤ (4 * C_m1 * Real.exp (K_h + 2) * X * (hFn z A_pos * hFn z A_neg / ((A_pos : ℝ) * (A_neg : ℝ)))) *
              (C_Z * Real.sqrt (Real.log (Real.log x')) *
                ∏ p ∈ N.primeFactors \ (A_pos.primeFactors ∪ A_neg.primeFactors), (1 - (1 : ℝ) / p) ^ 2) :=
              mul_le_mul_of_nonneg_left hM_prod_split (mul_nonneg (by positivity)
                (div_nonneg (mul_nonneg ((hFn_isBoundedMult hz).nonneg _) ((hFn_isBoundedMult hz).nonneg _)) (by positivity)))
          _ = _ := by ring
      -- Sum over `Pairs1` and bound via `sum_disjoint_pairs_prod`!
      have hPairs_sum : ∑ v ∈ Pairs1,
            (hFn z v.1 * hFn z v.2 / ((v.1 : ℝ) * (v.2 : ℝ))) *
              ∏ p ∈ N.primeFactors \ (v.1.primeFactors ∪ v.2.primeFactors), (1 - (1 : ℝ) / p) ^ 2 ≤
          Real.exp (2 * K_h + 1) := by
        -- Map `v = (A_pos, A_neg) ↦ (A_pos.primeFactors, A_neg.primeFactors)` injectively!
        set F_set := N.primeFactors.powerset.sigma (fun A => (N.primeFactors \ A).powerset)
        let phi : ℕ × ℕ → (Σ _ : Finset ℕ, Finset ℕ) := fun v => ⟨v.1.primeFactors, v.2.primeFactors⟩
        have hsqf_eq : ∀ d : ℕ, d ∣ N_star → d = ∏ p ∈ d.primeFactors, p := fun d hd => by
          have hd0 : d ≠ 0 := fun h => by rw [h] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
          have hsqd : Squarefree d := hN_star_sqf.squarefree_of_dvd hd
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
          refine prod_congr rfl fun p hp => ?_
          have hpp := (Nat.mem_primeFactors.mp hp).1
          have hle1 : d.factorization p ≤ 1 := by
            by_contra h2; push Not at h2
            have : p ^ 2 ∣ d := (hpp.pow_dvd_iff_le_factorization hd0).mpr h2
            exact hpp.not_isUnit (hsqd p (by simpa [sq] using this))
          have hge1 : 1 ≤ d.factorization p := (hpp.dvd_iff_one_le_factorization hd0).mp (Nat.mem_primeFactors.mp hp).2.1
          have heq1 : d.factorization p = 1 := by omega
          dsimp only; rw [heq1, pow_one]
        have hphi_mem : ∀ v ∈ Pairs1, phi v ∈ F_set := fun v hv => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
          have hdvd := (hT t ht).2.2.2.2.1
          have ⟨_, hcop, _, _⟩ := hdiv_props t.1 t.2.1 hdvd
          have hsub1 : t.1.primeFactors ⊆ N.primeFactors := by
            rw [← hN_star_pf]; exact Nat.primeFactors_mono ((dvd_mul_right _ _).trans hdvd) (by omega)
          have hsub2 : t.2.1.primeFactors ⊆ N.primeFactors \ t.1.primeFactors := fun p hp => by
            refine mem_sdiff.mpr ⟨?_, fun hp1 => ?_⟩
            · rw [← hN_star_pf]; exact Nat.primeFactors_mono ((dvd_mul_left _ _).trans hdvd) (by omega) hp
            · exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one
                (Nat.dvd_gcd (Nat.mem_primeFactors.mp hp1).2.1 (Nat.mem_primeFactors.mp hp).2.1 |>.trans (by rw [hcop.gcd_eq_one]))
          exact mem_sigma.mpr ⟨mem_powerset.mpr hsub1, mem_powerset.mpr hsub2⟩
        have hphi_inj : Set.InjOn phi ↑Pairs1 := fun v₁ hv₁ v₂ hv₂ heq => by
          obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hv₁
          obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp (mem_filter.mp hu₁).1
          obtain ⟨u₂, hu₂, rfl⟩ := mem_image.mp hv₂
          obtain ⟨t₂, ht₂, rfl⟩ := mem_image.mp (mem_filter.mp hu₂).1
          have hd1 := (hT t₁ ht₁).2.2.2.2.1
          have hd2 := (hT t₂ ht₂).2.2.2.2.1
          have h1 : t₁.1.primeFactors = t₂.1.primeFactors := congrArg Sigma.fst heq
          have h2 : t₁.2.1.primeFactors = t₂.2.1.primeFactors := by
            have := Sigma.mk.inj_iff.mp heq; exact eq_of_heq this.2
          ext
          · rw [hsqf_eq t₁.1 ((dvd_mul_right _ _).trans hd1), hsqf_eq t₂.1 ((dvd_mul_right _ _).trans hd2), h1]
          · rw [hsqf_eq t₁.2.1 ((dvd_mul_left _ _).trans hd1), hsqf_eq t₂.2.1 ((dvd_mul_left _ _).trans hd2), h2]
        have hval_eq : ∀ v ∈ Pairs1,
            (hFn z v.1 * hFn z v.2 / ((v.1 : ℝ) * (v.2 : ℝ))) *
              ∏ p ∈ N.primeFactors \ (v.1.primeFactors ∪ v.2.primeFactors), (1 - (1 : ℝ) / p) ^ 2 =
            (∏ p ∈ (phi v).1, hFn z p / p) * (∏ p ∈ (phi v).2, hFn z p / p) *
              (∏ p ∈ N.primeFactors \ ((phi v).1 ∪ (phi v).2), (1 - (1 : ℝ) / p) ^ 2) := fun v hv => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
          have hd := (hT t ht).2.2.2.2.1
          have hfac_h : ∀ d : ℕ, d ∣ N_star → hFn z d / (d : ℝ) = ∏ p ∈ d.primeFactors, hFn z p / (p : ℝ) := fun d hdd => by
            have hd0 : d ≠ 0 := fun h => by rw [h] at hdd; exact absurd (Nat.eq_zero_of_zero_dvd hdd) (by omega)
            have hsqd : Squarefree d := hN_star_sqf.squarefree_of_dvd hdd
            have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hsqf_eq d hdd
            have hhd : hFn z d = ∏ p ∈ d.primeFactors, hFn z p := by
              rw [(hFn_isBoundedMult hz).eq_prod_primeFactors hd0]
              refine prod_congr rfl fun p hp => ?_
              have hpp := (Nat.mem_primeFactors.mp hp).1
              have hle1 : d.factorization p ≤ 1 := by
                by_contra h2; push Not at h2
                exact hpp.not_isUnit (hsqd p (by simpa [sq] using (hpp.pow_dvd_iff_le_factorization hd0).mpr h2))
              have hge1 : 1 ≤ d.factorization p := (hpp.dvd_iff_one_le_factorization hd0).mp (Nat.mem_primeFactors.mp hp).2.1
              rw [show d.factorization p = 1 by omega, pow_one]
            rw [hhd, hd_eq, prod_div_distrib]
          rw [mul_div_mul_comm, hfac_h t.1 ((dvd_mul_right _ _).trans hd), hfac_h t.2.1 ((dvd_mul_left _ _).trans hd)]
        calc ∑ v ∈ Pairs1, (hFn z v.1 * hFn z v.2 / ((v.1 : ℝ) * (v.2 : ℝ))) *
              ∏ p ∈ N.primeFactors \ (v.1.primeFactors ∪ v.2.primeFactors), (1 - (1 : ℝ) / p) ^ 2
            = ∑ s ∈ Pairs1.image phi, (∏ p ∈ s.1, hFn z p / p) * (∏ p ∈ s.2, hFn z p / p) *
                (∏ p ∈ N.primeFactors \ (s.1 ∪ s.2), (1 - (1 : ℝ) / p) ^ 2) := by
              rw [sum_image hphi_inj]; exact sum_congr rfl hval_eq
          _ ≤ ∑ s ∈ F_set, (∏ p ∈ s.1, hFn z p / p) * (∏ p ∈ s.2, hFn z p / p) *
                (∏ p ∈ N.primeFactors \ (s.1 ∪ s.2), (1 - (1 : ℝ) / p) ^ 2) :=
              sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hphi_mem) fun s _ _ =>
                mul_nonneg (mul_nonneg (prod_nonneg fun p _ => div_nonneg ((hFn_isBoundedMult hz).nonneg _) (by positivity))
                  (prod_nonneg fun p _ => div_nonneg ((hFn_isBoundedMult hz).nonneg _) (by positivity)))
                  (prod_nonneg fun _ _ => sq_nonneg _)
          _ = ∏ p ∈ N.primeFactors, (hFn z p / p + hFn z p / p + (1 - (1 : ℝ) / p) ^ 2) := by
              rw [sum_sigma]; exact sum_disjoint_pairs_prod _ _ _
          _ ≤ ∏ p ∈ N.primeFactors, Real.exp (2 * ((hFn z p - 1) / p) + (1 : ℝ) / (p : ℝ) ^ 2) := by
              refine prod_le_prod (fun p _ => by
                have := (hFn_isBoundedMult hz).nonneg p
                have : 0 ≤ (1 - (1 : ℝ) / p) ^ 2 := sq_nonneg _
                positivity) fun p _ => ?_
              have h1 : hFn z p / p + hFn z p / p + (1 - (1 : ℝ) / p) ^ 2 =
                  1 + (2 * ((hFn z p - 1) / p) + (1 : ℝ) / (p : ℝ) ^ 2) := by ring
              rw [h1, add_comm]; exact Real.add_one_le_exp _
          _ = Real.exp (2 * ∑ p ∈ N.primeFactors, (hFn z p - 1) / p + ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ^ 2) := by
              rw [← Real.exp_sum, sum_add_distrib, ← mul_sum]
          _ ≤ Real.exp (2 * K_h + 1) := by
              refine Real.exp_le_exp.mpr ?_
              have hsubN : N.primeFactors ⊆ primesLE N := fun p hp =>
                mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1, (Nat.mem_primeFactors.mp hp).1⟩
              have h1 : ∑ p ∈ N.primeFactors, (hFn z p - 1) / p ≤ K_h :=
                (sum_le_sum_of_subset_of_nonneg hsubN fun p hp _ =>
                  div_nonneg (by linarith [hFn_ge_one (z := z) (by linarith) (mem_primesLE.mp hp).2.ne_zero]) (by positivity)).trans
                  (sum_hFn_sub_one_div_p_le hz N)
              have h2 : ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 :=
                (sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ => by positivity).trans (sum_prime_inv_sq_le N)
              linarith
      calc ∑ v ∈ Pairs1, ∑ u ∈ (Triples.filter (fun u => Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.1) = v),
              (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
              (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p))
          ≤ ∑ v ∈ Pairs1, (4 * C_m1 * C_Z * Real.exp (K_h + 2) * X * Real.sqrt (Real.log (Real.log x'))) *
              ((hFn z v.1 * hFn z v.2 / ((v.1 : ℝ) * (v.2 : ℝ))) *
                ∏ p ∈ N.primeFactors \ (v.1.primeFactors ∪ v.2.primeFactors), (1 - (1 : ℝ) / p) ^ 2) :=
            sum_le_sum hpair_bound
        _ = (4 * C_m1 * C_Z * Real.exp (K_h + 2) * X * Real.sqrt (Real.log (Real.log x'))) *
              ∑ v ∈ Pairs1, (hFn z v.1 * hFn z v.2 / ((v.1 : ℝ) * (v.2 : ℝ))) *
                ∏ p ∈ N.primeFactors \ (v.1.primeFactors ∪ v.2.primeFactors), (1 - (1 : ℝ) / p) ^ 2 :=
            (mul_sum _ _ _).symm
        _ ≤ (4 * C_m1 * C_Z * Real.exp (K_h + 2) * X * Real.sqrt (Real.log (Real.log x'))) * Real.exp (2 * K_h + 1) :=
            mul_le_mul_of_nonneg_left hPairs_sum (by positivity)
        _ = K_S11 * X * Real.sqrt (Real.log (Real.log x')) := by
            simp only [K_S11, Real.exp_add]; ring
    -- Subsum 2: `S'_{1,2}` (`q' ≤ Z`)
    have hS12 : ∑ u ∈ Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ)),
          (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
          (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) ≤
        K_S12 * X * Real.sqrt (Real.log (Real.log x')) := by
      -- First use `∏_{p ∣ M} (1 - 1/p) ≤ (∏_{p ∣ N} (1 - 1/p)) * ∏_{p ∣ A_neg} (1 - 1/p)⁻¹`
      set Pairs2 := (Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).image (fun u => (u.1, u.2.2))
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ℕ × ℕ × ℕ => (u.1, u.2.2))
        (fun u hu => mem_image_of_mem _ hu)]
      set C_Aneg : ℝ := max (4 * C_m2 * Real.exp (K_h + 2 * Real.exp 4)) (8 * Real.exp 4)
      have hAneg_bound : ∀ v ∈ Pairs2,
          ∑ u ∈ (Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = v),
            (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
            (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) ≤
          C_Aneg * X * (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) *
            ((hFn z v.1 / (v.1 : ℝ)) * (hFn z v.2 / (v.2 : ℝ))) := by
        intro v hv
        obtain ⟨u₀, hu₀, rfl⟩ := mem_image.mp hv
        set A_pos := u₀.1; set q' := u₀.2.2
        obtain ⟨t₀, ht₀, hu₀_eq⟩ := mem_image.mp (mem_filter.mp hu₀).1
        have hq'1 : 1 ≤ q' := by
          have hqeq : q' = t₀.2.2.2 := by simp only [q', ← hu₀_eq]
          rw [hqeq]; exact (hT t₀ ht₀).2.2.2.1
        set B_lim := 4 * X / (q' : ℝ)
        let g : ℕ → ℝ := fun n => if n = 0 then 0 else hFn z n * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / p)⁻¹
        have hg : IsBoundedMult g (2 * Real.exp 4) := {
          map_zero := by simp [g]
          map_one := by simp [g, (hFn_isBoundedMult hz).map_one]
          nonneg := fun n => by
            dsimp [g]; split_ifs
            · rfl
            · exact mul_nonneg ((hFn_isBoundedMult hz).nonneg _) (prod_nonneg fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
                have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                exact inv_nonneg.mpr (by linarith))
          map_mul_coprime := fun a b hcop => by
            dsimp [g]
            rcases eq_or_ne a 0 with rfl | ha0; simp
            rcases eq_or_ne b 0 with rfl | hb0; simp
            rw [if_neg (mul_ne_zero ha0 hb0), if_neg ha0, if_neg hb0,
                (hFn_isBoundedMult hz).map_mul_coprime a b hcop, Nat.primeFactors_mul ha0 hb0]
            have hdisj : Disjoint a.primeFactors b.primeFactors := Finset.disjoint_left.mpr fun p h1 h2 =>
              (Nat.mem_primeFactors.mp h1).1.not_dvd_one
                (Nat.dvd_gcd (Nat.mem_primeFactors.mp h1).2.1 (Nat.mem_primeFactors.mp h2).2.1 |>.trans (by rw [hcop.gcd_eq_one]))
            rw [prod_union hdisj]; ring
          prime_pow_le := fun p a hpp ha => by
            dsimp [g]; rw [if_neg (pow_ne_zero a hpp.ne_zero), Nat.primeFactors_pow p (by omega),
                hpp.primeFactors, prod_singleton]
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
            have h1 : (1 - (1 : ℝ) / p)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ (by linarith [one_div_le_one_div_of_le (by norm_num) hp2]) (by norm_num)]
              linarith [one_div_le_one_div_of_le (by norm_num) hp2]
            have h2 := (hFn_isBoundedMult hz).prime_pow_le p a hpp ha
            have h3 := (hFn_isBoundedMult hz).nonneg (p ^ a)
            nlinarith
        }
        -- Bound each term using `∏_{p ∣ M} (1 - 1/p) ≤ (∏_{p ∣ N} (1 - 1/p)) * ∏_{p ∣ A_neg} (1 - 1/p)⁻¹`
        have hstep_u : ∀ u ∈ (Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = (A_pos, q')),
            (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
              (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) ≤
            (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * (hFn z A_pos / (A_pos : ℝ)) * hFn z q' * g u.2.1 := by
          intro u hu
          have heq := (mem_filter.mp hu).2
          have huT := (mem_filter.mp (mem_filter.mp hu).1).1
          obtain ⟨t, ht, rfl⟩ := mem_image.mp huT
          have hpt := hT t ht
          have ⟨hAneg_dvd, _, _, _⟩ := hdiv_props t.1 t.2.1 hpt.2.2.2.2.1
          simp only [Prod.mk.injEq] at heq
          have hprod_le : ∏ p ∈ (N * t.1 / t.2.1).primeFactors, (1 - (1 : ℝ) / p) ≤
              (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * ∏ p ∈ t.2.1.primeFactors, (1 - (1 : ℝ) / p)⁻¹ := by
            have hsub : N.primeFactors \ t.2.1.primeFactors ⊆ (N * t.1 / t.2.1).primeFactors := fun p hp => by
              rw [mem_sdiff, Nat.mem_primeFactors] at hp
              have hpp := hp.1.1
              have hp_not : ¬ p ∣ t.2.1 := fun h => hp.2 (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩)
              have hmul : t.2.1 * (N / t.2.1) = N := Nat.mul_div_cancel' hAneg_dvd
              have hp_div : p ∣ N / t.2.1 := (hpp.dvd_mul.mp (hmul.symm ▸ hp.1.2.1)).resolve_left hp_not
              rw [← Nat.div_mul_right_comm hAneg_dvd]
              exact Nat.mem_primeFactors.mpr ⟨hpp, hp_div.trans (dvd_mul_right _ _), by
                have := (hdiv_props t.1 t.2.1 hpt.2.2.2.2.1).2.2.2
                rw [← Nat.div_mul_right_comm hAneg_dvd] at this; omega⟩
            have hAneg_sub : t.2.1.primeFactors ⊆ N.primeFactors := by
              rw [← hN_star_pf]; exact Nat.primeFactors_mono ((dvd_mul_left _ _).trans hpt.2.2.2.2.1) (by omega)
            have h1 : ∏ p ∈ (N * t.1 / t.2.1).primeFactors, (1 - (1 : ℝ) / p) ≤
                ∏ p ∈ N.primeFactors \ t.2.1.primeFactors, (1 - (1 : ℝ) / p) := by
              rw [← prod_sdiff hsub]
              refine mul_le_of_le_one_left (prod_nonneg fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.two_le
                linarith [one_div_le_one_div_of_le (by norm_num) hp2]) ?_
              exact prod_le_one (fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.two_le
                linarith [one_div_le_one_div_of_le (by norm_num) hp2]) (fun p _ => by
                linarith [show (0 : ℝ) ≤ (1 : ℝ) / p by positivity])
            have h2 : ∏ p ∈ N.primeFactors \ t.2.1.primeFactors, (1 - (1 : ℝ) / p) =
                (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * ∏ p ∈ t.2.1.primeFactors, (1 - (1 : ℝ) / p)⁻¹ := by
              have hpos : 0 < ∏ p ∈ t.2.1.primeFactors, (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
                linarith [one_div_le_one_div_of_le (by norm_num) hp2]
              rw [prod_inv_distrib, ← prod_sdiff hAneg_sub, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
            exact h1.trans_eq h2
          dsimp [g]; rw [if_neg (by omega : t.2.1 ≠ 0), heq.1, heq.2]
          rw [heq.1] at hprod_le
          have hnn : 0 ≤ hFn z A_pos * hFn z t.2.1 * hFn z q' / (A_pos : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg ((hFn_isBoundedMult hz).nonneg _) ((hFn_isBoundedMult hz).nonneg _))
              ((hFn_isBoundedMult hz).nonneg _)) (by positivity)
          exact (mul_le_mul_of_nonneg_left hprod_le hnn).trans_eq (by ring)
        -- Sum `g A_neg` over `A_neg ≤ B_lim = 4 * X / q'`!
        set Aneg_fib := ((Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = (A_pos, q'))).image (fun u => u.2.1)
        have hinj : Set.InjOn (fun u : ℕ × ℕ × ℕ => u.2.1)
            ↑((Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = (A_pos, q'))) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (mem_filter.mp hu₁).2; have h2 := (mem_filter.mp hu₂).2
          rcases u₁ with ⟨a1, b1, c1⟩; rcases u₂ with ⟨a2, b2, c2⟩
          simp only [Prod.mk.injEq] at h1 h2 heq ⊢
          exact ⟨h1.1.trans h2.1.symm, heq, h1.2.trans h2.2.symm⟩
        have hAneg_sum : ∑ a ∈ Aneg_fib, g a ≤ C_Aneg * (X / (q' : ℝ)) := by
          have hsub : Aneg_fib ⊆ Icc 1 ⌊B_lim⌋₊ := fun a ha => by
            obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
            have hu_eq := (mem_filter.mp hu).2
            obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hu).1).1
            have hpt := hT t ht
            simp only [Prod.mk.injEq] at hu_eq
            refine mem_Icc.mpr ⟨hpt.2.1, Nat.le_floor ?_⟩
            rw [le_div_iff₀ (by positivity)]
            have : (t.2.1 : ℝ) * (t.2.2.2 : ℝ) ≤ 4 * X := hpt.2.2.2.2.2.2.1
            rwa [hu_eq.2] at this
          rcases lt_or_ge B_lim 2 with hBlt2 | hBge2
          · -- `B_lim < 2`: `Icc 1 ⌊B_lim⌋₊ ⊆ {1}`!
            rcases lt_or_ge B_lim 1 with hBlt1 | hBge1
            · have hemp : Aneg_fib = ∅ := by
                ext a; simp only [notMem_empty, iff_false]
                intro ha
                have hmem := mem_Icc.mp (hsub ha)
                have : ⌊B_lim⌋₊ = 0 := Nat.floor_eq_zero.mpr hBlt1
                omega
              rw [hemp, sum_empty]; positivity
            · have hsub1 : Aneg_fib ⊆ {1} := fun a ha => by
                have hmem := mem_Icc.mp (hsub ha)
                have hfl : ⌊B_lim⌋₊ ≤ 1 := Nat.lt_succ_iff.mp (Nat.floor_lt (by linarith) |>.mpr hBlt2)
                exact mem_singleton.mpr (by omega)
              calc ∑ a ∈ Aneg_fib, g a ≤ ∑ a ∈ ({1} : Finset ℕ), g a :=
                    sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => hg.nonneg _
                _ = 1 := by simp [hg.map_one]
                _ ≤ 4 * X / (q' : ℝ) := hBge1
                _ ≤ C_Aneg * (X / (q' : ℝ)) := by
                    have h1 : 4 ≤ C_Aneg := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ 8 * Real.exp 4).trans (le_max_right _ _)
                    have : 4 * X / (q' : ℝ) = 4 * (X / (q' : ℝ)) := by ring
                    rw [this]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          · -- `B_lim ≥ 2`: apply `mult_sum_le_exp_sub` to `g`!
            have h1 := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg.nonneg _).trans (hm2 g hg B_lim hBge2)
            have hgp : ∑ p ∈ primesLE ⌊B_lim⌋₊, (g p - 1) / p ≤ K_h + 2 * Real.exp 4 := by
              have hterm : ∀ p ∈ primesLE ⌊B_lim⌋₊, (g p - 1) / p ≤ (hFn z p - 1) / p + 2 * Real.exp 4 / (p : ℝ) ^ 2 := fun p hp => by
                have hpp := (mem_primesLE.mp hp).2
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
                dsimp [g]; rw [if_neg hpp.ne_zero, hpp.primeFactors, prod_singleton]
                have hdiff : hFn z p * (1 - (1 : ℝ) / p)⁻¹ - 1 = (hFn z p - 1) + hFn z p / ((p : ℝ) - 1) := by
                  have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
                  have hne2 : (p : ℝ) ≠ 0 := by linarith
                  have hinv : (1 - (1 : ℝ) / p)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp
                  rw [hinv]; field_simp; ring
                have hfp : hFn z p ≤ Real.exp 4 := by simpa using (hFn_isBoundedMult hz).prime_pow_le p 1 hpp le_rfl
                have hdiv_le : hFn z p / ((p : ℝ) - 1) / p ≤ 2 * Real.exp 4 / (p : ℝ) ^ 2 := by
                  rw [div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
                  have h1 : hFn z p * (p : ℝ) ^ 2 ≤ Real.exp 4 * (p : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_right hfp (sq_nonneg _)
                  have h2 : Real.exp 4 * (p : ℝ) ^ 2 ≤ 2 * Real.exp 4 * (((p : ℝ) - 1) * p) := by
                    have hp_sq : (p : ℝ) ^ 2 ≤ 2 * (((p : ℝ) - 1) * p) := by nlinarith
                    linarith [mul_le_mul_of_nonneg_left hp_sq (Real.exp_pos 4).le]
                  linarith
                rw [hdiff, add_div]; linarith
              calc ∑ p ∈ primesLE ⌊B_lim⌋₊, (g p - 1) / p
                  ≤ ∑ p ∈ primesLE ⌊B_lim⌋₊, ((hFn z p - 1) / p + 2 * Real.exp 4 * ((1 : ℝ) / (p : ℝ) ^ 2)) :=
                    sum_le_sum fun p hp => (hterm p hp).trans_eq (by ring)
                _ = ∑ p ∈ primesLE ⌊B_lim⌋₊, (hFn z p - 1) / p +
                      2 * Real.exp 4 * ∑ p ∈ primesLE ⌊B_lim⌋₊, (1 : ℝ) / (p : ℝ) ^ 2 := by
                    rw [sum_add_distrib, ← mul_sum]
                _ ≤ K_h + 2 * Real.exp 4 * 1 :=
                    add_le_add (sum_hFn_sub_one_div_p_le hz _)
                      (mul_le_mul_of_nonneg_left (sum_prime_inv_sq_le _) (by positivity))
                _ = K_h + 2 * Real.exp 4 := by ring
            calc ∑ a ∈ Aneg_fib, g a
                ≤ C_m2 * B_lim * Real.exp (K_h + 2 * Real.exp 4) :=
                  h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgp) (by positivity))
              _ = (4 * C_m2 * Real.exp (K_h + 2 * Real.exp 4)) * (X / (q' : ℝ)) := by simp only [B_lim]; ring
              _ ≤ C_Aneg * (X / (q' : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have hN_nn : 0 ≤ ∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
          linarith [one_div_le_one_div_of_le (by norm_num) hp2]
        have hpref_nn : 0 ≤ (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * (hFn z A_pos / (A_pos : ℝ)) * hFn z q' :=
          mul_nonneg (mul_nonneg hN_nn (div_nonneg ((hFn_isBoundedMult hz).nonneg _) (by positivity)))
            ((hFn_isBoundedMult hz).nonneg _)
        calc ∑ u ∈ (Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = (A_pos, q')),
              (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
                (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p))
            ≤ ∑ u ∈ (Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = (A_pos, q')),
                (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * (hFn z A_pos / (A_pos : ℝ)) * hFn z q' * g u.2.1 :=
              sum_le_sum hstep_u
          _ = ((∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * (hFn z A_pos / (A_pos : ℝ)) * hFn z q') *
                ∑ a ∈ Aneg_fib, g a := by rw [← mul_sum, sum_image hinj]
          _ ≤ ((∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) * (hFn z A_pos / (A_pos : ℝ)) * hFn z q') *
                (C_Aneg * (X / (q' : ℝ))) := mul_le_mul_of_nonneg_left hAneg_sum hpref_nn
          _ = C_Aneg * X * (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) *
                ((hFn z A_pos / (A_pos : ℝ)) * (hFn z q' / (q' : ℝ))) := by ring
      -- Bound `∑_{(A_pos, q') ∈ Pairs2} (h(A_pos)/A_pos) * (h(q')/q')` by splitting into product!
      have hApos_prod : (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) *
            ∑ S ∈ N.primeFactors.powerset, (∏ p ∈ S, hFn z p / (p : ℝ)) ≤ Real.exp K_h := by
        rw [← Finset.prod_one_add, ← prod_mul_distrib]
        calc ∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p) * (1 + hFn z p / p)
            ≤ ∏ p ∈ N.primeFactors, Real.exp ((hFn z p - 1) / p) := by
              refine prod_le_prod (fun p hp => by
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
                have := (hFn_isBoundedMult hz).nonneg p
                have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                exact mul_nonneg (by linarith) (by positivity)) fun p _ => ?_
              have h1 : (1 - (1 : ℝ) / p) * (1 + hFn z p / p) =
                  1 + (hFn z p - 1) / p - hFn z p / (p : ℝ) ^ 2 := by ring
              have h2 : 0 ≤ hFn z p / (p : ℝ) ^ 2 := div_nonneg ((hFn_isBoundedMult hz).nonneg p) (by positivity)
              have h3 := Real.add_one_le_exp ((hFn z p - 1) / p)
              linarith
          _ = Real.exp (∑ p ∈ N.primeFactors, (hFn z p - 1) / p) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp K_h := by
              refine Real.exp_le_exp.mpr ?_
              have hsubN : N.primeFactors ⊆ primesLE N := fun p hp =>
                mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1, (Nat.mem_primeFactors.mp hp).1⟩
              exact (sum_le_sum_of_subset_of_nonneg hsubN fun p hp _ =>
                div_nonneg (by linarith [hFn_ge_one (z := z) (by linarith) (mem_primesLE.mp hp).2.ne_zero]) (by positivity)).trans
                (sum_hFn_sub_one_div_p_le hz N)
      have hq_div_sum : ∑ q' ∈ Icc 1 ⌊Z⌋₊, hFn z q' / (q' : ℝ) ≤
          Real.exp (2 * Real.exp 4 + K_h + C₂) * Real.sqrt (Real.log (Real.log x')) := by
        have hdiv := mult_sum_div_le (hFn_isBoundedMult hz) (Real.exp_pos 4).le hZ2
        have hM := (abs_le.mp (hM2 Z hZ2)).2
        have hKh := sum_hFn_sub_one_div_p_le hz ⌊Z⌋₊
        have hsplit : ∑ p ∈ primesLE ⌊Z⌋₊, hFn z p / p =
            ∑ p ∈ primesLE ⌊Z⌋₊, (hFn z p - 1) / p + ∑ p ∈ primesLE ⌊Z⌋₊, (1 : ℝ) / p := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
        have hlogZ : Real.log Z = Real.sqrt (Real.log (Real.log x')) := Real.log_exp _
        calc ∑ q' ∈ Icc 1 ⌊Z⌋₊, hFn z q' / (q' : ℝ)
            ≤ Real.exp (2 * Real.exp 4) * Real.exp (K_h + (Real.log (Real.log Z) + C₂)) :=
              hdiv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hsplit]; linarith)) (Real.exp_pos _).le)
          _ = Real.exp (2 * Real.exp 4 + K_h + C₂) * Real.log Z := by
              rw [show K_h + (Real.log (Real.log Z) + C₂) = Real.log (Real.log Z) + (K_h + C₂) by ring,
                  Real.exp_add, Real.exp_log (Real.log_pos (by linarith))]
              rw [show Real.exp (2 * Real.exp 4) * (Real.log Z * Real.exp (K_h + C₂)) =
                    (Real.exp (2 * Real.exp 4) * Real.exp (K_h + C₂)) * Real.log Z by ring, ← Real.exp_add]
              ring_nf
          _ = Real.exp (2 * Real.exp 4 + K_h + C₂) * Real.sqrt (Real.log (Real.log x')) := by rw [hlogZ]
      -- Map `Pairs2` injectively into `N.primeFactors.powerset ×ˢ Icc 1 ⌊Z⌋₊`
      let ψ : ℕ × ℕ → Finset ℕ × ℕ := fun v => (v.1.primeFactors, v.2)
      have hsqf_eq : ∀ d : ℕ, d ∣ N_star → d = ∏ p ∈ d.primeFactors, p := fun d hd => by
        have hd0 : d ≠ 0 := fun h => by rw [h] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
        have hsqd : Squarefree d := hN_star_sqf.squarefree_of_dvd hd
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
        refine prod_congr rfl fun p hp => ?_
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hle1 : d.factorization p ≤ 1 := by
          by_contra h2; push Not at h2
          exact hpp.not_isUnit (hsqd p (by simpa [sq] using (hpp.pow_dvd_iff_le_factorization hd0).mpr h2))
        have hge1 : 1 ≤ d.factorization p := (hpp.dvd_iff_one_le_factorization hd0).mp (Nat.mem_primeFactors.mp hp).2.1
        dsimp only; rw [show d.factorization p = 1 by omega, pow_one]
      have hψ_inj : Set.InjOn ψ ↑Pairs2 := fun v₁ hv₁ v₂ hv₂ heq => by
        obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hv₁
        obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp (mem_filter.mp hu₁).1
        obtain ⟨u₂, hu₂, rfl⟩ := mem_image.mp hv₂
        obtain ⟨t₂, ht₂, rfl⟩ := mem_image.mp (mem_filter.mp hu₂).1
        have hd1 := (dvd_mul_right t₁.1 t₁.2.1).trans (hT t₁ ht₁).2.2.2.2.1
        have hd2 := (dvd_mul_right t₂.1 t₂.2.1).trans (hT t₂ ht₂).2.2.2.2.1
        simp only [ψ, Prod.mk.injEq] at heq
        ext
        · rw [hsqf_eq t₁.1 hd1, hsqf_eq t₂.1 hd2, heq.1]
        · exact heq.2
      have hψ_mem : ∀ v ∈ Pairs2, ψ v ∈ N.primeFactors.powerset ×ˢ Icc 1 ⌊Z⌋₊ := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        have huZ : ¬ Z < (u.2.2 : ℝ) := (mem_filter.mp hu).2
        obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
        have hpt := hT t ht
        refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_Icc.mpr ⟨hpt.2.2.2.1, Nat.le_floor (not_lt.mp huZ)⟩⟩
        rw [← hN_star_pf]; exact Nat.primeFactors_mono ((dvd_mul_right _ _).trans hpt.2.2.2.2.1) (by omega)
      have hPairs2_sum : ∑ v ∈ Pairs2, (hFn z v.1 / (v.1 : ℝ)) * (hFn z v.2 / (v.2 : ℝ)) ≤
          (∑ S ∈ N.primeFactors.powerset, ∏ p ∈ S, hFn z p / (p : ℝ)) *
          (∑ q' ∈ Icc 1 ⌊Z⌋₊, hFn z q' / (q' : ℝ)) := by
        have hval : ∀ v ∈ Pairs2, (hFn z v.1 / (v.1 : ℝ)) * (hFn z v.2 / (v.2 : ℝ)) =
            (∏ p ∈ (ψ v).1, hFn z p / (p : ℝ)) * (hFn z (ψ v).2 / ((ψ v).2 : ℝ)) := fun v hv => by
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
          have hdd := (dvd_mul_right t.1 t.2.1).trans (hT t ht).2.2.2.2.1
          have hd0 : t.1 ≠ 0 := by have := (hT t ht).1; omega
          have hsqd : Squarefree t.1 := hN_star_sqf.squarefree_of_dvd hdd
          have hd_eq : (t.1 : ℝ) = ∏ p ∈ t.1.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast hsqf_eq t.1 hdd
          have hhd : hFn z t.1 = ∏ p ∈ t.1.primeFactors, hFn z p := by
            rw [(hFn_isBoundedMult hz).eq_prod_primeFactors hd0]
            refine prod_congr rfl fun p hp => ?_
            have hpp := (Nat.mem_primeFactors.mp hp).1
            have hle1 : t.1.factorization p ≤ 1 := by
              by_contra h2; push Not at h2
              exact hpp.not_isUnit (hsqd p (by simpa [sq] using (hpp.pow_dvd_iff_le_factorization hd0).mpr h2))
            have hge1 : 1 ≤ t.1.factorization p := (hpp.dvd_iff_one_le_factorization hd0).mp (Nat.mem_primeFactors.mp hp).2.1
            rw [show t.1.factorization p = 1 by omega, pow_one]
          simp only [ψ, hhd, hd_eq, prod_div_distrib]
        calc ∑ v ∈ Pairs2, (hFn z v.1 / (v.1 : ℝ)) * (hFn z v.2 / (v.2 : ℝ))
            = ∑ s ∈ Pairs2.image ψ, (∏ p ∈ s.1, hFn z p / (p : ℝ)) * (hFn z s.2 / (s.2 : ℝ)) := by
              rw [sum_image hψ_inj]; exact sum_congr rfl hval
          _ ≤ ∑ s ∈ N.primeFactors.powerset ×ˢ Icc 1 ⌊Z⌋₊, (∏ p ∈ s.1, hFn z p / (p : ℝ)) * (hFn z s.2 / (s.2 : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hψ_mem) fun s _ _ =>
                mul_nonneg (prod_nonneg fun p _ => div_nonneg ((hFn_isBoundedMult hz).nonneg _) (by positivity))
                  (div_nonneg ((hFn_isBoundedMult hz).nonneg _) (by positivity))
          _ = (∑ S ∈ N.primeFactors.powerset, ∏ p ∈ S, hFn z p / (p : ℝ)) *
                (∑ q' ∈ Icc 1 ⌊Z⌋₊, hFn z q' / (q' : ℝ)) := by
              rw [sum_product, sum_mul]; exact sum_congr rfl fun S _ => by dsimp only; exact (mul_sum _ _ _).symm
      have hN_nn : 0 ≤ ∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2]
      calc ∑ v ∈ Pairs2, ∑ u ∈ (Triples.filter (fun u => ¬ Z < (u.2.2 : ℝ))).filter (fun u => (u.1, u.2.2) = v),
              (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
                (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p))
          ≤ ∑ v ∈ Pairs2, (C_Aneg * X * (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p))) *
              ((hFn z v.1 / (v.1 : ℝ)) * (hFn z v.2 / (v.2 : ℝ))) := sum_le_sum hAneg_bound
        _ = (C_Aneg * X * (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p))) *
              ∑ v ∈ Pairs2, (hFn z v.1 / (v.1 : ℝ)) * (hFn z v.2 / (v.2 : ℝ)) := (mul_sum _ _ _).symm
        _ ≤ (C_Aneg * X * (∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p))) *
              ((∑ S ∈ N.primeFactors.powerset, ∏ p ∈ S, hFn z p / (p : ℝ)) *
                (∑ q' ∈ Icc 1 ⌊Z⌋₊, hFn z q' / (q' : ℝ))) :=
            mul_le_mul_of_nonneg_left hPairs2_sum (by positivity)
        _ = C_Aneg * X * ((∏ p ∈ N.primeFactors, (1 - (1 : ℝ) / p)) *
              ∑ S ∈ N.primeFactors.powerset, ∏ p ∈ S, hFn z p / (p : ℝ)) *
              (∑ q' ∈ Icc 1 ⌊Z⌋₊, hFn z q' / (q' : ℝ)) := by ring
        _ ≤ C_Aneg * X * Real.exp K_h * (Real.exp (2 * Real.exp 4 + K_h + C₂) * Real.sqrt (Real.log (Real.log x'))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hApos_prod (by positivity)) hq_div_sum
              (sum_nonneg fun _ _ => div_nonneg ((hFn_isBoundedMult hz).nonneg _) (by positivity)) (by positivity)
        _ = K_S12 * X * Real.sqrt (Real.log (Real.log x')) := by simp only [K_S12, C_Aneg]; ring
    linarith
  -- Combine `hgroup`, `hStepA`, `hS1'_bound`, and `hlogx'_le`!
  rw [hgroup]
  have hcomb : ∑ u ∈ Triples, (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
        ∑ a' ∈ (Tuples.filter (fun t => (t.1, t.2.1, t.2.2.2) = u)).image (fun t => t.2.2.1), hFn z a' / (a' : ℝ) ≤
      K_1 * (Real.log x' / Real.sqrt (Real.log (Real.log x'))) *
        (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) *
      ∑ u ∈ Triples, (hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ)) *
        (∏ p ∈ (N * u.1 / u.2.1).primeFactors, (1 - (1 : ℝ) / p)) := by
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    have hnn : 0 ≤ hFn z u.1 * hFn z u.2.1 * hFn z u.2.2 / (u.1 : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg ((hFn_isBoundedMult hz).nonneg _) ((hFn_isBoundedMult hz).nonneg _))
        ((hFn_isBoundedMult hz).nonneg _)) (by positivity)
    exact (mul_le_mul_of_nonneg_left (hStepA u hu) hnn).trans_eq (by ring)
  have hsq_pos : 0 < Real.sqrt (Real.log (Real.log x')) := by linarith
  have hfac_nn : 0 ≤ K_1 * (Real.log x' / Real.sqrt (Real.log (Real.log x'))) *
      (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg (by linarith [hx_le_x'])) (Real.sqrt_nonneg _))) hJ_prod_nn
  calc _ ≤ K_1 * (Real.log x' / Real.sqrt (Real.log (Real.log x'))) *
            (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) *
            ((K_S11 + K_S12) * X * Real.sqrt (Real.log (Real.log x'))) :=
          hcomb.trans (mul_le_mul_of_nonneg_left hS1'_bound hfac_nn)
    _ = K_1 * (K_S11 + K_S12) * X * Real.log x' * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) := by
          field_simp [hsq_pos.ne']
    _ ≤ K_1 * (K_S11 + K_S12) * X * (K_scale * Real.log x) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) := by
          gcongr
    _ = K_tot * X * Real.log x * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) := by
          simp only [K_tot]; ring

/-! ### Part 3: Proposition 5.2 (`key_proposition_for_rationals`, Section 6 of KLL25) -/

set_option maxHeartbeats 1600000 in
/-- **Proposition 5.2 (`prop:key proposition for rationals`, Section 6 of KLL25)**:
For `x ≥ 3`, `y, z ≥ 1`, numerator-primitive `R, S ⊆ {α ∈ ℚ_{≥ 1} : H(α) ≤ x}`, and
`E ⊆ {(ρ, σ) ∈ R × S : y < [ρ, σ] ≤ 2y, L(ρ/σ; z) > 1}`, the 3-weight of `(1/·, R, S, E)`
satisfies `λ^{(3)}(G) ≤ C * (y * log x)^2 * exp(-4z)`. -/
theorem key_proposition_for_rationals :
    ∃ C > 0, ∀ {x y z : ℝ}, 3 ≤ x → 1 ≤ y → 1 ≤ z →
      ∀ {R_set S_set : Finset ℚ} {E : Finset (ℚ × ℚ)},
        (∀ α ∈ R_set, (1 : ℚ) ≤ α ∧ (ratHeight α : ℝ) ≤ x) →
        (∀ β ∈ S_set, (1 : ℚ) ≤ β ∧ (ratHeight β : ℝ) ≤ x) →
        IsNumeratorPrimitive (R_set : Set ℚ) → IsNumeratorPrimitive (S_set : Set ℚ) →
        ∀ (hE_sub : E ⊆ R_set ×ˢ S_set),
        (∀ e ∈ E, y < bracket (e.1 : ℝ) (e.2 : ℝ) ∧ bracket (e.1 : ℝ) (e.2 : ℝ) ≤ 2 * y ∧
          1 < LRat (e.1 / e.2) z) →
        let G : WBGraph ℚ := {
          μ := fun α => if 0 < α then (1 : ℝ) / (α : ℝ) else 1
          μ_pos := fun α => by split_ifs with h; exact div_pos one_pos (by exact_mod_cast h); exact one_pos
          V := R_set, W := S_set, E := E, E_sub := hE_sub }
        G.thetaWeight 3 ≤ C * (y * Real.log x) ^ 2 * Real.exp (-4 * z) := by
  obtain ⟨C_core, hCcore_pos, hcore⟩ := core_sum_bound
  set P := params2001
  -- Constant from all fixed factors in Section 6:
  set K_G4 : ℝ := (1 - 1 / P.θ) ^ (-P.θ)
  set K_rem : ℝ := Real.exp (4 * P.C₆ + 4 * P.C₈ * 2)
  set K_main : ℝ := 2 * P.C₇ * Real.exp 2 * K_G4 * K_rem * 64 * C_core ^ 2
  refine ⟨K_main, by
    have h1 : 0 < 1 - 1 / P.θ := by simp only [P, params2001]; norm_num
    have hKG4 : 0 < K_G4 := Real.rpow_pos_of_pos h1 _
    have hC₇ := P.C₇_pos
    positivity,
    fun {x y z} hx hy hz {R_set S_set E} hR_bnd hS_bnd hR_prim hS_prim hE_sub hE_prop => ?_⟩
  intro G
  by_cases hG_nt : G.NonTrivial
  · -- Lift `G` to initial GCDGraph with `P = ∅`
    let G0 : GCDGraph := {
      G := G
      V_pos := fun v hv => lt_of_lt_of_le (by norm_num) (hR_bnd v hv).1
      W_pos := fun w hw => lt_of_lt_of_le (by norm_num) (hS_bnd w hw).1
      P := ∅, P_prime := fun _ h => by simp at h
      f := fun _ => 0, g := fun _ => 0
      num_dvd_V := fun _ h => by simp at h
      num_dvd_W := fun _ h => by simp at h
      den_dvd_V := fun _ h => by simp at h
      den_dvd_W := fun _ h => by simp at h
      gcd_num_exact := fun _ h => by simp at h
      gcd_den_exact := fun _ h => by simp at h
    }
    have hG0_q : G.thetaWeight 3 ≤ G0.quality P.θ := by
      have h1 : G.thetaWeight 3 ≤ G.thetaWeight P.θ :=
        WBGraph.thetaWeight_anti_theta (by simp only [P, params2001]; norm_num) (by simp only [P, params2001]; norm_num) G
      simpa [GCDGraph.quality, G0] using h1
    -- Phase 1 (`G₁`): `iterate_step_1`
    obtain ⟨G₁, hG₁_ex, hG₁_nt, hG₁_max, hG₁_Rbig, hG₁_flat, hG₁_q⟩ := iterate_step_1 P (G := G0) hG_nt rfl
    set U : ℕ := (G₁.P.filter (fun p : ℕ => P.C₆ < (p : ℝ) ∧ G₁.f p ≠ G₁.g p)).card
    -- Phase 2 (`G₂`): `structure_step_prop` with `a p = if z < p then 1/p else 0`
    let a_fn : ℕ → ℝ := fun p => if z < (p : ℝ) then (1 : ℝ) / p else 0
    obtain ⟨G₂, hG₂_ex, hG₂_P, hG₂_f, hG₂_g, hG₂_nt, hG₂_max, hG₂_str, hG₂_a, hG₂_q⟩ :=
      GCDGraph.structure_step_prop hG₁_nt hG₁_max hG₁_Rbig hG₁_flat a_fn (fun p => by dsimp [a_fn]; split_ifs <;> positivity)
    have hG₂_Rbig : ∀ p ∈ G₂.R, P.C₆ < (p : ℝ) := fun p hp =>
      hG₁_Rbig p (GCDGraph.R_subset_of_subgraph hG₂_ex.1 hp)
    -- Phase 3 (`G₃`): `iterate_step_2_denominators`
    obtain ⟨G₃, hG₃_ne, hG₃_nt, hG₃_max, hG₃_str, hG₃_rneg, hG₃_Psub, hG₃_fg, hG₃_q⟩ :=
      iterate_step_2_denominators P hG₂_nt hG₂_max hG₂_str hG₂_Rbig
    -- Note `G₃.G.IsSubgraph G` and `G₂.IsExact` (since `G₂.P = G₁.P` and `G₁.IsExactSubgraph G0` with `G0.P = ∅`)
    have hG₂_exact : G₂.IsExact := fun p hp => by
      have hp1 : p ∈ G₁.P \ G0.P := mem_sdiff.mpr ⟨hG₂_P ▸ hp, by simp [G0]⟩
      have h1 := hG₁_ex.2 p hp1
      rw [hG₂_f, hG₂_g]
      exact ⟨fun v hv => h1.1 v (hG₂_ex.1.1.2.1 hv), fun w hw => h1.2 w (hG₂_ex.1.1.2.2.1 hw)⟩
    have hG₃_subG : G₃.G.IsSubgraph G := hG₃_ne.1.1.trans (hG₂_ex.1.1.trans hG₁_ex.1.1)
    -- Choose `kp p` for each `p ∈ G₃.R`, and prove `0 < kp p` (since `G₃.RNeg = ∅`!)
    let kp : ℕ → ℤ := fun p => if h : p ∈ G₃.R then (hG₃_str p h).choose else 0
    have hkp_edge : ∀ p ∈ G₃.R, ∀ e ∈ G₃.G.E,
        (padicValRatInt p e.1 - kp p, padicValRatInt p e.2 - kp p) ∈
          ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := fun p hp => by
      simp only [kp, dif_pos hp]; exact (hG₃_str p hp).choose_spec
    have hkp_pos : ∀ p ∈ G₃.R, 0 < kp p := fun p hp => by
      have hne := GCDGraph.structured_k_ne_zero hp (hkp_edge p hp)
      by_contra hle; push Not at hle
      have hkp_neg : kp p < 0 := by omega
      have hmem_neg : p ∈ G₃.RNeg := mem_filter.mpr ⟨hp, fun e he => by
        have h5 := hkp_edge p hp e he
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
        omega⟩
      rw [hG₃_rneg] at hmem_neg; exact notMem_empty _ hmem_neg
    -- Define `d±, e±, j±, D-, E-, J-, N, N*`
    set d_pos : ℕ := ∏ p ∈ G₂.P, p ^ intPosPart (G₃.f p)
    set d_neg : ℕ := ∏ p ∈ G₂.P, p ^ intNegPart (G₃.f p)
    set e_pos : ℕ := ∏ p ∈ G₂.P, p ^ intPosPart (G₃.g p)
    set e_neg : ℕ := ∏ p ∈ G₂.P, p ^ intNegPart (G₃.g p)
    set D_neg : ℕ := ∏ p ∈ G₃.P \ G₂.P, p ^ intNegPart (G₃.f p)
    set E_neg : ℕ := ∏ p ∈ G₃.P \ G₂.P, p ^ intNegPart (G₃.g p)
    set j_pos : ℕ := Nat.gcd d_pos e_pos
    set j_neg : ℕ := Nat.gcd d_neg e_neg
    set J_neg : ℕ := Nat.gcd D_neg E_neg
    set N : ℕ := ∏ p ∈ G₃.R, p ^ (kp p).toNat
    set N_star : ℕ := ∏ p ∈ G₃.R, p
    have hd_pos1 : 1 ≤ d_pos := prod_pos fun p hp => pow_pos (G₂.P_prime p hp).pos _
    have hd_neg1 : 1 ≤ d_neg := prod_pos fun p hp => pow_pos (G₂.P_prime p hp).pos _
    have he_pos1 : 1 ≤ e_pos := prod_pos fun p hp => pow_pos (G₂.P_prime p hp).pos _
    have he_neg1 : 1 ≤ e_neg := prod_pos fun p hp => pow_pos (G₂.P_prime p hp).pos _
    have hD_neg1 : 1 ≤ D_neg := prod_pos fun p hp => pow_pos (G₃.P_prime p (mem_sdiff.mp hp).1).pos _
    have hE_neg1 : 1 ≤ E_neg := prod_pos fun p hp => pow_pos (G₃.P_prime p (mem_sdiff.mp hp).1).pos _
    have hj_pos1 : 1 ≤ j_pos := Nat.gcd_pos_of_pos_left _ (by omega)
    have hj_neg1 : 1 ≤ j_neg := Nat.gcd_pos_of_pos_left _ (by omega)
    have hJ_neg1 : 1 ≤ J_neg := Nat.gcd_pos_of_pos_left _ (by omega)
    have hN1 : 1 ≤ N := prod_pos fun p hp => pow_pos (GCDGraph.mem_R_iff.mp hp).1.pos _
    -- Prime factorizations of `d±, e±, D-, E-, N`
    have hpf_prod_pow : ∀ (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (ex : ℕ → ℕ) (q : ℕ),
        (∏ p ∈ S, p ^ ex p).factorization q = if q ∈ S then ex q else 0 := fun S hS ex q => by
      rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)]
      simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h1 : ∀ p ∈ S, ex p * p.factorization q = if p = q then ex q else 0 := fun p hp => by
        rw [(hS p hp).factorization]
        by_cases h : p = q
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
      rw [sum_congr rfl h1, sum_ite_eq']
    have hN_pf : N.primeFactors = G₃.R := by
      ext p; simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hdvd, _⟩
        have hpos : 0 < N.factorization p := (hpp.dvd_iff_one_le_factorization (by omega)).mp hdvd
        rw [hpf_prod_pow G₃.R (fun q hq => (GCDGraph.mem_R_iff.mp hq).1) _ p] at hpos
        split_ifs at hpos with hpR
        · exact hpR
        · omega
      · intro hpR
        have hpp := (GCDGraph.mem_R_iff.mp hpR).1
        refine ⟨hpp, (hpp.dvd_iff_one_le_factorization (by omega)).mpr ?_, by omega⟩
        rw [hpf_prod_pow G₃.R (fun q hq => (GCDGraph.mem_R_iff.mp hq).1) _ p, if_pos hpR]
        have := hkp_pos p hpR; omega
    have hN_star_dvd : N_star ∣ N := by
      simp only [N_star, ← hN_pf]; exact Nat.prod_primeFactors_dvd N
    -- `N.Coprime J_neg` and `J_neg ≤ x`
    have hNJ_cop : N.Coprime J_neg := by
      refine Nat.coprime_of_dvd fun p hpp hpN hpJ => ?_
      have hpR : p ∈ G₃.R := hN_pf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpN, by omega⟩
      have hpD : p ∣ D_neg := hpJ.trans (Nat.gcd_dvd_left _ _)
      have hpos : 0 < D_neg.factorization p := (hpp.dvd_iff_one_le_factorization (by omega)).mp hpD
      rw [hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p] at hpos
      split_ifs at hpos with hpP
      · exact (GCDGraph.mem_R_iff.mp hpR).2.1 (mem_sdiff.mp hpP).1
      · omega
    have ⟨⟨v₀, w₀⟩, hv₀w₀⟩ : G₃.G.E.Nonempty := hG₃_nt
    have hv₀V3 : v₀ ∈ G₃.G.V := (mem_product.mp (G₃.G.E_sub hv₀w₀)).1
    have hw₀W3 : w₀ ∈ G₃.G.W := (mem_product.mp (G₃.G.E_sub hv₀w₀)).2
    have hD_neg_dvd_v : ∀ v ∈ G₃.G.V, d_neg * D_neg ∣ v.den := fun v hv => by
      have hden_ne : v.den ≠ 0 := v.den_pos.ne'
      rw [← Nat.factorization_le_iff_dvd (by positivity) hden_ne]
      intro p
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          hpf_prod_pow G₂.P G₂.P_prime _ p, hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p]
      by_cases hp2 : p ∈ G₂.P
      · have hpnot : p ∉ G₃.P \ G₂.P := fun h => (mem_sdiff.mp h).2 hp2
        rw [if_pos hp2, if_neg hpnot, add_zero]
        exact ((G₃.P_prime p (hG₃_ne.1.2.1 hp2)).pow_dvd_iff_le_factorization hden_ne).mp
          (G₃.den_dvd_V p (hG₃_ne.1.2.1 hp2) v hv)
      · by_cases hp3 : p ∈ G₃.P
        · rw [if_neg hp2, if_pos (mem_sdiff.mpr ⟨hp3, hp2⟩), zero_add]
          exact ((G₃.P_prime p hp3).pow_dvd_iff_le_factorization hden_ne).mp (G₃.den_dvd_V p hp3 v hv)
        · rw [if_neg hp2, if_neg (fun h => hp3 (mem_sdiff.mp h).1)]; simp
    have hE_neg_dvd_w : ∀ w ∈ G₃.G.W, e_neg * E_neg ∣ w.den := fun w hw => by
      have hden_ne : w.den ≠ 0 := w.den_pos.ne'
      rw [← Nat.factorization_le_iff_dvd (by positivity) hden_ne]
      intro p
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          hpf_prod_pow G₂.P G₂.P_prime _ p, hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p]
      by_cases hp2 : p ∈ G₂.P
      · have hpnot : p ∉ G₃.P \ G₂.P := fun h => (mem_sdiff.mp h).2 hp2
        rw [if_pos hp2, if_neg hpnot, add_zero]
        exact ((G₃.P_prime p (hG₃_ne.1.2.1 hp2)).pow_dvd_iff_le_factorization hden_ne).mp
          (G₃.den_dvd_W p (hG₃_ne.1.2.1 hp2) w hw)
      · by_cases hp3 : p ∈ G₃.P
        · rw [if_neg hp2, if_pos (mem_sdiff.mpr ⟨hp3, hp2⟩), zero_add]
          exact ((G₃.P_prime p hp3).pow_dvd_iff_le_factorization hden_ne).mp (G₃.den_dvd_W p hp3 w hw)
        · rw [if_neg hp2, if_neg (fun h => hp3 (mem_sdiff.mp h).1)]; simp
    have hJ_le_x : (J_neg : ℝ) ≤ x := by
      have h1 : J_neg ≤ v₀.den := Nat.le_of_dvd v₀.den_pos ((Nat.gcd_dvd_left D_neg E_neg).trans ((dvd_mul_left _ _).trans (hD_neg_dvd_v v₀ hv₀V3)))
      have h2 : v₀.den ≤ ratHeight v₀ := le_max_right _ _
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (hR_bnd v₀ (hG₃_subG.2.1 hv₀V3)).2
    -- Quality loss factor `∏_{p ∈ G₃.P} p^{|f₃(p) - g₃(p)|} = d+ e+ d- D- e- E- / (j+ j- J-)^2` (`eq:quality loss factor`)
    have hq_loss_eq : ∏ p ∈ G₃.P, (p : ℝ) ^ (G₃.f p - G₃.g p).natAbs =
        ((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2 := by
      -- Prove the exact integer equality `((∏ p ∈ G₃.P, p^|f p - g p|) * (j+ * j- * J-)^2) = d+ * e+ * d- * D- * e- * E-`!
      have hnat_eq : (∏ p ∈ G₃.P, p ^ (G₃.f p - G₃.g p).natAbs) * (j_pos * j_neg * J_neg) ^ 2 =
          d_pos * e_pos * d_neg * D_neg * e_neg * E_neg := by
        have hneL : (∏ p ∈ G₃.P, p ^ (G₃.f p - G₃.g p).natAbs) * (j_pos * j_neg * J_neg) ^ 2 ≠ 0 :=
          mul_ne_zero (prod_pos fun p hp => pow_pos (G₃.P_prime p hp).pos _).ne' (by positivity)
        have hneR : d_pos * e_pos * d_neg * D_neg * e_neg * E_neg ≠ 0 := by positivity
        refine Nat.eq_of_factorization_eq hneL hneR fun p => ?_
        have hP3_ne : (∏ q ∈ G₃.P, q ^ (G₃.f q - G₃.g q).natAbs) ≠ 0 :=
          (prod_pos fun q hq => pow_pos (G₃.P_prime q hq).pos _).ne'
        have hd_pos0 : d_pos ≠ 0 := by omega
        have hd_neg0 : d_neg ≠ 0 := by omega
        have he_pos0 : e_pos ≠ 0 := by omega
        have he_neg0 : e_neg ≠ 0 := by omega
        have hD_neg0 : D_neg ≠ 0 := by omega
        have hE_neg0 : E_neg ≠ 0 := by omega
        have hj_pos0 : j_pos ≠ 0 := by omega
        have hj_neg0 : j_neg ≠ 0 := by omega
        have hJ_neg0 : J_neg ≠ 0 := by omega
        rw [Nat.factorization_mul hP3_ne (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hj_pos0 hj_neg0) hJ_neg0)),
            Nat.factorization_pow,
            Nat.factorization_mul (mul_ne_zero hj_pos0 hj_neg0) hJ_neg0,
            Nat.factorization_mul hj_pos0 hj_neg0,
            Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_pos0 he_pos0) hd_neg0) hD_neg0) he_neg0) hE_neg0,
            Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_pos0 he_pos0) hd_neg0) hD_neg0) he_neg0,
            Nat.factorization_mul (mul_ne_zero (mul_ne_zero hd_pos0 he_pos0) hd_neg0) hD_neg0,
            Nat.factorization_mul (mul_ne_zero hd_pos0 he_pos0) hd_neg0,
            Nat.factorization_mul hd_pos0 he_pos0]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, j_pos, j_neg, J_neg,
          gcd_factorization_eq_min hd_pos0 he_pos0, gcd_factorization_eq_min hd_neg0 he_neg0,
          gcd_factorization_eq_min hD_neg0 hE_neg0, d_pos, e_pos, d_neg, e_neg, D_neg, E_neg,
          hpf_prod_pow G₃.P G₃.P_prime, hpf_prod_pow G₂.P G₂.P_prime,
          hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1)]
        have hsub23 := hG₃_ne.1.2.1
        by_cases hp2 : p ∈ G₂.P
        · have hp3 : p ∈ G₃.P := hsub23 hp2
          have hpnot : p ∉ G₃.P \ G₂.P := fun h => (mem_sdiff.mp h).2 hp2
          simp only [if_pos hp3, if_pos hp2, if_neg hpnot, min_self, add_zero]
          have hf := intPosPart_sub_intNegPart (G₃.f p)
          have hg := intPosPart_sub_intNegPart (G₃.g p)
          have hfp_0 : intPosPart (G₃.f p) = 0 ∨ intNegPart (G₃.f p) = 0 := by
            rcases le_total 0 (G₃.f p) with h | h
            · right; exact intNegPart_eq_zero_of_nonneg h
            · left; exact intPosPart_eq_zero_of_nonpos h
          have hgp_0 : intPosPart (G₃.g p) = 0 ∨ intNegPart (G₃.g p) = 0 := by
            rcases le_total 0 (G₃.g p) with h | h
            · right; exact intNegPart_eq_zero_of_nonneg h
            · left; exact intPosPart_eq_zero_of_nonpos h
          omega
        · by_cases hp3 : p ∈ G₃.P
          · have hps : p ∈ G₃.P \ G₂.P := mem_sdiff.mpr ⟨hp3, hp2⟩
            simp only [if_pos hp3, if_neg hp2, if_pos hps, min_self, zero_add, add_zero]
            have hfg := hG₃_fg p hps
            have hf := intNegPart_eq_of_nonpos hfg.1
            have hg := intNegPart_eq_of_nonpos hfg.2
            omega
          · have hpnot : p ∉ G₃.P \ G₂.P := fun h => hp3 (mem_sdiff.mp h).1
            simp only [if_neg hp3, if_neg hp2, if_neg hpnot]; simp
      have hreal := congrArg (fun n : ℕ => (n : ℝ)) hnat_eq
      push_cast at hreal
      rw [eq_div_iff (by positivity)]
      exact hreal
    -- Define `A±(v), B±(w), a'(v), q'(v), b'(w), r'(w)`
    let A_pos : ℚ → ℕ := fun v => ∏ p ∈ G₃.R.filter (fun p => padicValRatInt p v = kp p + 1), p
    let A_neg : ℚ → ℕ := fun v => ∏ p ∈ G₃.R.filter (fun p => padicValRatInt p v = kp p - 1), p
    let B_pos : ℚ → ℕ := fun w => ∏ p ∈ G₃.R.filter (fun p => padicValRatInt p w = kp p + 1), p
    let B_neg : ℚ → ℕ := fun w => ∏ p ∈ G₃.R.filter (fun p => padicValRatInt p w = kp p - 1), p
    let a' : ℚ → ℕ := fun v => v.num.natAbs / (d_pos * (N * A_pos v / A_neg v))
    let q' : ℚ → ℕ := fun v => v.den / (d_neg * D_neg)
    let b' : ℚ → ℕ := fun w => w.num.natAbs / (e_pos * (N * B_pos w / B_neg w))
    let r' : ℚ → ℕ := fun w => w.den / (e_neg * E_neg)
    -- Factorization & bracket identity for every edge `(v, w) ∈ G₃.G.E`!
    have hedge_facts : ∀ e ∈ G₃.G.E,
        let v := e.1; let w := e.2
        A_pos v * A_neg v ∣ N_star ∧ B_pos w * B_neg w ∣ N_star ∧
        (A_pos v * A_neg v).Coprime (B_pos w * B_neg w) ∧
        v.num.natAbs = d_pos * (N * A_pos v / A_neg v) * a' v ∧
        v.den = d_neg * D_neg * q' v ∧
        w.num.natAbs = e_pos * (N * B_pos w / B_neg w) * b' w ∧
        w.den = e_neg * E_neg * r' w ∧
        (a' v * q' v).Coprime N ∧ (b' w * r' w).Coprime N ∧
        (a' v).Coprime J_neg ∧ (b' w).Coprime J_neg ∧
        bracket (v : ℝ) (w : ℝ) =
          ((d_neg : ℝ) * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg * N) *
            ((q' v : ℝ) * A_neg v * ((r' w : ℝ) * B_neg w)) ∧
        Real.exp (4 * z) ≤ K_rem * Real.exp (4 * (U : ℝ)) *
          (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v)) *
          (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w)) := by
      intro e he
      set v := e.1; set w := e.2
      have hv3 : v ∈ G₃.G.V := (mem_product.mp (G₃.G.E_sub he)).1
      have hw3 : w ∈ G₃.G.W := (mem_product.mp (G₃.G.E_sub he)).2
      have hv_pos : 0 < v := G₃.V_pos v hv3
      have hw_pos : 0 < w := G₃.W_pos w hw3
      have ha_pos : 0 < v.num.natAbs := rat_num_pos_of_pos hv_pos
      have hb_pos : 0 < w.num.natAbs := rat_num_pos_of_pos hw_pos
      have hAp_pos : 1 ≤ A_pos v := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
      have hAn_pos : 1 ≤ A_neg v := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
      have hBp_pos : 1 ≤ B_pos w := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
      have hBn_pos : 1 ≤ B_neg w := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
      -- Mutual disjointness of the 4 prime sets inside `G₃.R` from `hkp_edge`:
      have hdisj_A : Disjoint (G₃.R.filter (fun p => padicValRatInt p v = kp p + 1))
          (G₃.R.filter (fun p => padicValRatInt p v = kp p - 1)) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
      have hdisj_B : Disjoint (G₃.R.filter (fun p => padicValRatInt p w = kp p + 1))
          (G₃.R.filter (fun p => padicValRatInt p w = kp p - 1)) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
      have hApAn_dvd : A_pos v * A_neg v ∣ N_star := by
        dsimp only [A_pos, A_neg, N_star]
        rw [← prod_union hdisj_A]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (union_subset (filter_subset _ _) (filter_subset _ _))
      have hBpBn_dvd : B_pos w * B_neg w ∣ N_star := by
        dsimp only [B_pos, B_neg, N_star]
        rw [← prod_union hdisj_B]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (union_subset (filter_subset _ _) (filter_subset _ _))
      have hAB_cop : (A_pos v * A_neg v).Coprime (B_pos w * B_neg w) := by
        refine Nat.coprime_of_dvd fun p hpp hpA hpB => ?_
        have hpA' : p ∈ G₃.R.filter (fun q => padicValRatInt q v = kp q + 1) ∪
            G₃.R.filter (fun q => padicValRatInt q v = kp q - 1) := by
          dsimp only [A_pos, A_neg] at hpA
          rw [← prod_union hdisj_A] at hpA
          obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff (g := id)).mp hpA
          have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hpp (GCDGraph.mem_R_iff.mp
            ((union_subset (filter_subset _ _) (filter_subset _ _)) hq)).1).mp hpq
          exact hqp ▸ hq
        have hpB' : p ∈ G₃.R.filter (fun q => padicValRatInt q w = kp q + 1) ∪
            G₃.R.filter (fun q => padicValRatInt q w = kp q - 1) := by
          dsimp only [B_pos, B_neg] at hpB
          rw [← prod_union hdisj_B] at hpB
          obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff (g := id)).mp hpB
          have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hpp (GCDGraph.mem_R_iff.mp
            ((union_subset (filter_subset _ _) (filter_subset _ _)) hq)).1).mp hpq
          exact hqp ▸ hq
        have hpR : p ∈ G₃.R := (union_subset (filter_subset _ _) (filter_subset _ _)) hpA'
        have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
            ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
        rcases mem_union.mp hpA' with hA | hA <;> rcases mem_union.mp hpB' with hB | hB <;>
          simp only [mem_filter] at hA hB <;> omega
      -- Exact valuations on `G₃.R`: `v.num.natAbs.factorization p = (N * A_pos v / A_neg v).factorization p` and `v.den.factorization p = 0`!
      have hAn_dvd_N : A_neg v ∣ N := (dvd_mul_left _ _).trans (hApAn_dvd.trans hN_star_dvd)
      have hBn_dvd_N : B_neg w ∣ N := (dvd_mul_left _ _).trans (hBpBn_dvd.trans hN_star_dvd)
      have hNA_fac : ∀ p : ℕ, (N * A_pos v / A_neg v).factorization p =
          if p ∈ G₃.R then intPosPart (padicValRatInt p v) else 0 := fun p => by
        rw [← Nat.div_mul_right_comm hAn_dvd_N, Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (by omega) hAn_dvd_N) (by omega)).ne' (by omega),
            Finsupp.add_apply, Nat.factorization_div hAn_dvd_N, Finsupp.tsub_apply]
        have hpf_S : ∀ S : Finset ℕ, S ⊆ G₃.R → (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := fun S hS => by
          simpa using hpf_prod_pow S (fun q hq => (GCDGraph.mem_R_iff.mp (hS hq)).1) (fun _ => 1) p
        rw [hpf_prod_pow G₃.R (fun q hq => (GCDGraph.mem_R_iff.mp hq).1) _ p,
            hpf_S _ (filter_subset _ _), hpf_S _ (filter_subset _ _)]
        by_cases hpR : p ∈ G₃.R
        · rw [if_pos hpR, if_pos hpR]
          have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
              ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
          have hkp1 := hkp_pos p hpR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, mem_filter] at h5 ⊢
          have hpos_v : 0 ≤ padicValRatInt p v := by omega
          have hiv := intPosPart_eq_of_nonneg hpos_v
          simp only [hpR, true_and]
          split_ifs <;> omega
        · simp only [mem_filter, hpR, false_and, ↓reduceIte, tsub_zero, add_zero]
      have hNB_fac : ∀ p : ℕ, (N * B_pos w / B_neg w).factorization p =
          if p ∈ G₃.R then intPosPart (padicValRatInt p w) else 0 := fun p => by
        rw [← Nat.div_mul_right_comm hBn_dvd_N, Nat.factorization_mul (Nat.div_pos (Nat.le_of_dvd (by omega) hBn_dvd_N) (by omega)).ne' (by omega),
            Finsupp.add_apply, Nat.factorization_div hBn_dvd_N, Finsupp.tsub_apply]
        have hpf_S : ∀ S : Finset ℕ, S ⊆ G₃.R → (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := fun S hS => by
          simpa using hpf_prod_pow S (fun q hq => (GCDGraph.mem_R_iff.mp (hS hq)).1) (fun _ => 1) p
        rw [hpf_prod_pow G₃.R (fun q hq => (GCDGraph.mem_R_iff.mp hq).1) _ p,
            hpf_S _ (filter_subset _ _), hpf_S _ (filter_subset _ _)]
        by_cases hpR : p ∈ G₃.R
        · rw [if_pos hpR, if_pos hpR]
          have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
              ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
          have hkp1 := hkp_pos p hpR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, mem_filter] at h5 ⊢
          have hpos_w : 0 ≤ padicValRatInt p w := by omega
          have hiw := intPosPart_eq_of_nonneg hpos_w
          simp only [hpR, true_and]
          split_ifs <;> omega
        · simp only [mem_filter, hpR, false_and, ↓reduceIte, tsub_zero, add_zero]
      -- Divisibilities `d_pos * (N*A+/A-) ∣ v.num.natAbs` and `e_pos * (N*B+/B-) ∣ w.num.natAbs`:
      have hNA_pos : 1 ≤ N * A_pos v / A_neg v := by
        rw [← Nat.div_mul_right_comm hAn_dvd_N]; exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hAn_dvd_N) (by omega)) (by omega)
      have hNB_pos : 1 ≤ N * B_pos w / B_neg w := by
        rw [← Nat.div_mul_right_comm hBn_dvd_N]; exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hBn_dvd_N) (by omega)) (by omega)
      have ha_dvd : d_pos * (N * A_pos v / A_neg v) ∣ v.num.natAbs := by
        rw [← Nat.factorization_le_iff_dvd (by positivity) ha_pos.ne']
        intro p
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            hpf_prod_pow G₂.P G₂.P_prime _ p, hNA_fac p]
        by_cases hp2 : p ∈ G₂.P
        · have hpnotR : p ∉ G₃.R := fun h => (GCDGraph.mem_R_iff.mp h).2.1 (hG₃_ne.1.2.1 hp2)
          rw [if_pos hp2, if_neg hpnotR, add_zero]
          exact ((G₃.P_prime p (hG₃_ne.1.2.1 hp2)).pow_dvd_iff_le_factorization ha_pos.ne').mp
            (G₃.num_dvd_V p (hG₃_ne.1.2.1 hp2) v hv3)
        · rw [if_neg hp2, zero_add]
          split_ifs with hpR
          · rw [(padicValRatInt_parts (GCDGraph.mem_R_iff.mp hpR).1 hv_pos).1]
          · exact Nat.zero_le _
      have hb_dvd : e_pos * (N * B_pos w / B_neg w) ∣ w.num.natAbs := by
        rw [← Nat.factorization_le_iff_dvd (by positivity) hb_pos.ne']
        intro p
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            hpf_prod_pow G₂.P G₂.P_prime _ p, hNB_fac p]
        by_cases hp2 : p ∈ G₂.P
        · have hpnotR : p ∉ G₃.R := fun h => (GCDGraph.mem_R_iff.mp h).2.1 (hG₃_ne.1.2.1 hp2)
          rw [if_pos hp2, if_neg hpnotR, add_zero]
          exact ((G₃.P_prime p (hG₃_ne.1.2.1 hp2)).pow_dvd_iff_le_factorization hb_pos.ne').mp
            (G₃.num_dvd_W p (hG₃_ne.1.2.1 hp2) w hw3)
        · rw [if_neg hp2, zero_add]
          split_ifs with hpR
          · rw [(padicValRatInt_parts (GCDGraph.mem_R_iff.mp hpR).1 hw_pos).1]
          · exact Nat.zero_le _
      have ha_eq : v.num.natAbs = d_pos * (N * A_pos v / A_neg v) * a' v := (Nat.mul_div_cancel' ha_dvd).symm
      have hq_eq : v.den = d_neg * D_neg * q' v := (Nat.mul_div_cancel' (hD_neg_dvd_v v hv3)).symm
      have hb_eq : w.num.natAbs = e_pos * (N * B_pos w / B_neg w) * b' w := (Nat.mul_div_cancel' hb_dvd).symm
      have hr_eq : w.den = e_neg * E_neg * r' w := (Nat.mul_div_cancel' (hE_neg_dvd_w w hw3)).symm
      have ha'_pos : 1 ≤ a' v := Nat.div_pos (Nat.le_of_dvd ha_pos ha_dvd) (by positivity)
      have hq'_pos : 1 ≤ q' v := Nat.div_pos (Nat.le_of_dvd v.den_pos (hD_neg_dvd_v v hv3)) (by positivity)
      have hb'_pos : 1 ≤ b' w := Nat.div_pos (Nat.le_of_dvd hb_pos hb_dvd) (by positivity)
      have hr'_pos : 1 ≤ r' w := Nat.div_pos (Nat.le_of_dvd w.den_pos (hE_neg_dvd_w w hw3)) (by positivity)
      -- Coprimality `(a' v * q' v).Coprime N`, `(b' w * r' w).Coprime N`, `(a' v).Coprime J_neg`, `(b' w).Coprime J_neg`:
      have haq_cop_N : (a' v * q' v).Coprime N := by
        refine Nat.coprime_of_dvd fun p hpp hp1 hpN => ?_
        have hpR : p ∈ G₃.R := hN_pf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpN, by omega⟩
        rcases hpp.dvd_mul.mp hp1 with ha' | hq'
        · have hfac := congrArg (fun n => n.factorization p) ha_eq
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega),
              Finsupp.add_apply, Finsupp.add_apply, hNA_fac p, if_pos hpR,
              (padicValRatInt_parts hpp hv_pos).1] at hfac
          have h1 : 1 ≤ (a' v).factorization p := (hpp.dvd_iff_one_le_factorization (by omega)).mp ha'
          omega
        · have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
              ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
          have hkp1 := hkp_pos p hpR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
          have hpos_v : 0 ≤ padicValRatInt p v := by omega
          have h0 : v.den.factorization p = 0 := by rw [(padicValRatInt_parts hpp hv_pos).2, intNegPart_eq_zero_of_nonneg hpos_v]
          have h1 : 1 ≤ v.den.factorization p := (hpp.dvd_iff_one_le_factorization v.den_pos.ne').mp (hq'.trans (Nat.div_dvd_of_dvd (hD_neg_dvd_v v hv3)))
          omega
      have hbr_cop_N : (b' w * r' w).Coprime N := by
        refine Nat.coprime_of_dvd fun p hpp hp1 hpN => ?_
        have hpR : p ∈ G₃.R := hN_pf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpN, by omega⟩
        rcases hpp.dvd_mul.mp hp1 with hb' | hr'
        · have hfac := congrArg (fun n => n.factorization p) hb_eq
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega),
              Finsupp.add_apply, Finsupp.add_apply, hNB_fac p, if_pos hpR,
              (padicValRatInt_parts hpp hw_pos).1] at hfac
          have h1 : 1 ≤ (b' w).factorization p := (hpp.dvd_iff_one_le_factorization (by omega)).mp hb'
          omega
        · have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
              ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
          have hkp1 := hkp_pos p hpR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
          have hpos_w : 0 ≤ padicValRatInt p w := by omega
          have h0 : w.den.factorization p = 0 := by rw [(padicValRatInt_parts hpp hw_pos).2, intNegPart_eq_zero_of_nonneg hpos_w]
          have h1 : 1 ≤ w.den.factorization p := (hpp.dvd_iff_one_le_factorization w.den_pos.ne').mp (hr'.trans (Nat.div_dvd_of_dvd (hE_neg_dvd_w w hw3)))
          omega
      have ha'_cop_J : (a' v).Coprime J_neg := by
        refine Nat.coprime_of_dvd fun p hpp hp1 hpJ => ?_
        have hp_num : p ∣ v.num.natAbs := hp1.trans (Nat.div_dvd_of_dvd ha_dvd)
        have hp_den : p ∣ v.den := (hpJ.trans (Nat.gcd_dvd_left D_neg E_neg)).trans ((dvd_mul_left _ _).trans (hD_neg_dvd_v v hv3))
        exact hpp.not_dvd_one (Nat.dvd_gcd hp_num hp_den |>.trans (by rw [v.reduced.gcd_eq_one]))
      have hb'_cop_J : (b' w).Coprime J_neg := by
        refine Nat.coprime_of_dvd fun p hpp hp1 hpJ => ?_
        have hp_num : p ∣ w.num.natAbs := hp1.trans (Nat.div_dvd_of_dvd hb_dvd)
        have hp_den : p ∣ w.den := (hpJ.trans (Nat.gcd_dvd_right D_neg E_neg)).trans ((dvd_mul_left _ _).trans (hE_neg_dvd_w w hw3))
        exact hpp.not_dvd_one (Nat.dvd_gcd hp_num hp_den |>.trans (by rw [w.reduced.gcd_eq_one]))
      -- Exact GCDs: `gcd(a, b) = j+ * (N / (A- * B-))` and `gcd(q, r) = j- * J-`:
      have hAnBn_dvd_N : A_neg v * B_neg w ∣ N := by
        have hcop_AnBn : (A_neg v).Coprime (B_neg w) :=
          (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hAB_cop).2).2
        exact hcop_AnBn.mul_dvd_of_dvd_of_dvd hAn_dvd_N hBn_dvd_N
      have hgcd_ab : Nat.gcd v.num.natAbs w.num.natAbs = j_pos * (N / (A_neg v * B_neg w)) := by
        have hne1 : Nat.gcd v.num.natAbs w.num.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha_pos).ne'
        have hne2 : j_pos * (N / (A_neg v * B_neg w)) ≠ 0 :=
          mul_ne_zero (by omega) (Nat.div_pos (Nat.le_of_dvd (by omega) hAnBn_dvd_N) (by positivity)).ne'
        refine Nat.eq_of_factorization_eq hne1 hne2 fun p => ?_
        rw [Nat.factorization_mul (by omega) (Nat.div_pos (Nat.le_of_dvd (by omega) hAnBn_dvd_N) (by positivity)).ne',
            Finsupp.add_apply]
        dsimp only [j_pos]
        rw [gcd_factorization_eq_min (by omega : d_pos ≠ 0) (by omega : e_pos ≠ 0),
            Nat.factorization_div hAnBn_dvd_N, Finsupp.tsub_apply,
            Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        dsimp only [d_pos, e_pos, N]
        rw [hpf_prod_pow G₂.P G₂.P_prime _ p, hpf_prod_pow G₂.P G₂.P_prime _ p,
            hpf_prod_pow G₃.R (fun q hq => (GCDGraph.mem_R_iff.mp hq).1) _ p]
        by_cases hpP : p ∈ G₃.P
        · have hpnotR : p ∉ G₃.R := fun h => (GCDGraph.mem_R_iff.mp h).2.1 hpP
          rw [G₃.gcd_num_exact p hpP e he, if_neg hpnotR, Nat.zero_sub, add_zero]
          by_cases hp2 : p ∈ G₂.P
          · simp only [if_pos hp2]
          · simp only [if_neg hp2, min_self]
            have hfg := hG₃_fg p (mem_sdiff.mpr ⟨hpP, hp2⟩)
            rw [intPosPart_eq_zero_of_nonpos hfg.1, intPosPart_eq_zero_of_nonpos hfg.2, min_self]
        · have hpnot2 : p ∉ G₂.P := fun h => hpP (hG₃_ne.1.2.1 h)
          simp only [if_neg hpnot2, min_self, zero_add]
          by_cases hpR : p ∈ G₃.R
          · rw [if_pos hpR]
            have hpp := (GCDGraph.mem_R_iff.mp hpR).1
            rw [gcd_factorization_eq_min ha_pos.ne' hb_pos.ne',
                (padicValRatInt_parts hpp hv_pos).1, (padicValRatInt_parts hpp hw_pos).1]
            have hpf_S : ∀ S : Finset ℕ, S ⊆ G₃.R → (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := fun S hS => by
              simpa using hpf_prod_pow S (fun q hq => (GCDGraph.mem_R_iff.mp (hS hq)).1) (fun _ => 1) p
            rw [hpf_S _ (filter_subset _ _), hpf_S _ (filter_subset _ _)]
            have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
                ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
            have hkp1 := hkp_pos p hpR
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, mem_filter] at h5 ⊢
            have hiv := intPosPart_eq_of_nonneg (by omega : 0 ≤ padicValRatInt p v)
            have hiw := intPosPart_eq_of_nonneg (by omega : 0 ≤ padicValRatInt p w)
            simp only [hpR, true_and]
            split_ifs <;> omega
          · rw [if_neg hpR, Nat.zero_sub]
            by_contra hne0
            have h1 : 1 ≤ (Nat.gcd v.num.natAbs w.num.natAbs).factorization p := by omega
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (by omega))
            have hdvd : p ∣ Nat.gcd v.num.natAbs w.num.natAbs := (hpp.dvd_iff_one_le_factorization hne1).mpr h1
            exact hpR (GCDGraph.mem_R_iff.mpr ⟨hpp, hpP, e, he, hdvd.trans (dvd_mul_right _ _)⟩)
      have hgcd_qr : Nat.gcd v.den w.den = j_neg * J_neg := by
        have hne1 : Nat.gcd v.den w.den ≠ 0 := (Nat.gcd_pos_of_pos_left _ v.den_pos).ne'
        refine Nat.eq_of_factorization_eq hne1 (by positivity) fun p => ?_
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        dsimp only [j_neg, J_neg]
        rw [gcd_factorization_eq_min (by omega : d_neg ≠ 0) (by omega : e_neg ≠ 0),
            gcd_factorization_eq_min (by omega : D_neg ≠ 0) (by omega : E_neg ≠ 0)]
        dsimp only [d_neg, e_neg, D_neg, E_neg]
        rw [hpf_prod_pow G₂.P G₂.P_prime _ p, hpf_prod_pow G₂.P G₂.P_prime _ p,
            hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p,
            hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p]
        by_cases hpP : p ∈ G₃.P
        · rw [G₃.gcd_den_exact p hpP e he]
          by_cases hp2 : p ∈ G₂.P
          · simp only [if_pos hp2, if_neg (fun h => (mem_sdiff.mp h).2 hp2), min_self, add_zero]
          · simp only [if_neg hp2, min_self, zero_add, if_pos (mem_sdiff.mpr ⟨hpP, hp2⟩)]
        · simp only [if_neg (fun h => hpP (hG₃_ne.1.2.1 h)), if_neg (fun h => hpP (mem_sdiff.mp h).1), min_self, zero_add]
          by_contra hne0
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (by omega))
          have hdvd : p ∣ Nat.gcd v.den w.den := (hpp.dvd_iff_one_le_factorization hne1).mpr (by omega)
          have hpR : p ∈ G₃.R := GCDGraph.mem_R_iff.mpr ⟨hpp, hpP, e, he, hdvd.trans (dvd_mul_left _ _)⟩
          have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
              ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
          have hkp1 := hkp_pos p hpR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
          have h0 : v.den.factorization p = 0 := by
            rw [(padicValRatInt_parts hpp hv_pos).2, intNegPart_eq_zero_of_nonneg (by omega)]
          have h1 : 1 ≤ v.den.factorization p := (hpp.dvd_iff_one_le_factorization v.den_pos.ne').mp (hdvd.trans (Nat.gcd_dvd_left _ _))
          omega
      -- Bracket identity: `[v, w] = q * r / (gcd(a, b) * gcd(q, r))` (Lemma 2.5 = `bracket_of_rats`!)
      have hbr_eq : bracket (v : ℝ) (w : ℝ) =
          ((d_neg : ℝ) * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg * N) *
            ((q' v : ℝ) * A_neg v * ((r' w : ℝ) * B_neg w)) := by
        rw [bracket_of_rats hv_pos hw_pos, hgcd_ab, hgcd_qr, hq_eq, hr_eq]
        have hN_div : ((N / (A_neg v * B_neg w) : ℕ) : ℝ) = (N : ℝ) / ((A_neg v : ℝ) * (B_neg w : ℝ)) := by
          have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mul_div_cancel' hAnBn_dvd_N)
          push_cast at h; rw [eq_div_iff (by positivity)]; linarith
        push_cast; rw [hN_div]
        field_simp [show (j_pos : ℝ) ≠ 0 by positivity, show (j_neg : ℝ) ≠ 0 by positivity,
          show (J_neg : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity,
          show (A_neg v : ℝ) ≠ 0 by positivity, show (B_neg w : ℝ) ≠ 0 by positivity]
      -- `eq:remove L`: `exp(4z) ≤ K_rem * exp(4U) * h(A+)h(A-)h(a')h(q') * h(B+)h(B-)h(b')h(r')`
      have hrem_L : Real.exp (4 * z) ≤ K_rem * Real.exp (4 * (U : ℝ)) *
          (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v)) *
          (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w)) := by
        by_cases hz_le : z ≤ P.C₆
        · have hge1 : 1 ≤ hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v) *
              (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w)) := by
            have h1 := hFn_ge_one (z := z) (by linarith) (by omega : A_pos v ≠ 0)
            have h2 := hFn_ge_one (z := z) (by linarith) (by omega : A_neg v ≠ 0)
            have h3 := hFn_ge_one (z := z) (by linarith) (by omega : a' v ≠ 0)
            have h4 := hFn_ge_one (z := z) (by linarith) (by omega : q' v ≠ 0)
            have h5 := hFn_ge_one (z := z) (by linarith) (by omega : B_pos w ≠ 0)
            have h6 := hFn_ge_one (z := z) (by linarith) (by omega : B_neg w ≠ 0)
            have h7 := hFn_ge_one (z := z) (by linarith) (by omega : b' w ≠ 0)
            have h8 := hFn_ge_one (z := z) (by linarith) (by omega : r' w ≠ 0)
            exact one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3 |> fun h => one_le_mul_of_one_le_of_one_le h h4)
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h5 h6) h7 |> fun h => one_le_mul_of_one_le_of_one_le h h8)
          have hK_ge : Real.exp (4 * z) ≤ K_rem * Real.exp (4 * (U : ℝ)) := by
            simp only [K_rem, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hC₈_nn : 0 ≤ P.C₈ := by unfold GCDParams.C₈; have := P.hM; have := P.C₂_ge; positivity
            have hU_nn : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U
            linarith
          calc Real.exp (4 * z) ≤ K_rem * Real.exp (4 * (U : ℝ)) * 1 := by linarith
            _ ≤ K_rem * Real.exp (4 * (U : ℝ)) *
                (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v) *
                  (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w))) :=
              mul_le_mul_of_nonneg_left hge1 (by positivity)
            _ = _ := by ring
        · push Not at hz_le
          -- `z > C₆`: prove `1 < LRat (v/w) z ≤ U/z + 2*C₈/z + ∑_{n ∈ {A+, A-, a', q', B+, B-, b', r'}} ∑_{p ∣ n, p > z} 1/p`!
          have hL_gt1 : 1 < LRat (v / w) z := (hE_prop e (hG₃_subG.2.2.2 he)).2.2
          have hL_split : LRat (v / w) z ≤
              (U : ℝ) / z + 2 * P.C₈ / z +
              (∑ p ∈ (A_pos v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (A_neg v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (a' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (q' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (B_pos w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (B_neg w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (b' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (r' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p) := by
            set S_all := (ratPrimeFactors (v / w)).filter (fun p : ℕ => z < (p : ℝ))
            set S_P2 := S_all.filter (fun p => p ∈ G₂.P)
            set S_P32 := S_all.filter (fun p => p ∈ G₃.P \ G₂.P)
            set S_rest := S_all.filter (fun p => p ∉ G₃.P)
            have hcov_S : S_all ⊆ S_P2 ∪ (S_P32 ∪ S_rest) := fun p hp => by
              by_cases h3 : p ∈ G₃.P
              · by_cases h2 : p ∈ G₂.P
                · exact mem_union_left _ (mem_filter.mpr ⟨hp, h2⟩)
                · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨h3, h2⟩⟩))
              · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, h3⟩))
            -- Bound 1: `S_P2` has card `≤ U` and every `p ∈ S_P2` has `1/p ≤ 1/z`
            have hS_P2 : ∑ p ∈ S_P2, (1 : ℝ) / p ≤ (U : ℝ) / z := by
              have hsubU : S_P2 ⊆ G₁.P.filter (fun p : ℕ => P.C₆ < (p : ℝ) ∧ G₁.f p ≠ G₁.g p) := fun p hp => by
                have hpS := (mem_filter.mp hp).1
                have hp2 := (mem_filter.mp hp).2
                have hpp := ((mem_ratPrimeFactors_iff (div_pos hv_pos hw_pos)).mp (mem_filter.mp hpS).1).1
                have hpz := (mem_filter.mp hpS).2
                have hne_val : padicValRatInt p v ≠ padicValRatInt p w := by
                  have hne0 := ((mem_ratPrimeFactors_iff (div_pos hv_pos hw_pos)).mp (mem_filter.mp hpS).1).2
                  rw [padicValRatInt_div hv_pos hw_pos] at hne0; omega
                have h1 := hG₂_exact p hp2
                rw [h1.1 v (hG₃_ne.1.1.2.1 hv3), h1.2 w (hG₃_ne.1.1.2.2.1 hw3)] at hne_val
                rw [hG₂_f, hG₂_g] at hne_val
                exact mem_filter.mpr ⟨hG₂_P ▸ hp2, hz_le.trans hpz, hne_val⟩
              calc ∑ p ∈ S_P2, (1 : ℝ) / p ≤ ∑ _p ∈ S_P2, (1 : ℝ) / z :=
                    sum_le_sum fun p hp => one_div_le_one_div_of_le (by linarith) (mem_filter.mp (mem_filter.mp hp).1).2.le
                _ = (S_P2.card : ℝ) / z := by simp [div_eq_mul_inv]
                _ ≤ (U : ℝ) / z := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsubU)) (by linarith)
            -- Bound 2: `S_P32 ⊆ G₁.R.filter (fun p => p ∈ ratPrimeFactors (v/w))` → bounded by `hG₂_a`!
            have hS_P32 : ∑ p ∈ S_P32, (1 : ℝ) / p ≤ 2 * P.C₈ / z := by
              have hsubR1 : S_P32 ⊆ G₁.R.filter (fun p => p ∈ ratPrimeFactors (v / w)) := fun p hp =>
                mem_filter.mpr ⟨GCDGraph.R_subset_of_subgraph hG₂_ex.1 (hG₃_Psub (mem_filter.mp hp).2),
                  (mem_filter.mp (mem_filter.mp hp).1).1⟩
              have h1 : ∑ p ∈ S_P32, (1 : ℝ) / p ≤
                  ∑ p ∈ G₁.R.filter (fun p => p ∈ ratPrimeFactors (v / w)), a_fn p := by
                calc ∑ p ∈ S_P32, (1 : ℝ) / p
                    = ∑ p ∈ S_P32, a_fn p := sum_congr rfl fun p hp => by
                        dsimp [a_fn]; rw [if_pos (mem_filter.mp (mem_filter.mp hp).1).2]
                  _ ≤ ∑ p ∈ G₁.R.filter (fun p => p ∈ ratPrimeFactors (v / w)), a_fn p :=
                      sum_le_sum_of_subset_of_nonneg hsubR1 fun p _ _ => by dsimp [a_fn]; split_ifs <;> positivity
              have h2 := hG₂_a e (hG₃_ne.1.1.2.2.2 he)
              -- Bound `∑_{p ∈ G₁.R} a_fn p / p ≤ ∑_{p > z} 1 / p^2 ≤ 2 / z`
              have h3 : ∑ p ∈ G₁.R, a_fn p / p ≤ 2 / z := by
                set M := ⌊z⌋₊
                have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hz)
                have hM_ge : z / 2 ≤ (M : ℝ) := by
                  have hlt := Nat.lt_floor_add_one z
                  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
                  linarith
                set K := G₁.R.sup id
                have hsubK : G₁.R.filter (fun p : ℕ => z < (p : ℝ)) ⊆ Icc (M + 1) K := fun p hp => by
                  rw [mem_filter] at hp
                  exact mem_Icc.mpr ⟨by have := (Nat.floor_lt (by linarith)).mpr hp.2; omega, le_sup (f := id) hp.1⟩
                have htel : ∑ n ∈ Icc (M + 1) K, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
                  rcases lt_or_ge K (M + 1) with hlt | hge
                  · rw [Icc_eq_empty_of_lt hlt, sum_empty]; positivity
                  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
                    rw [hk]
                    have hsum_t : ∀ j : ℕ, ∑ n ∈ Icc (M + 1) (j + (M + 1)), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
                        1 / (M : ℝ) - 1 / ((j + (M + 1) : ℕ) : ℝ) := fun j => by
                      induction j with
                      | zero => simp
                      | succ j ih =>
                        rw [show j + 1 + (M + 1) = (j + (M + 1)) + 1 by omega,
                            sum_Icc_succ_top (by omega : M + 1 ≤ j + (M + 1) + 1), ih]
                        have : (((j + (M + 1) + 1 : ℕ) : ℝ) - 1) = ((j + (M + 1) : ℕ) : ℝ) := by push_cast; ring
                        rw [this]; ring
                    calc ∑ n ∈ Icc (M + 1) (k + (M + 1)), (1 : ℝ) / (n : ℝ) ^ 2
                        ≤ ∑ n ∈ Icc (M + 1) (k + (M + 1)), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := sum_le_sum fun n hn => by
                            have hn2 : (2 : ℝ) ≤ n := by have := (mem_Icc.mp hn).1; exact_mod_cast (by omega : 2 ≤ n)
                            rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
                            nlinarith
                      _ = 1 / (M : ℝ) - 1 / ((k + (M + 1) : ℕ) : ℝ) := hsum_t k
                      _ ≤ 1 / (M : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((k + (M + 1) : ℕ) : ℝ) by positivity]
                calc ∑ p ∈ G₁.R, a_fn p / p
                    = ∑ p ∈ G₁.R.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2 := by
                      rw [sum_filter]; refine sum_congr rfl fun p _ => ?_
                      dsimp [a_fn]; split_ifs <;> ring
                  _ ≤ ∑ n ∈ Icc (M + 1) K, (1 : ℝ) / (n : ℝ) ^ 2 :=
                      sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity
                  _ ≤ 1 / (M : ℝ) := htel
                  _ ≤ 2 / z := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
              have hC₈_nn : 0 ≤ P.C₈ := by simp only [GCDParams.C₈]; have := P.hM; have := P.C₂_ge; positivity
              calc ∑ p ∈ S_P32, (1 : ℝ) / p ≤ P.C₈ * ∑ p ∈ G₁.R, a_fn p / p := h1.trans h2
                _ ≤ P.C₈ * (2 / z) := mul_le_mul_of_nonneg_left h3 hC₈_nn
                _ = 2 * P.C₈ / z := by ring
            -- Bound 3: Every `p ∈ S_rest` (`p ∉ G₃.P`) divides one of `A+, A-, a', q', B+, B-, b', r'`!
            have hsub_rest : S_rest ⊆
                (A_pos v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (A_neg v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (a' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (q' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (B_pos w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (B_neg w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (b' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) ∪
                (r' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)) := by
              intro p hp
              have hpS := (mem_filter.mp hp).1
              have hp_notP := (mem_filter.mp hp).2
              have hpp := ((mem_ratPrimeFactors_iff (div_pos hv_pos hw_pos)).mp (mem_filter.mp hpS).1).1
              have hne0 := ((mem_ratPrimeFactors_iff (div_pos hv_pos hw_pos)).mp (mem_filter.mp hpS).1).2
              have hpz := (mem_filter.mp hpS).2
              rw [padicValRatInt_div hv_pos hw_pos] at hne0
              by_cases hpR : p ∈ G₃.R
              · have h5 : (padicValRatInt p v - kp p, padicValRatInt p w - kp p) ∈
                    ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := hkp_edge p hpR e he
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
                have hmem_pf : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → p ∈ S → p ∈ (∏ q ∈ S, q).primeFactors := fun S hS hpS' =>
                  Nat.mem_primeFactors.mpr ⟨hpp, dvd_prod_of_mem _ hpS', (prod_pos fun q hq => (hS q hq).pos).ne'⟩
                rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · -- `e_p v = kp - 1`: `p ∣ A_neg v`
                  have : p ∈ (A_neg v).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                    mem_filter.mpr ⟨hmem_pf _ (fun q hq => (GCDGraph.mem_R_iff.mp (mem_filter.mp hq).1).1)
                      (mem_filter.mpr ⟨hpR, by omega⟩), hpz⟩
                  simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))
                · -- `e_p w = kp - 1`: `p ∣ B_neg w`
                  have : p ∈ (B_neg w).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                    mem_filter.mpr ⟨hmem_pf _ (fun q hq => (GCDGraph.mem_R_iff.mp (mem_filter.mp hq).1).1)
                      (mem_filter.mpr ⟨hpR, by omega⟩), hpz⟩
                  simp only [mem_union]; exact Or.inl (Or.inl (Or.inr this))
                · omega
                · -- `e_p w = kp + 1`: `p ∣ B_pos w`
                  have : p ∈ (B_pos w).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                    mem_filter.mpr ⟨hmem_pf _ (fun q hq => (GCDGraph.mem_R_iff.mp (mem_filter.mp hq).1).1)
                      (mem_filter.mpr ⟨hpR, by omega⟩), hpz⟩
                  simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr this)))
                · -- `e_p v = kp + 1`: `p ∣ A_pos v`
                  have : p ∈ (A_pos v).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                    mem_filter.mpr ⟨hmem_pf _ (fun q hq => (GCDGraph.mem_R_iff.mp (mem_filter.mp hq).1).1)
                      (mem_filter.mpr ⟨hpR, by omega⟩), hpz⟩
                  simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl this))))))
              · -- `p ∉ G₃.P ∪ G₃.R`: `p ∤ d+, e+, d-, D-, e-, E-, N`, so `p ∣ a' v * q' v * b' w * r' w`!
                have hnot2 : p ∉ G₂.P := fun h => hp_notP (hG₃_ne.1.2.1 h)
                have hnot32 : p ∉ G₃.P \ G₂.P := fun h => hp_notP (mem_sdiff.mp h).1
                have hnz : padicValRatInt p v ≠ 0 ∨ padicValRatInt p w ≠ 0 := by omega
                rcases hnz with hv0 | hw0
                · rcases lt_or_gt_of_ne hv0 with hvneg | hvpos
                  · have hpd : p ∣ v.den := (padicValRatInt_neg_iff hpp).mp hvneg
                    rw [hq_eq] at hpd
                    have hndvd : ¬ p ∣ d_neg * D_neg := by
                      intro h
                      have hpos := (hpp.dvd_iff_one_le_factorization (by positivity)).mp h
                      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                          hpf_prod_pow G₂.P G₂.P_prime _ p, hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p,
                          if_neg hnot2, if_neg hnot32] at hpos
                      omega
                    have hpq' : p ∣ q' v := (hpp.dvd_mul.mp hpd).resolve_left hndvd
                    have : p ∈ (q' v).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpq', by omega⟩, hpz⟩
                    simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))
                  · have hpa : p ∣ v.num.natAbs := (padicValRatInt_pos_iff hpp hv_pos).mp hvpos
                    rw [ha_eq] at hpa
                    have hndvd : ¬ p ∣ d_pos * (N * A_pos v / A_neg v) := by
                      intro h
                      have hpos := (hpp.dvd_iff_one_le_factorization (by positivity)).mp h
                      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                          hpf_prod_pow G₂.P G₂.P_prime _ p, hNA_fac p, if_neg hnot2, if_neg hpR] at hpos
                      omega
                    have hpa' : p ∣ a' v := (hpp.dvd_mul.mp hpa).resolve_left hndvd
                    have : p ∈ (a' v).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpa', by omega⟩, hpz⟩
                    simp only [mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this)))))
                · rcases lt_or_gt_of_ne hw0 with hwneg | hwpos
                  · have hpd : p ∣ w.den := (padicValRatInt_neg_iff hpp).mp hwneg
                    rw [hr_eq] at hpd
                    have hndvd : ¬ p ∣ e_neg * E_neg := by
                      intro h
                      have hpos := (hpp.dvd_iff_one_le_factorization (by positivity)).mp h
                      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                          hpf_prod_pow G₂.P G₂.P_prime _ p, hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p,
                          if_neg hnot2, if_neg hnot32] at hpos
                      omega
                    have hpr' : p ∣ r' w := (hpp.dvd_mul.mp hpd).resolve_left hndvd
                    have : p ∈ (r' w).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpr', by omega⟩, hpz⟩
                    simp only [mem_union]; exact Or.inr this
                  · have hpb : p ∣ w.num.natAbs := (padicValRatInt_pos_iff hpp hw_pos).mp hwpos
                    rw [hb_eq] at hpb
                    have hndvd : ¬ p ∣ e_pos * (N * B_pos w / B_neg w) := by
                      intro h
                      have hpos := (hpp.dvd_iff_one_le_factorization (by positivity)).mp h
                      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                          hpf_prod_pow G₂.P G₂.P_prime _ p, hNB_fac p, if_neg hnot2, if_neg hpR] at hpos
                      omega
                    have hpb' : p ∣ b' w := (hpp.dvd_mul.mp hpb).resolve_left hndvd
                    have : p ∈ (b' w).primeFactors.filter (fun q : ℕ => z < (q : ℝ)) :=
                      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpb', by omega⟩, hpz⟩
                    simp only [mem_union]; exact Or.inl (Or.inr this)
            have hnn_f : ∀ p : ℕ, 0 ≤ (1 : ℝ) / p := fun _ => by positivity
            have hu_le : ∀ A B : Finset ℕ, ∑ p ∈ A ∪ B, (1 : ℝ) / p ≤ ∑ p ∈ A, (1 : ℝ) / p + ∑ p ∈ B, (1 : ℝ) / p := fun A B => by
              have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p : ℕ => (1 : ℝ) / p)
              have hnn : 0 ≤ ∑ p ∈ A ∩ B, (1 : ℝ) / p := sum_nonneg fun p _ => hnn_f p
              linarith
            have hS_rest : ∑ p ∈ S_rest, (1 : ℝ) / p ≤
                ∑ p ∈ (A_pos v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (A_neg v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (a' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (q' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (B_pos w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (B_neg w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (b' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
                ∑ p ∈ (r' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p := by
              set T1 := (A_pos v).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T2 := (A_neg v).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T3 := (a' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T4 := (q' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T5 := (B_pos w).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T6 := (B_neg w).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T7 := (b' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              set T8 := (r' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ))
              have h0 := sum_le_sum_of_subset_of_nonneg hsub_rest (f := fun p : ℕ => (1 : ℝ) / p) fun p _ _ => hnn_f p
              linarith [hu_le ((((((T1 ∪ T2) ∪ T3) ∪ T4) ∪ T5) ∪ T6) ∪ T7) T8,
                hu_le (((((T1 ∪ T2) ∪ T3) ∪ T4) ∪ T5) ∪ T6) T7,
                hu_le ((((T1 ∪ T2) ∪ T3) ∪ T4) ∪ T5) T6,
                hu_le (((T1 ∪ T2) ∪ T3) ∪ T4) T5,
                hu_le ((T1 ∪ T2) ∪ T3) T4,
                hu_le (T1 ∪ T2) T3,
                hu_le T1 T2]
            have hS_tot : ∑ p ∈ S_all, (1 : ℝ) / p ≤ ∑ p ∈ S_P2, (1 : ℝ) / p + ∑ p ∈ S_P32, (1 : ℝ) / p + ∑ p ∈ S_rest, (1 : ℝ) / p := by
              calc ∑ p ∈ S_all, (1 : ℝ) / p
                  ≤ ∑ p ∈ S_P2 ∪ (S_P32 ∪ S_rest), (1 : ℝ) / p := sum_le_sum_of_subset_of_nonneg hcov_S fun p _ _ => hnn_f p
                _ ≤ _ := by linarith [hu_le S_P2 (S_P32 ∪ S_rest), hu_le S_P32 S_rest]
            change ∑ p ∈ S_all, (1 : ℝ) / p ≤ _
            linarith
          -- Multiply `1 < LRat (v/w) z ≤ ...` by `4*z` and exponentiate!
          have hmul4z : 4 * z ≤ 4 * (U : ℝ) + 4 * P.C₈ * 2 +
              4 * z * (∑ p ∈ (A_pos v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (A_neg v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (a' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (q' v).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (B_pos w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (B_neg w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (b' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p +
               ∑ p ∈ (r' w).primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / p) := by
            have h1 := mul_le_mul_of_nonneg_left (hL_gt1.le.trans hL_split) (by linarith : (0 : ℝ) ≤ 4 * z)
            have hz0 : z ≠ 0 := by linarith
            have hrew : 4 * z * ((U : ℝ) / z + 2 * P.C₈ / z) = 4 * (U : ℝ) + 4 * P.C₈ * 2 := by field_simp
            linarith
          have hC₆_nn : 0 ≤ 4 * P.C₆ := by linarith [P.C₆_ge_C₂, P.C₂_ge]
          rw [hFn_eq_exp_sum (by omega : A_pos v ≠ 0), hFn_eq_exp_sum (by omega : A_neg v ≠ 0),
              hFn_eq_exp_sum (by omega : a' v ≠ 0), hFn_eq_exp_sum (by omega : q' v ≠ 0),
              hFn_eq_exp_sum (by omega : B_pos w ≠ 0), hFn_eq_exp_sum (by omega : B_neg w ≠ 0),
              hFn_eq_exp_sum (by omega : b' w ≠ 0), hFn_eq_exp_sum (by omega : r' w ≠ 0)]
          simp only [K_rem, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
      exact ⟨hApAn_dvd, hBpBn_dvd, hAB_cop, ha_eq, hq_eq, hb_eq, hr_eq,
        haq_cop_N, hbr_cop_N, ha'_cop_J, hb'_cop_J, hbr_eq, hrem_L⟩
    -- Apply `WBGraph.exists_common_neighbor_right` to `G₃.G` at `w₀` with `θ = P.θ`:
    obtain ⟨G₄, hG₄_sub, hG₄_nt, hG₄_adj, hG₄_nbr, hG₄_tw⟩ :=
      WBGraph.exists_common_neighbor_right P.θ_gt_two hG₃_nt hG₃_max hw₀W3
    have hG₄_eWeight : G₃.G.thetaWeight P.θ ≤ K_G4 * WBGraph.eWeight G₄.μ G₄.E := by
      have hle := WBGraph.thetaWeight_le_eWeight (by linarith [P.θ_gt_two] : 1 ≤ P.θ - 1) G₄
      exact hG₄_tw.trans (mul_le_mul_of_nonneg_left hle (by
        have : 0 < 1 - 1 / P.θ := by simp only [P, params2001]; norm_num
        exact (Real.rpow_pos_of_pos this _).le))
    -- Set `X = q' v₀ * A_neg v₀` and `Y = r' w₀ * B_neg w₀`
    set X : ℝ := (q' v₀ : ℝ) * (A_neg v₀ : ℝ)
    set Y : ℝ := (r' w₀ : ℝ) * (B_neg w₀ : ℝ)
    have hf₀ := hedge_facts (v₀, w₀) hv₀w₀
    have hX_pos : 0 < X := by
      have hq0 : 0 < q' v₀ := by
        have := hf₀.2.2.2.2.1; dsimp only at this; have hp := v₀.den_pos
        by_contra h; have h0 : q' v₀ = 0 := by omega
        rw [h0, mul_zero] at this; omega
      have hA0 : 1 ≤ A_neg v₀ := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
      positivity
    have hY_pos : 0 < Y := by
      have hr0 : 0 < r' w₀ := by
        have := hf₀.2.2.2.2.2.2.1; dsimp only at this; have hp := w₀.den_pos
        by_contra h; have h0 : r' w₀ = 0 := by omega
        rw [h0, mul_zero] at this; omega
      have hB0 : 1 ≤ B_neg w₀ := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
      positivity
    set K_br : ℝ := ((d_neg : ℝ) * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg * N)
    have hKbr_pos : 0 < K_br := by positivity
    have hXY_lo : y < K_br * (X * Y) := by
      have h1 := (hE_prop (v₀, w₀) (hG₃_subG.2.2.2 hv₀w₀)).1
      rwa [hf₀.2.2.2.2.2.2.2.2.2.2.2.1] at h1
    have hXY_hi : K_br * (X * Y) ≤ 2 * y := by
      have h1 := (hE_prop (v₀, w₀) (hG₃_subG.2.2.2 hv₀w₀)).2.1
      rwa [hf₀.2.2.2.2.2.2.2.2.2.2.2.1] at h1
    -- For every `v ∈ G₄.V`: `(q' v : ℝ) * A_neg v ≤ 2 * X`; for every `w ∈ G₄.W`: `(r' w : ℝ) * B_neg w ≤ 4 * Y`!
    have hV4_X : ∀ v ∈ G₄.V, X / 2 < (q' v : ℝ) * (A_neg v : ℝ) ∧ (q' v : ℝ) * (A_neg v : ℝ) < 2 * X := by
      intro v hv
      have he3 : (v, w₀) ∈ G₃.G.E := hG₄_adj v hv
      have hfv := hedge_facts (v, w₀) he3
      have h1 := (hE_prop (v, w₀) (hG₃_subG.2.2.2 he3)).1
      have h2 := (hE_prop (v, w₀) (hG₃_subG.2.2.2 he3)).2.1
      rw [hfv.2.2.2.2.2.2.2.2.2.2.2.1] at h1 h2
      constructor
      · have : K_br * (X * Y) < 2 * (K_br * (((q' v : ℝ) * (A_neg v : ℝ)) * Y)) := by linarith
        nlinarith [mul_pos hKbr_pos hY_pos]
      · have : K_br * (((q' v : ℝ) * (A_neg v : ℝ)) * Y) < 2 * (K_br * (X * Y)) := by linarith
        nlinarith [mul_pos hKbr_pos hY_pos]
    have hW4_Y : ∀ w ∈ G₄.W, (r' w : ℝ) * (B_neg w : ℝ) < 4 * Y := by
      intro w hw
      obtain ⟨v, hv, hvw⟩ := hG₄_nbr w hw
      have he3 : (v, w) ∈ G₃.G.E := hG₄_sub.2.2.2 hvw
      have hfvw := hedge_facts (v, w) he3
      have h2 := (hE_prop (v, w) (hG₃_subG.2.2.2 he3)).2.1
      rw [hfvw.2.2.2.2.2.2.2.2.2.2.2.1] at h2
      have hqv_lo := (hV4_X v hv).1
      have hpos_rB : 0 ≤ (r' w : ℝ) * (B_neg w : ℝ) := by positivity
      have h1 : K_br * ((X / 2) * ((r' w : ℝ) * (B_neg w : ℝ))) ≤ 2 * y := by
        calc K_br * ((X / 2) * ((r' w : ℝ) * (B_neg w : ℝ)))
            ≤ K_br * (((q' v : ℝ) * (A_neg v : ℝ)) * ((r' w : ℝ) * (B_neg w : ℝ))) := by gcongr
          _ ≤ 2 * y := h2
      have h3 : K_br * ((X / 2) * ((r' w : ℝ) * (B_neg w : ℝ))) < 2 * (K_br * (X * Y)) := by linarith
      nlinarith [mul_pos hKbr_pos hX_pos]
    -- Modified weights `μ_V v` and `μ_W w`, and product bound `eWeight G₄.E ≤ ... * S₁ * S₂`!
    let μ_V : ℚ → ℝ := fun v => G.μ v * (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v))
    let μ_W : ℚ → ℝ := fun w => G.μ w * (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w))
    have hG₄_μ_eq : G₄.μ = G.μ := hG₄_sub.1.trans hG₃_subG.1
    have hE4_le_prod : Real.exp (4 * z) * WBGraph.eWeight G₄.μ G₄.E ≤
        K_rem * Real.exp (4 * (U : ℝ)) * ((∑ v ∈ G₄.V, μ_V v) * (∑ w ∈ G₄.W, μ_W w)) := by
      rw [hG₄_μ_eq, WBGraph.eWeight, mul_sum]
      calc ∑ e ∈ G₄.E, Real.exp (4 * z) * (G.μ e.1 * G.μ e.2)
          ≤ ∑ e ∈ G₄.E, K_rem * Real.exp (4 * (U : ℝ)) * (μ_V e.1 * μ_W e.2) := by
            refine sum_le_sum fun e he => ?_
            have hfe := (hedge_facts e (hG₄_sub.2.2.2 he)).2.2.2.2.2.2.2.2.2.2.2.2
            have hmul := mul_le_mul_of_nonneg_right hfe (mul_nonneg (G.μ_pos e.1).le (G.μ_pos e.2).le)
            exact hmul.trans_eq (by dsimp only [μ_V, μ_W]; ring)
        _ = K_rem * Real.exp (4 * (U : ℝ)) * ∑ e ∈ G₄.E, μ_V e.1 * μ_W e.2 := (mul_sum _ _ _).symm
        _ ≤ K_rem * Real.exp (4 * (U : ℝ)) * ∑ e ∈ G₄.V ×ˢ G₄.W, μ_V e.1 * μ_W e.2 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg G₄.E_sub fun e _ _ => ?_) (by positivity)
            have hnn_h : ∀ n, 0 ≤ hFn z n := (hFn_isBoundedMult hz).nonneg
            have hnnV : 0 ≤ μ_V e.1 := mul_nonneg (G.μ_pos e.1).le
              (mul_nonneg (mul_nonneg (mul_nonneg (hnn_h _) (hnn_h _)) (hnn_h _)) (hnn_h _))
            have hnnW : 0 ≤ μ_W e.2 := mul_nonneg (G.μ_pos e.2).le
              (mul_nonneg (mul_nonneg (mul_nonneg (hnn_h _) (hnn_h _)) (hnn_h _)) (hnn_h _))
            exact mul_nonneg hnnV hnnW
        _ = K_rem * Real.exp (4 * (U : ℝ)) * ((∑ v ∈ G₄.V, μ_V v) * (∑ w ∈ G₄.W, μ_W w)) := by
            rw [sum_product, sum_mul]; congr 1; exact sum_congr rfl fun v _ => by dsimp only; exact (mul_sum _ _ _).symm
    -- Bound `∑ v ∈ G₄.V, μ_V v` via `core_sum_bound`!
    have hSumV : ∑ v ∈ G₄.V, μ_V v ≤
        ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * (2 * X) *
          (C_core * X * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) := by
      let φV : ℚ → ℕ × ℕ × ℕ × ℕ := fun v => (A_pos v, A_neg v, a' v, q' v)
      have hφV_inj : Set.InjOn φV ↑G₄.V := fun v₁ hv₁ v₂ hv₂ heq => by
        have hf1 := hedge_facts (v₁, w₀) (hG₄_adj v₁ hv₁)
        have hf2 := hedge_facts (v₂, w₀) (hG₄_adj v₂ hv₂)
        have hv1_pos := G₃.V_pos v₁ (hG₄_sub.2.1 hv₁)
        have hv2_pos := G₃.V_pos v₂ (hG₄_sub.2.1 hv₂)
        simp only [φV, Prod.mk.injEq] at heq
        rw [rat_eq_div_num_den hv1_pos, rat_eq_div_num_den hv2_pos,
            hf1.2.2.2.1, hf1.2.2.2.2.1, hf2.2.2.2.1, hf2.2.2.2.2.1,
            heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
      have hTuplesV : ∀ t ∈ G₄.V.image φV,
          let A_p := t.1; let A_n := t.2.1; let a't := t.2.2.1; let q't := t.2.2.2
          1 ≤ A_p ∧ 1 ≤ A_n ∧ 1 ≤ a't ∧ 1 ≤ q't ∧
          A_p * A_n ∣ (∏ p ∈ N.primeFactors, p) ∧
          (((N * A_p / A_n) * a't : ℕ) : ℝ) ≤ x ∧ (A_n : ℝ) * q't ≤ 4 * X ∧
          (a't * q't).Coprime N ∧ a't.Coprime J_neg ∧
          (((a't * d_pos * (N * A_p / A_n) : ℕ) : ℚ) / ((q't * (d_neg * D_neg) : ℕ) : ℚ)) ∈ R_set ∧
          (a't * d_pos * (N * A_p / A_n)).Coprime (q't * (d_neg * D_neg)) := by
        intro t ht
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
        have hfv := hedge_facts (v, w₀) (hG₄_adj v hv)
        have hv3 := hG₄_sub.2.1 hv
        have hvR := hG₃_subG.2.1 hv3
        have hv_pos := G₃.V_pos v hv3
        have hAp1 : 1 ≤ A_pos v := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
        have hAn1 : 1 ≤ A_neg v := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
        have ha'1 : 1 ≤ a' v := by
          have := hfv.2.2.2.1; dsimp only at this; have hp := rat_num_pos_of_pos hv_pos
          by_contra h; have h0 : a' v = 0 := by omega
          rw [h0, mul_zero] at this; omega
        have hq'1 : 1 ≤ q' v := by
          have := hfv.2.2.2.2.1; dsimp only at this; have hp := v.den_pos
          by_contra h; have h0 : q' v = 0 := by omega
          rw [h0, mul_zero] at this; omega
        have hNA_a'_le : (((N * A_pos v / A_neg v) * a' v : ℕ) : ℝ) ≤ x := by
          have h1 : (N * A_pos v / A_neg v) * a' v ≤ v.num.natAbs := by
            rw [hfv.2.2.2.1]
            have : 1 * ((N * A_pos v / A_neg v) * a' v) ≤ d_pos * ((N * A_pos v / A_neg v) * a' v) :=
              Nat.mul_le_mul_right _ hd_pos1
            linarith
          exact (Nat.cast_le.mpr (h1.trans (le_max_left _ _))).trans (hR_bnd v hvR).2
        have hAq_le : (A_neg v : ℝ) * (q' v : ℝ) ≤ 4 * X := by linarith [(hV4_X v hv).2]
        have hnum_eq : a' v * d_pos * (N * A_pos v / A_neg v) = v.num.natAbs := by rw [hfv.2.2.2.1]; ring
        have hden_eq : q' v * (d_neg * D_neg) = v.den := by rw [hfv.2.2.2.2.1]; ring
        refine ⟨hAp1, hAn1, ha'1, hq'1, by rw [hN_pf]; exact hfv.1, hNA_a'_le, hAq_le,
          hfv.2.2.2.2.2.2.2.1, hfv.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · have hrat_eq : (((a' v * d_pos * (N * A_pos v / A_neg v) : ℕ) : ℚ) / ((q' v * (d_neg * D_neg) : ℕ) : ℚ)) = v := by
            rw [hnum_eq, hden_eq, ← rat_eq_div_num_den hv_pos]
          rwa [hrat_eq]
        · rw [hnum_eq, hden_eq]; exact v.reduced
      have hterm_le : ∀ v ∈ G₄.V, μ_V v ≤
          ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * (2 * X) *
            (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v) / ((A_pos v : ℝ) * (a' v : ℝ))) := by
        intro v hv
        have hfv := hedge_facts (v, w₀) (hG₄_adj v hv)
        have hv_pos := G₃.V_pos v (hG₄_sub.2.1 hv)
        have hAn_dvd : A_neg v ∣ N := (dvd_mul_left _ _).trans (hfv.1.trans hN_star_dvd)
        have hNA_R : ((N * A_pos v / A_neg v : ℕ) : ℝ) = (N : ℝ) * (A_pos v : ℝ) / (A_neg v : ℝ) := by
          have h1 : (N * A_pos v / A_neg v) * A_neg v = N * A_pos v := by
            rw [← Nat.div_mul_right_comm hAn_dvd, mul_right_comm, Nat.div_mul_cancel hAn_dvd]
          have h2 := congrArg (fun n : ℕ => (n : ℝ)) h1
          push_cast at h2
          have hAn_pos : 0 < (A_neg v : ℝ) := by exact_mod_cast (prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos)
          rw [eq_div_iff hAn_pos.ne']; exact h2
        have hμv_eq : G.μ v = ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * ((q' v : ℝ) * (A_neg v : ℝ)) / ((A_pos v : ℝ) * (a' v : ℝ)) := by
          simp only [G, if_pos hv_pos]
          have hv_R : (v : ℝ) = (v.num.natAbs : ℝ) / (v.den : ℝ) := by
            have := congrArg (fun r : ℚ => (r : ℝ)) (rat_eq_div_num_den hv_pos)
            push_cast at this; exact this
          rw [hv_R, hfv.2.2.2.1, hfv.2.2.2.2.1]
          push_cast; rw [hNA_R]
          have hAp_pos : (0 : ℝ) < A_pos v := by exact_mod_cast (prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos)
          have hAn_pos : (0 : ℝ) < A_neg v := by exact_mod_cast (prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos)
          have ha'_pos : (0 : ℝ) < a' v := by
            have := hfv.2.2.2.1; dsimp only at this; have hp := rat_num_pos_of_pos hv_pos
            have : 1 ≤ a' v := by
              by_contra h; have h0 : a' v = 0 := by omega
              rw [h0, mul_zero] at this; omega
            exact_mod_cast this
          field_simp [hAp_pos.ne', hAn_pos.ne', ha'_pos.ne', show (d_pos : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity]
        dsimp only [μ_V]; rw [hμv_eq]
        have hqA_le : (q' v : ℝ) * (A_neg v : ℝ) ≤ 2 * X := (hV4_X v hv).2.le
        have hnn_h : ∀ n, 0 ≤ hFn z n := (hFn_isBoundedMult hz).nonneg
        have hfactor_nn : 0 ≤ ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) *
            (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v) / ((A_pos v : ℝ) * (a' v : ℝ))) :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn_h _) (hnn_h _)) (hnn_h _)) (hnn_h _)) (by positivity))
        have hmul := mul_le_mul_of_nonneg_right hqA_le hfactor_nn
        refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_) <;> ring
      calc ∑ v ∈ G₄.V, μ_V v
          ≤ ∑ v ∈ G₄.V, ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * (2 * X) *
              (hFn z (A_pos v) * hFn z (A_neg v) * hFn z (a' v) * hFn z (q' v) / ((A_pos v : ℝ) * (a' v : ℝ))) :=
            sum_le_sum hterm_le
        _ = ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * (2 * X) *
              ∑ t ∈ G₄.V.image φV, hFn z t.1 * hFn z t.2.1 * hFn z t.2.2.1 * hFn z t.2.2.2 / ((t.1 : ℝ) * (t.2.2.1 : ℝ)) := by
            rw [← mul_sum, sum_image hφV_inj]
        _ ≤ ((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * (2 * X) *
              (C_core * X * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) :=
            mul_le_mul_of_nonneg_left (hcore hx hz hX_pos hN1 hJ_neg1 hd_pos1 (by nlinarith) hJ_le_x hNJ_cop hR_prim hTuplesV) (by positivity)
    -- Bound `∑ w ∈ G₄.W, μ_W w` via `core_sum_bound`!
    have hSumW : ∑ w ∈ G₄.W, μ_W w ≤
        ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * (4 * Y) *
          (C_core * Y * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) := by
      let φW : ℚ → ℕ × ℕ × ℕ × ℕ := fun w => (B_pos w, B_neg w, b' w, r' w)
      have hφW_inj : Set.InjOn φW ↑G₄.W := fun w₁ hw₁ w₂ hw₂ heq => by
        obtain ⟨v₁, _, hv₁w₁⟩ := hG₄_nbr w₁ hw₁
        obtain ⟨v₂, _, hv₂w₂⟩ := hG₄_nbr w₂ hw₂
        have hf1 := hedge_facts (v₁, w₁) (hG₄_sub.2.2.2 hv₁w₁)
        have hf2 := hedge_facts (v₂, w₂) (hG₄_sub.2.2.2 hv₂w₂)
        have hw1_pos := G₃.W_pos w₁ (hG₄_sub.2.2.1 hw₁)
        have hw2_pos := G₃.W_pos w₂ (hG₄_sub.2.2.1 hw₂)
        simp only [φW, Prod.mk.injEq] at heq
        rw [rat_eq_div_num_den hw1_pos, rat_eq_div_num_den hw2_pos,
            hf1.2.2.2.2.2.1, hf1.2.2.2.2.2.2.1, hf2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.1,
            heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
      have hTuplesW : ∀ t ∈ G₄.W.image φW,
          let B_p := t.1; let B_n := t.2.1; let b't := t.2.2.1; let r't := t.2.2.2
          1 ≤ B_p ∧ 1 ≤ B_n ∧ 1 ≤ b't ∧ 1 ≤ r't ∧
          B_p * B_n ∣ (∏ p ∈ N.primeFactors, p) ∧
          (((N * B_p / B_n) * b't : ℕ) : ℝ) ≤ x ∧ (B_n : ℝ) * r't ≤ 4 * Y ∧
          (b't * r't).Coprime N ∧ b't.Coprime J_neg ∧
          (((b't * e_pos * (N * B_p / B_n) : ℕ) : ℚ) / ((r't * (e_neg * E_neg) : ℕ) : ℚ)) ∈ S_set ∧
          (b't * e_pos * (N * B_p / B_n)).Coprime (r't * (e_neg * E_neg)) := by
        intro t ht
        obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
        obtain ⟨v, _, hvw⟩ := hG₄_nbr w hw
        have hfw := hedge_facts (v, w) (hG₄_sub.2.2.2 hvw)
        have hw3 := hG₄_sub.2.2.1 hw
        have hwS := hG₃_subG.2.2.1 hw3
        have hw_pos := G₃.W_pos w hw3
        have hBp1 : 1 ≤ B_pos w := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
        have hBn1 : 1 ≤ B_neg w := prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos
        have hb'1 : 1 ≤ b' w := by
          have := hfw.2.2.2.2.2.1; dsimp only at this; have hp := rat_num_pos_of_pos hw_pos
          by_contra h; have h0 : b' w = 0 := by omega
          rw [h0, mul_zero] at this; omega
        have hr'1 : 1 ≤ r' w := by
          have := hfw.2.2.2.2.2.2.1; dsimp only at this; have hp := w.den_pos
          by_contra h; have h0 : r' w = 0 := by omega
          rw [h0, mul_zero] at this; omega
        have hNB_b'_le : (((N * B_pos w / B_neg w) * b' w : ℕ) : ℝ) ≤ x := by
          have h1 : (N * B_pos w / B_neg w) * b' w ≤ w.num.natAbs := by
            rw [hfw.2.2.2.2.2.1]
            have : 1 * ((N * B_pos w / B_neg w) * b' w) ≤ e_pos * ((N * B_pos w / B_neg w) * b' w) :=
              Nat.mul_le_mul_right _ he_pos1
            linarith
          exact (Nat.cast_le.mpr (h1.trans (le_max_left _ _))).trans (hS_bnd w hwS).2
        have hBr_le : (B_neg w : ℝ) * (r' w : ℝ) ≤ 4 * Y := by linarith [hW4_Y w hw]
        have hnum_eq : b' w * e_pos * (N * B_pos w / B_neg w) = w.num.natAbs := by rw [hfw.2.2.2.2.2.1]; ring
        have hden_eq : r' w * (e_neg * E_neg) = w.den := by rw [hfw.2.2.2.2.2.2.1]; ring
        refine ⟨hBp1, hBn1, hb'1, hr'1, by rw [hN_pf]; exact hfw.2.1, hNB_b'_le, hBr_le,
          hfw.2.2.2.2.2.2.2.2.1, hfw.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · have hrat_eq : (((b' w * e_pos * (N * B_pos w / B_neg w) : ℕ) : ℚ) / ((r' w * (e_neg * E_neg) : ℕ) : ℚ)) = w := by
            rw [hnum_eq, hden_eq, ← rat_eq_div_num_den hw_pos]
          rwa [hrat_eq]
        · rw [hnum_eq, hden_eq]; exact w.reduced
      have hterm_le : ∀ w ∈ G₄.W, μ_W w ≤
          ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * (4 * Y) *
            (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w) / ((B_pos w : ℝ) * (b' w : ℝ))) := by
        intro w hw
        obtain ⟨v, _, hvw⟩ := hG₄_nbr w hw
        have hfw := hedge_facts (v, w) (hG₄_sub.2.2.2 hvw)
        have hw_pos := G₃.W_pos w (hG₄_sub.2.2.1 hw)
        have hBn_dvd : B_neg w ∣ N := (dvd_mul_left _ _).trans (hfw.2.1.trans hN_star_dvd)
        have hNB_R : ((N * B_pos w / B_neg w : ℕ) : ℝ) = (N : ℝ) * (B_pos w : ℝ) / (B_neg w : ℝ) := by
          have h1 : (N * B_pos w / B_neg w) * B_neg w = N * B_pos w := by
            rw [← Nat.div_mul_right_comm hBn_dvd, mul_right_comm, Nat.div_mul_cancel hBn_dvd]
          have h2 := congrArg (fun n : ℕ => (n : ℝ)) h1
          push_cast at h2
          have hBn_pos : 0 < (B_neg w : ℝ) := by exact_mod_cast (prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos)
          rw [eq_div_iff hBn_pos.ne']; exact h2
        have hμw_eq : G.μ w = ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * ((r' w : ℝ) * (B_neg w : ℝ)) / ((B_pos w : ℝ) * (b' w : ℝ)) := by
          simp only [G, if_pos hw_pos]
          have hw_R : (w : ℝ) = (w.num.natAbs : ℝ) / (w.den : ℝ) := by
            have := congrArg (fun r : ℚ => (r : ℝ)) (rat_eq_div_num_den hw_pos)
            push_cast at this; exact this
          rw [hw_R, hfw.2.2.2.2.2.1, hfw.2.2.2.2.2.2.1]
          push_cast; rw [hNB_R]
          have hBp_pos : (0 : ℝ) < B_pos w := by exact_mod_cast (prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos)
          have hBn_pos : (0 : ℝ) < B_neg w := by exact_mod_cast (prod_pos fun p hp => (GCDGraph.mem_R_iff.mp (mem_filter.mp hp).1).1.pos)
          have hb'_pos : (0 : ℝ) < b' w := by
            have := hfw.2.2.2.2.2.1; dsimp only at this; have hp := rat_num_pos_of_pos hw_pos
            have : 1 ≤ b' w := by
              by_contra h; have h0 : b' w = 0 := by omega
              rw [h0, mul_zero] at this; omega
            exact_mod_cast this
          field_simp [hBp_pos.ne', hBn_pos.ne', hb'_pos.ne', show (e_pos : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity]
        dsimp only [μ_W]; rw [hμw_eq]
        have hrB_le : (r' w : ℝ) * (B_neg w : ℝ) ≤ 4 * Y := (hW4_Y w hw).le
        have hnn_h : ∀ n, 0 ≤ hFn z n := (hFn_isBoundedMult hz).nonneg
        have hfactor_nn : 0 ≤ ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) *
            (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w) / ((B_pos w : ℝ) * (b' w : ℝ))) :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn_h _) (hnn_h _)) (hnn_h _)) (hnn_h _)) (by positivity))
        have hmul := mul_le_mul_of_nonneg_right hrB_le hfactor_nn
        refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_) <;> ring
      calc ∑ w ∈ G₄.W, μ_W w
          ≤ ∑ w ∈ G₄.W, ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * (4 * Y) *
              (hFn z (B_pos w) * hFn z (B_neg w) * hFn z (b' w) * hFn z (r' w) / ((B_pos w : ℝ) * (b' w : ℝ))) :=
            sum_le_sum hterm_le
        _ = ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * (4 * Y) *
              ∑ t ∈ G₄.W.image φW, hFn z t.1 * hFn z t.2.1 * hFn z t.2.2.1 * hFn z t.2.2.2 / ((t.1 : ℝ) * (t.2.2.1 : ℝ)) := by
            rw [← mul_sum, sum_image hφW_inj]
        _ ≤ ((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * (4 * Y) *
              (C_core * Y * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) :=
            mul_le_mul_of_nonneg_left (hcore hx hz hY_pos hN1 hJ_neg1 he_pos1 (by nlinarith) hJ_le_x hNJ_cop hS_prim hTuplesW) (by positivity)
    -- Chain all quality inequalities from `G` to `G₃` and `G₄`:
    -- 1. `∏_{p ∈ G₃.P \ G₂.P} (1 - 1_{f=g<0}/p)^2 * (1 - 1/p^{1+τ/4}) ≥ (∏_{p ∣ J_neg} (1 - 1/p)^2) * exp(-2)`
    have hprod_G3 : (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2) ≤
        ∏ p ∈ G₃.P \ G₂.P, (1 - (if G₃.f p = G₃.g p ∧ G₃.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
          (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
      rw [prod_mul_distrib]
      have h1 : ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2 ≤
          ∏ p ∈ G₃.P \ G₂.P, (1 - (if G₃.f p = G₃.g p ∧ G₃.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 := by
        have hsubJ : (G₃.P \ G₂.P).filter (fun p => G₃.f p = G₃.g p ∧ G₃.f p < 0) ⊆ J_neg.primeFactors := by
          intro p hp
          rw [mem_filter] at hp
          have hpp := G₃.P_prime p (mem_sdiff.mp hp.1).1
          refine Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_gcd ?_ ?_, by omega⟩
          · refine (hpp.dvd_iff_one_le_factorization (by omega)).mpr ?_
            rw [hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p, if_pos hp.1]
            have := intNegPart_eq_of_nonpos hp.2.2.le; omega
          · refine (hpp.dvd_iff_one_le_factorization (by omega)).mpr ?_
            rw [hpf_prod_pow (G₃.P \ G₂.P) (fun q hq => G₃.P_prime q (mem_sdiff.mp hq).1) _ p, if_pos hp.1, ← hp.2.1]
            have := intNegPart_eq_of_nonpos hp.2.2.le; omega
        have heq_f : ∏ p ∈ G₃.P \ G₂.P, (1 - (if G₃.f p = G₃.g p ∧ G₃.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 =
            ∏ p ∈ (G₃.P \ G₂.P).filter (fun p => G₃.f p = G₃.g p ∧ G₃.f p < 0), (1 - (1 : ℝ) / p) ^ 2 := by
          rw [← prod_filter_mul_prod_filter_not (G₃.P \ G₂.P) (fun p => G₃.f p = G₃.g p ∧ G₃.f p < 0)]
          have hones : ∏ p ∈ (G₃.P \ G₂.P).filter (fun p => ¬ (G₃.f p = G₃.g p ∧ G₃.f p < 0)),
              (1 - (if G₃.f p = G₃.g p ∧ G₃.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 = 1 :=
            prod_eq_one fun p hp => by rw [if_neg (mem_filter.mp hp).2]; norm_num
          rw [hones, mul_one]
          exact prod_congr rfl fun p hp => by rw [if_pos (mem_filter.mp hp).2]
        rw [heq_f, ← prod_sdiff hsubJ]
        refine mul_le_of_le_one_left (prod_nonneg fun _ _ => sq_nonneg _) ?_
        exact prod_le_one (fun _ _ => sq_nonneg _) (fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.two_le
          have hle1 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          have hnn : 0 ≤ 1 - (1 : ℝ) / p := by linarith
          have hle : 1 - (1 : ℝ) / p ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
          nlinarith)
      have h2 := prod_one_sub_rpow_ge P (fun p hp => hG₂_Rbig p (hG₃_Psub hp))
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (prod_nonneg fun _ _ => sq_nonneg _)
    -- 2. Combine `hG0_q`, `hG₁_q`, `hG₂_q`, `hG₃_q`, `hprod_G3`, `hG₄_eWeight`, `hq_loss_eq`, `hE4_le_prod`, `hSumV`, `hSumW`!
    have hMU : P.M ^ U = Real.exp (4 * (U : ℝ)) := by
      simp only [P, params2001, ← Real.exp_nat_mul]; congr 1; ring
    have hq_chain : Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 * G.thetaWeight 3 ≤
        2 * P.C₇ * Real.exp 2 * K_G4 * WBGraph.eWeight G₄.μ G₄.E *
          (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2) := by
      have h1 : Real.exp (4 * (U : ℝ)) * G.thetaWeight 3 ≤ 2 * P.C₇ * G₂.quality P.θ := by
        have hC₇ := P.C₇_pos
        have hle1 := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG0_q hC₇.le) (Real.exp_pos _).le).trans
          (hMU ▸ hG₁_q)
        have hle2 : Real.exp (4 * (U : ℝ)) * G.thetaWeight 3 / P.C₇ ≤ 2 * G₂.quality P.θ := by
          have : Real.exp (4 * (U : ℝ)) * (G.thetaWeight 3 / P.C₇) = Real.exp (4 * (U : ℝ)) * G.thetaWeight 3 / P.C₇ := by ring
          linarith
        rw [div_le_iff₀ hC₇] at hle2; linarith
      have hsq_J : (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 =
          ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2 := (Finset.prod_pow _ _ _).symm
      have h2 : (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2) * G₂.quality P.θ ≤ G₃.quality P.θ := by
        calc (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2) * G₂.quality P.θ
            = G₂.quality P.θ * ((∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2)) := by ring
          _ ≤ G₂.quality P.θ * ∏ p ∈ G₃.P \ G₂.P, _ :=
              mul_le_mul_of_nonneg_left hprod_G3 (GCDGraph.quality_nonneg _ _)
          _ ≤ G₃.quality P.θ := hG₃_q
      have h3 : G₃.quality P.θ ≤ K_G4 * WBGraph.eWeight G₄.μ G₄.E *
          (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2) := by
        rw [GCDGraph.quality, hq_loss_eq]
        exact mul_le_mul_of_nonneg_right hG₄_eWeight (by positivity)
      have h4 : Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 * G.thetaWeight 3 * Real.exp (-2) ≤
          2 * P.C₇ * G₃.quality P.θ := by
        rw [hsq_J]
        have hnn : 0 ≤ (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2) :=
          mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_left h1 hnn
        have hC₇ := P.C₇_pos
        have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * P.C₇ by positivity)
        calc Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * G.thetaWeight 3 * Real.exp (-2)
            = ((∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2)) * (Real.exp (4 * (U : ℝ)) * G.thetaWeight 3) := by ring
          _ ≤ ((∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2)) * (2 * P.C₇ * G₂.quality P.θ) := hmul
          _ = 2 * P.C₇ * ((∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) ^ 2) * Real.exp (-2) * G₂.quality P.θ) := by ring
          _ ≤ 2 * P.C₇ * G₃.quality P.θ := h2'
      have h5 : Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 * G.thetaWeight 3 ≤
          2 * P.C₇ * Real.exp 2 * G₃.quality P.θ := by
        have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos 2).le
        have hcancel : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
        calc _ = (Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 * G.thetaWeight 3 * Real.exp (-2)) * Real.exp 2 := by
              rw [mul_assoc _ (Real.exp (-2)), hcancel, mul_one]
          _ ≤ (2 * P.C₇ * G₃.quality P.θ) * Real.exp 2 := hmul
          _ = 2 * P.C₇ * Real.exp 2 * G₃.quality P.θ := by ring
      exact (h5.trans (mul_le_mul_of_nonneg_left h3 (by have := P.C₇_pos; positivity))).trans_eq (by ring)
    -- Now multiply by `exp(4z)` and substitute `hE4_le_prod`, `hSumV`, `hSumW`, `hXY_hi`!
    have hprod_VW : (∑ v ∈ G₄.V, μ_V v) * (∑ w ∈ G₄.W, μ_W w) *
          (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2) ≤
        64 * C_core ^ 2 * (y * Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 := by
      have hnn_h : ∀ n, 0 ≤ hFn z n := (hFn_isBoundedMult hz).nonneg
      have hnnV : 0 ≤ ∑ v ∈ G₄.V, μ_V v := sum_nonneg fun v _ => mul_nonneg (G.μ_pos v).le
        (mul_nonneg (mul_nonneg (mul_nonneg (hnn_h _) (hnn_h _)) (hnn_h _)) (hnn_h _))
      have hnnW : 0 ≤ ∑ w ∈ G₄.W, μ_W w := sum_nonneg fun w _ => mul_nonneg (G.μ_pos w).le
        (mul_nonneg (mul_nonneg (mul_nonneg (hnn_h _) (hnn_h _)) (hnn_h _)) (hnn_h _))
      have hJ_nn : 0 ≤ ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2]
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hmulVW := mul_le_mul hSumV hSumW hnnW (mul_nonneg (by positivity) (mul_nonneg (by positivity) hJ_nn))
      have halg : (((d_neg : ℝ) * D_neg / ((d_pos : ℝ) * N)) * (2 * X) *
            (C_core * X * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p))) *
          (((e_neg : ℝ) * E_neg / ((e_pos : ℝ) * N)) * (4 * Y) *
            (C_core * Y * Real.log x * ∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p))) *
          (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2) =
          8 * C_core ^ 2 * (K_br * (X * Y)) ^ 2 * (Real.log x) ^ 2 *
            (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 := by
        simp only [K_br]
        field_simp [show (d_pos : ℝ) ≠ 0 by positivity, show (e_pos : ℝ) ≠ 0 by positivity,
          show (N : ℝ) ≠ 0 by positivity, show (j_pos : ℝ) ≠ 0 by positivity,
          show (j_neg : ℝ) ≠ 0 by positivity, show (J_neg : ℝ) ≠ 0 by positivity]
        ring
      have hKXY_sq : (K_br * (X * Y)) ^ 2 ≤ 4 * y ^ 2 := by
        have h0 : 0 ≤ K_br * (X * Y) := by positivity
        have hsq := mul_le_mul hXY_hi hXY_hi h0 (by linarith)
        linarith
      calc (∑ v ∈ G₄.V, μ_V v) * (∑ w ∈ G₄.W, μ_W w) *
            (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2)
          ≤ _ := mul_le_mul_of_nonneg_right hmulVW (by positivity)
        _ = 8 * C_core ^ 2 * (K_br * (X * Y)) ^ 2 * (Real.log x) ^ 2 *
              (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 := halg
        _ ≤ 8 * C_core ^ 2 * (4 * y ^ 2) * (Real.log x) ^ 2 *
              (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 := by gcongr
        _ ≤ 64 * C_core ^ 2 * (y * Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 := by
            have h32 : 8 * C_core ^ 2 * (4 * y ^ 2) * (Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 =
                32 * (C_core ^ 2 * (y * Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2) := by ring
            have h64 : 64 * C_core ^ 2 * (y * Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 =
                64 * (C_core ^ 2 * (y * Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2) := by ring
            rw [h32, h64]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hJ_pos : 0 < (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 := sq_pos_of_pos (prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith [one_div_le_one_div_of_le (by norm_num) hp2])
    have hfinal_mul : Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 *
          (Real.exp (4 * z) * G.thetaWeight 3) ≤
        Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 *
          (K_main * (y * Real.log x) ^ 2) := by
      have hKG4_pos : 0 < K_G4 := Real.rpow_pos_of_pos (by simp only [P, params2001]; norm_num) _
      have hC₇ := P.C₇_pos
      calc Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 * (Real.exp (4 * z) * G.thetaWeight 3)
          = Real.exp (4 * z) * (Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 * G.thetaWeight 3) := by ring
        _ ≤ Real.exp (4 * z) * (2 * P.C₇ * Real.exp 2 * K_G4 * WBGraph.eWeight G₄.μ G₄.E *
              (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2)) :=
            mul_le_mul_of_nonneg_left hq_chain (Real.exp_pos _).le
        _ = (2 * P.C₇ * Real.exp 2 * K_G4) * (Real.exp (4 * z) * WBGraph.eWeight G₄.μ G₄.E) *
              (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2) := by ring
        _ ≤ (2 * P.C₇ * Real.exp 2 * K_G4) * (K_rem * Real.exp (4 * (U : ℝ)) * ((∑ v ∈ G₄.V, μ_V v) * (∑ w ∈ G₄.W, μ_W w))) *
              (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2) := by gcongr
        _ = (2 * P.C₇ * Real.exp 2 * K_G4 * K_rem * Real.exp (4 * (U : ℝ))) *
              ((∑ v ∈ G₄.V, μ_V v) * (∑ w ∈ G₄.W, μ_W w) *
                (((d_pos : ℝ) * e_pos * d_neg * D_neg * e_neg * E_neg) / ((j_pos : ℝ) * j_neg * J_neg) ^ 2)) := by ring
        _ ≤ (2 * P.C₇ * Real.exp 2 * K_G4 * K_rem * Real.exp (4 * (U : ℝ))) *
              (64 * C_core ^ 2 * (y * Real.log x) ^ 2 * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_VW (by positivity)
        _ = Real.exp (4 * (U : ℝ)) * (∏ p ∈ J_neg.primeFactors, (1 - (1 : ℝ) / p)) ^ 2 *
              (K_main * (y * Real.log x) ^ 2) := by simp only [K_main]; ring
    have hcancel := le_of_mul_le_mul_left hfinal_mul (mul_pos (Real.exp_pos _) hJ_pos)
    have hneg_exp : G.thetaWeight 3 = Real.exp (-4 * z) * (Real.exp (4 * z) * G.thetaWeight 3) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hneg_exp]
    exact (mul_le_mul_of_nonneg_left hcancel (Real.exp_pos _).le).trans_eq (by ring)
  · -- Trivial graph: `thetaWeight 3 = 0 ≤ RHS`
    rw [WBGraph.thetaWeight_eq_zero_of_not_nonTrivial (by norm_num) hG_nt]
    have h1 : 0 < 1 - 1 / P.θ := by simp only [P, params2001]; norm_num
    have hKG4 : 0 < K_G4 := Real.rpow_pos_of_pos h1 _
    have hC₇ := P.C₇_pos
    positivity

/-! ### Part 4: Proposition 2.10 (`key_proposition`, Section 5 of KLL25) -/

/-- Harmonic sum bound for a 1-spaced finset `B ⊆ [1, x]` (`x ≥ 3`): `∑ α ∈ B, 1/α ≤ 2 * log x`. -/
lemma harmonic_sum_one_spaced_le {x : ℝ} (hx : 3 ≤ x) {B : Finset ℝ}
    (hB_sub : ∀ α ∈ B, 1 ≤ α ∧ α ≤ x)
    (hB_sp : ∀ α ∈ B, ∀ β ∈ B, α ≠ β → 1 ≤ |α - β|) :
    ∑ α ∈ B, (1 : ℝ) / α ≤ 2 * Real.log x := by
  have hinj : Set.InjOn (fun α : ℝ => ⌊α⌋₊) ↑B := fun α hα β hβ hfl => by
    by_contra hne
    have h1 := hB_sp α hα β hβ hne
    have hα1 : (⌊α⌋₊ : ℝ) ≤ α ∧ α < (⌊α⌋₊ : ℝ) + 1 := ⟨Nat.floor_le (by linarith [(hB_sub α hα).1]), Nat.lt_floor_add_one α⟩
    have hβ1 : (⌊β⌋₊ : ℝ) ≤ β ∧ β < (⌊β⌋₊ : ℝ) + 1 := ⟨Nat.floor_le (by linarith [(hB_sub β hβ).1]), Nat.lt_floor_add_one β⟩
    dsimp only at hfl
    rw [hfl] at hα1
    have : |α - β| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hmaps : B.image (fun α => ⌊α⌋₊) ⊆ Icc 1 ⌊x⌋₊ := fun n hn => by
    obtain ⟨α, hα, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast (hB_sub α hα).1), Nat.floor_mono (hB_sub α hα).2⟩
  have hharm : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Icc 1 N, (1 : ℝ) / n ≤ 1 + Real.log N := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      · rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
        have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          have h1 : Real.log ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div hNpos.ne' (by positivity)] at h1
          have h2 : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          linarith
        linarith [ih (by omega)]
  have h1 : ∑ α ∈ B, (1 : ℝ) / α ≤ ∑ n ∈ B.image (fun α => ⌊α⌋₊), (1 : ℝ) / n := by
    rw [sum_image hinj]
    refine sum_le_sum fun α hα => ?_
    have hfl1 : (1 : ℝ) ≤ ⌊α⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast (hB_sub α hα).1)
    exact one_div_le_one_div_of_le (by linarith) (Nat.floor_le (by linarith [(hB_sub α hα).1]))
  have h2 : ∑ n ∈ B.image (fun α => ⌊α⌋₊), (1 : ℝ) / n ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / n :=
    sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
  have hflx1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast; linarith)
  have h3 := hharm ⌊x⌋₊ hflx1
  have h4 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hflx1) (Nat.floor_le (by linarith))
  have hlog3 : (1 : ℝ) ≤ Real.log x := by
    have he3 : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  linarith

/-- **Proposition 2.10 (`prop:key proposition`, Section 5 of KLL25)**:
Uniformly for `x ≥ 3`, `y, z ≥ 1`, and any 1-spaced `B ⊆ [1, x]` with `α/β ∉ ℕ` for distinct `α, β ∈ B`:
`∑_{(α,β) ∈ E} (1/α)(1/β) ≤ C * y * exp(-z) * (log x)^2`. -/
theorem key_proposition :
    ∃ C > 0, ∀ {x y z : ℝ}, 3 ≤ x → 1 ≤ y → 1 ≤ z →
      ∀ {B : Finset ℝ},
        (∀ α ∈ B, 1 ≤ α ∧ α ≤ x) →
        (∀ α ∈ B, ∀ β ∈ B, α ≠ β → 1 ≤ |α - β|) →
        (∀ α ∈ B, ∀ β ∈ B, α ≠ β → ∀ k : ℕ, α ≠ (k : ℝ) * β) →
        let E := (B ×ˢ B).filter fun e =>
          RatioRat e.1 e.2 ∧ (realHeight (e.1 / e.2) : WithTop ℕ) ≤ ⌊x ^ 3⌋₊ ∧
          y < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * y ∧ 1 < LReal e.1 e.2 z
        ∑ e ∈ E, (1 / e.1) * (1 / e.2) ≤ C * y * Real.exp (-z) * (Real.log x) ^ 2 := by
  obtain ⟨C_rat, hCrat_pos, hrat_prop⟩ := key_proposition_for_rationals
  set K_tw : ℝ := (1 - 1 / (4 : ℝ)) ^ (-(4 : ℝ)) * C_rat * 36
  set K_out : ℝ := (64 * K_tw) ^ (1 / (4 : ℝ))
  refine ⟨K_out, by positivity, fun {x y z} hx hy hz {B} hB_sub hB_sp hB_notN => ?_⟩
  intro E
  let G : WBGraph ℝ := {
    μ := fun α => if 0 < α then (1 : ℝ) / α else 1
    μ_pos := fun α => by split_ifs with h; exact div_pos one_pos h; exact one_pos
    V := B, W := B, E := E, E_sub := filter_subset _ _
  }
  have hsum_eq : ∑ e ∈ E, (1 / e.1) * (1 / e.2) = WBGraph.eWeight G.μ G.E := by
    simp only [WBGraph.eWeight, G]
    refine sum_congr rfl fun e he => ?_
    have hp := mem_product.mp (G.E_sub he)
    rw [if_pos (by linarith [(hB_sub e.1 hp.1).1]), if_pos (by linarith [(hB_sub e.2 hp.2).1])]
  rw [hsum_eq]
  by_cases hG_nt : G.NonTrivial
  · -- Step 1: Bound `G.thetaWeight 4 ≤ K_tw * (y * log x)^2 * exp(-4z)`!
    have htw4 : G.thetaWeight 4 ≤ K_tw * (y * Real.log x) ^ 2 * Real.exp (-4 * z) := by
      obtain ⟨G₁, hG₁_sub, hG₁_max, hG₁_tw⟩ := G.exists_maximal_subgraph 4
      have hG₁_nt : G₁.NonTrivial := by
        by_contra h
        have h0 := WBGraph.thetaWeight_eq_zero_of_not_nonTrivial (by norm_num : (0 : ℝ) < 4) h
        linarith [WBGraph.thetaWeight_pos_of_nonTrivial 4 hG_nt]
      -- Let `γ = min(V₁ ∪ W₁)`
      have hVW_ne : (G₁.V ∪ G₁.W).Nonempty := by
        obtain ⟨e, he⟩ := hG₁_nt
        exact ⟨e.1, mem_union_left _ (mem_product.mp (G₁.E_sub he)).1⟩
      set γ := (G₁.V ∪ G₁.W).min' hVW_ne
      have hγ_mem : γ ∈ G₁.V ∪ G₁.W := min'_mem _ hVW_ne
      have hγ_le_V : ∀ v ∈ G₁.V, γ ≤ v := fun v hv => min'_le _ v (mem_union_left _ hv)
      have hγ_le_W : ∀ w ∈ G₁.W, γ ≤ w := fun w hw => min'_le _ w (mem_union_right _ hw)
      have hγ_B : γ ∈ B := by
        rcases mem_union.mp hγ_mem with hv | hw
        · exact hG₁_sub.2.1 hv
        · exact hG₁_sub.2.2.1 hw
      have hγ1 : 1 ≤ γ := (hB_sub γ hγ_B).1
      have hγ_pos : 0 < γ := by linarith
      -- Helper: given a subgraph `G₂` of `G₁` with `G₁.thetaWeight 4 ≤ (1-1/4)^(-4) * G₂.thetaWeight 3`
      -- and `∀ v ∈ G₂.V, RatioRat v γ ∧ H(v/γ) ≤ x^6` and `∀ w ∈ G₂.W, RatioRat w γ ∧ H(w/γ) ≤ x^6`,
      -- deduce `G₂.thetaWeight 3 ≤ C_rat * 36 * (y * log x)^2 * exp(-4z)`!
      have hreduce : ∀ G₂ : WBGraph ℝ, G₂.IsSubgraph G₁ → G₂.NonTrivial →
          (∀ v ∈ G₂.V, ∃ ρ : ℚ, (ρ : ℝ) = v / γ ∧ (1 : ℚ) ≤ ρ ∧ (ratHeight ρ : ℝ) ≤ x ^ 6) →
          (∀ w ∈ G₂.W, ∃ σ : ℚ, (σ : ℝ) = w / γ ∧ (1 : ℚ) ≤ σ ∧ (ratHeight σ : ℝ) ≤ x ^ 6) →
          G₂.thetaWeight 3 ≤ C_rat * 36 * (y * Real.log x) ^ 2 * Real.exp (-4 * z) := by
        intro G₂ hG₂_sub hG₂_nt hV2_rat hW2_rat
        let toRatV : ℝ → ℚ := fun v => if h : v ∈ G₂.V then (hV2_rat v h).choose else 1
        let toRatW : ℝ → ℚ := fun w => if h : w ∈ G₂.W then (hW2_rat w h).choose else 1
        set R_set : Finset ℚ := G₂.V.image toRatV
        set S_set : Finset ℚ := G₂.W.image toRatW
        set E_star : Finset (ℚ × ℚ) := G₂.E.image fun e => (toRatV e.1, toRatW e.2)
        have hV2_spec : ∀ v ∈ G₂.V, (toRatV v : ℝ) = v / γ ∧ (1 : ℚ) ≤ toRatV v ∧ (ratHeight (toRatV v) : ℝ) ≤ x ^ 6 :=
          fun v hv => by simp only [toRatV, dif_pos hv]; exact (hV2_rat v hv).choose_spec
        have hW2_spec : ∀ w ∈ G₂.W, (toRatW w : ℝ) = w / γ ∧ (1 : ℚ) ≤ toRatW w ∧ (ratHeight (toRatW w) : ℝ) ≤ x ^ 6 :=
          fun w hw => by simp only [toRatW, dif_pos hw]; exact (hW2_rat w hw).choose_spec
        have hinjV : Set.InjOn toRatV ↑G₂.V := fun v₁ hv₁ v₂ hv₂ heq => by
          have h1 := (hV2_spec v₁ hv₁).1; have h2 := (hV2_spec v₂ hv₂).1
          have h3 : (toRatV v₁ : ℝ) = (toRatV v₂ : ℝ) := by exact_mod_cast heq
          rw [h1, h2] at h3; exact (div_left_inj' hγ_pos.ne').mp h3
        have hinjW : Set.InjOn toRatW ↑G₂.W := fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := (hW2_spec w₁ hw₁).1; have h2 := (hW2_spec w₂ hw₂).1
          have h3 : (toRatW w₁ : ℝ) = (toRatW w₂ : ℝ) := by exact_mod_cast heq
          rw [h1, h2] at h3; exact (div_left_inj' hγ_pos.ne').mp h3
        have hR_bnd : ∀ ρ ∈ R_set, (1 : ℚ) ≤ ρ ∧ (ratHeight ρ : ℝ) ≤ x ^ 6 := fun ρ hρ => by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hρ; exact ⟨(hV2_spec v hv).2.1, (hV2_spec v hv).2.2⟩
        have hS_bnd : ∀ σ ∈ S_set, (1 : ℚ) ≤ σ ∧ (ratHeight σ : ℝ) ≤ x ^ 6 := fun σ hσ => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hσ; exact ⟨(hW2_spec w hw).2.1, (hW2_spec w hw).2.2⟩
        have hR_prim : IsNumeratorPrimitive (R_set : Set ℚ) := fun q hq => by
          refine ⟨fun a ha => ha.1, fun a ha b hb hne hdvd => ?_⟩
          obtain ⟨k, hk⟩ := hdvd
          have haR : ((a : ℚ) / (q : ℚ)) ∈ R_set := ha.2.2
          have hbR : ((b : ℚ) / (q : ℚ)) ∈ R_set := hb.2.2
          obtain ⟨va, hva, hqa⟩ := mem_image.mp haR
          obtain ⟨vb, hvb, hqb⟩ := mem_image.mp hbR
          have hvaB : va ∈ B := hG₁_sub.2.1 (hG₂_sub.2.1 hva)
          have hvbB : vb ∈ B := hG₁_sub.2.1 (hG₂_sub.2.1 hvb)
          have hne_v : vb ≠ va := fun heq => by
            subst heq
            have h1 : ((a : ℚ) / (q : ℚ)) = ((b : ℚ) / (q : ℚ)) := hqa.symm.trans hqb
            have hq0 : (q : ℚ) ≠ 0 := by positivity
            have : (a : ℚ) = (b : ℚ) := (div_left_inj' hq0).mp h1
            exact hne (by exact_mod_cast this)
          have hdiv_eq : vb = (k : ℝ) * va := by
            have h1 := (hV2_spec va hva).1; rw [hqa] at h1
            have h2 := (hV2_spec vb hvb).1; rw [hqb] at h2
            push_cast at h1 h2
            have hva_eq : va = γ * ((a : ℝ) / q) := (div_eq_iff hγ_pos.ne').mp h1.symm |>.trans (mul_comm _ _)
            have hvb_eq : vb = γ * ((b : ℝ) / q) := (div_eq_iff hγ_pos.ne').mp h2.symm |>.trans (mul_comm _ _)
            rw [hvb_eq, hva_eq, hk]; push_cast; ring
          exact hB_notN vb hvbB va hvaB hne_v k hdiv_eq
        have hS_prim : IsNumeratorPrimitive (S_set : Set ℚ) := fun q hq => by
          refine ⟨fun a ha => ha.1, fun a ha b hb hne hdvd => ?_⟩
          obtain ⟨k, hk⟩ := hdvd
          obtain ⟨wa, hwa, hqa⟩ := mem_image.mp ha.2.2
          obtain ⟨wb, hwb, hqb⟩ := mem_image.mp hb.2.2
          have hwaB : wa ∈ B := hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hwa)
          have hwbB : wb ∈ B := hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hwb)
          have hne_w : wb ≠ wa := fun heq => by
            subst heq
            have h1 : ((a : ℚ) / (q : ℚ)) = ((b : ℚ) / (q : ℚ)) := hqa.symm.trans hqb
            have hq0 : (q : ℚ) ≠ 0 := by positivity
            exact hne (by exact_mod_cast (div_left_inj' hq0).mp h1)
          have hdiv_eq : wb = (k : ℝ) * wa := by
            have h1 := (hW2_spec wa hwa).1; rw [hqa] at h1
            have h2 := (hW2_spec wb hwb).1; rw [hqb] at h2
            push_cast at h1 h2
            have hwa_eq : wa = γ * ((a : ℝ) / q) := (div_eq_iff hγ_pos.ne').mp h1.symm |>.trans (mul_comm _ _)
            have hwb_eq : wb = γ * ((b : ℝ) / q) := (div_eq_iff hγ_pos.ne').mp h2.symm |>.trans (mul_comm _ _)
            rw [hwb_eq, hwa_eq, hk]; push_cast; ring
          exact hB_notN wb hwbB wa hwaB hne_w k hdiv_eq
        have hE_star_sub : E_star ⊆ R_set ×ˢ S_set := fun e he => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          have hpp := mem_product.mp (G₂.E_sub hp)
          exact mem_product.mpr ⟨mem_image_of_mem _ hpp.1, mem_image_of_mem _ hpp.2⟩
        have hE_star_prop : ∀ e ∈ E_star, γ * y < bracket (e.1 : ℝ) (e.2 : ℝ) ∧
            bracket (e.1 : ℝ) (e.2 : ℝ) ≤ 2 * (γ * y) ∧ 1 < LRat (e.1 / e.2) z := by
          intro e he
          obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          have hpp := mem_product.mp (G₂.E_sub hp)
          have hpE : p ∈ E := hG₁_sub.2.2.2 (hG₂_sub.2.2.2 hp)
          have hprop := (mem_filter.mp hpE).2
          have hv_eq : p.1 = γ * (toRatV p.1 : ℝ) := by
            have := (hV2_spec p.1 hpp.1).1; rw [this]; field_simp
          have hw_eq : p.2 = γ * (toRatW p.2 : ℝ) := by
            have := (hW2_spec p.2 hpp.2).1; rw [this]; field_simp
          have hbr_mul : bracket p.1 p.2 = bracket (toRatV p.1 : ℝ) (toRatW p.2 : ℝ) / γ := by
            conv_lhs => rw [hv_eq, hw_eq]
            exact bracket_mul_left hγ_pos
          have hdiv_eq : p.1 / p.2 = ((toRatV p.1 / toRatW p.2 : ℚ) : ℝ) := by
            conv_lhs => rw [hv_eq, hw_eq]
            push_cast; field_simp
          have hex_r : ∃ r : ℚ, (r : ℝ) = p.1 / p.2 := ⟨toRatV p.1 / toRatW p.2, hdiv_eq.symm⟩
          have hL_eq : LReal p.1 p.2 z = LRat (toRatV p.1 / toRatW p.2) z := by
            simp only [LReal, dif_pos hex_r]
            have hch : hex_r.choose = toRatV p.1 / toRatW p.2 :=
              Rat.cast_injective (hex_r.choose_spec.trans hdiv_eq)
            rw [hch]
          refine ⟨?_, ?_, by rw [← hL_eq]; exact hprop.2.2.2.2⟩
          · have h1 := hprop.2.2.1; rw [hbr_mul, lt_div_iff₀ hγ_pos] at h1; linarith
          · have h2 := hprop.2.2.2.1; rw [hbr_mul, div_le_iff₀ hγ_pos] at h2; linarith
        -- Apply `key_proposition_for_rationals` to `G_star` with `x' = x^6`, `y' = γ * y`!
        let G_star : WBGraph ℚ := {
          μ := fun α => if 0 < α then (1 : ℝ) / (α : ℝ) else 1
          μ_pos := fun α => by split_ifs with h; exact div_pos one_pos (by exact_mod_cast h); exact one_pos
          V := R_set, W := S_set, E := E_star, E_sub := hE_star_sub
        }
        have hx6 : 3 ≤ x ^ 6 := by
          have hx2 : 9 ≤ x ^ 2 := by nlinarith
          have hx4 : 81 ≤ x ^ 4 := by nlinarith
          nlinarith
        have hrat_app := hrat_prop hx6 (by nlinarith : 1 ≤ γ * y) hz hR_bnd hS_bnd hR_prim hS_prim hE_star_sub hE_star_prop
        -- Relate `G₂.thetaWeight 3 = G_star.thetaWeight 3 / γ^2`!
        have hG₂_μ : G₂.μ = G.μ := hG₂_sub.1.trans hG₁_sub.1
        have hV_wt : WBGraph.vWeight G₂.μ G₂.V = WBGraph.vWeight G_star.μ G_star.V / γ := by
          rw [hG₂_μ, WBGraph.vWeight, WBGraph.vWeight, sum_image hinjV, sum_div]
          refine sum_congr rfl fun v hv => ?_
          have hv_pos : 0 < v := by linarith [(hB_sub v (hG₁_sub.2.1 (hG₂_sub.2.1 hv))).1]
          have hρ_pos : 0 < toRatV v := lt_of_lt_of_le (by norm_num) (hV2_spec v hv).2.1
          simp only [G, G_star, if_pos hv_pos, if_pos hρ_pos, (hV2_spec v hv).1]
          field_simp
        have hW_wt : WBGraph.vWeight G₂.μ G₂.W = WBGraph.vWeight G_star.μ G_star.W / γ := by
          rw [hG₂_μ, WBGraph.vWeight, WBGraph.vWeight, sum_image hinjW, sum_div]
          refine sum_congr rfl fun w hw => ?_
          have hw_pos : 0 < w := by linarith [(hB_sub w (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hw))).1]
          have hσ_pos : 0 < toRatW w := lt_of_lt_of_le (by norm_num) (hW2_spec w hw).2.1
          simp only [G, G_star, if_pos hw_pos, if_pos hσ_pos, (hW2_spec w hw).1]
          field_simp
        have hinjE : Set.InjOn (fun e : ℝ × ℝ => (toRatV e.1, toRatW e.2)) ↑G₂.E := fun e₁ he₁ e₂ he₂ heq => by
          have hp1 := mem_product.mp (G₂.E_sub he₁); have hp2 := mem_product.mp (G₂.E_sub he₂)
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (hinjV hp1.1 hp2.1 heq.1) (hinjW hp1.2 hp2.2 heq.2)
        have hE_wt : WBGraph.eWeight G₂.μ G₂.E = WBGraph.eWeight G_star.μ G_star.E / γ ^ 2 := by
          rw [hG₂_μ, WBGraph.eWeight, WBGraph.eWeight, sum_image hinjE, sum_div]
          refine sum_congr rfl fun e he => ?_
          have hp := mem_product.mp (G₂.E_sub he)
          have hv_pos : 0 < e.1 := by linarith [(hB_sub e.1 (hG₁_sub.2.1 (hG₂_sub.2.1 hp.1))).1]
          have hw_pos : 0 < e.2 := by linarith [(hB_sub e.2 (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hp.2))).1]
          have hρ_pos : 0 < toRatV e.1 := lt_of_lt_of_le (by norm_num) (hV2_spec e.1 hp.1).2.1
          have hσ_pos : 0 < toRatW e.2 := lt_of_lt_of_le (by norm_num) (hW2_spec e.2 hp.2).2.1
          simp only [G, G_star, if_pos hv_pos, if_pos hw_pos, if_pos hρ_pos, if_pos hσ_pos,
            (hV2_spec e.1 hp.1).1, (hW2_spec e.2 hp.2).1]
          field_simp
        have hGstar_nt : G_star.NonTrivial := by
          obtain ⟨e, he⟩ := hG₂_nt; exact ⟨_, mem_image_of_mem _ he⟩
        have htw_scale : G₂.thetaWeight 3 = G_star.thetaWeight 3 / γ ^ 2 := by
          rw [WBGraph.thetaWeight_eq_div 3 hG₂_nt, WBGraph.thetaWeight_eq_div 3 hGstar_nt]
          rw [hV_wt, hW_wt, hE_wt]
          rw [Real.div_rpow hGstar_nt.eWeight_pos.le (by positivity),
              Real.div_rpow hGstar_nt.vWeight_V_pos.le hγ_pos.le,
              Real.div_rpow hGstar_nt.vWeight_W_pos.le hγ_pos.le]
          have hγ2 : (γ ^ 2) ^ (3 : ℝ) = γ ^ 6 := by
            rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ_pos.le, show (2 : ℕ) * (3 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
          have hγ31 : γ ^ ((3 : ℝ) - 1) = γ ^ 2 := by
            rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
          rw [hγ2, hγ31]
          field_simp [hγ_pos.ne', (Real.rpow_pos_of_pos hGstar_nt.vWeight_V_pos _).ne',
            (Real.rpow_pos_of_pos hGstar_nt.vWeight_W_pos _).ne']
        have hlog6 : Real.log (x ^ 6) = 6 * Real.log x := by rw [Real.log_pow]; norm_num
        rw [htw_scale, div_le_iff₀ (sq_pos_of_pos hγ_pos)]
        calc G_star.thetaWeight 3 ≤ C_rat * (γ * y * Real.log (x ^ 6)) ^ 2 * Real.exp (-4 * z) := hrat_app
          _ = C_rat * 36 * (y * Real.log x) ^ 2 * Real.exp (-4 * z) * γ ^ 2 := by rw [hlog6]; ring
      -- Helper to extract rational height bound from `realHeight (a / b) ≤ ⌊x^3⌋₊`:
      have hrat_of_E : ∀ {a b : ℝ}, (a, b) ∈ E → ∃ r : ℚ, (r : ℝ) = a / b ∧ (ratHeight r : ℝ) ≤ x ^ 3 := fun {a b} hab => by
        have hprop := (mem_filter.mp hab).2
        obtain ⟨r, hr⟩ := hprop.1
        refine ⟨r, hr, ?_⟩
        have hh := hprop.2.1
        have hex : ∃ q : ℚ, (q : ℝ) = a / b := ⟨r, hr⟩
        simp only [realHeight, dif_pos hex] at hh
        have hch : hex.choose = r := Rat.cast_injective (hex.choose_spec.trans hr.symm)
        rw [hch] at hh
        have hle : ratHeight r ≤ ⌊x ^ 3⌋₊ := WithTop.coe_le_coe.mp hh
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      -- Case split: `γ ∈ G₁.W` vs `γ ∈ G₁.V`!
      rcases mem_union.mp hγ_mem with hγV | hγW
      · -- `γ ∈ G₁.V`: use `exists_common_neighbor_left`!
        obtain ⟨G₂, hG₂_sub, hG₂_nt, hG₂_adj, hG₂_nbr, hG₂_tw⟩ :=
          WBGraph.exists_common_neighbor_left (by norm_num : (2 : ℝ) < 4) hG₁_nt hG₁_max hγV
        have hW2_rat : ∀ w ∈ G₂.W, ∃ σ : ℚ, (σ : ℝ) = w / γ ∧ (1 : ℚ) ≤ σ ∧ (ratHeight σ : ℝ) ≤ x ^ 6 := fun w hw => by
          obtain ⟨r, hr, hhr⟩ := hrat_of_E (hG₁_sub.2.2.2 (hG₂_adj w hw))
          have hr_pos : 0 < r := by
            have : (0 : ℝ) < (r : ℝ) := by rw [hr]; exact div_pos hγ_pos (by linarith [(hB_sub w (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hw))).1])
            exact_mod_cast this
          refine ⟨r⁻¹, ?_, ?_, ?_⟩
          · rw [Rat.cast_inv, hr, inv_div]
          · have : (1 : ℝ) ≤ (r⁻¹ : ℚ) := by rw [Rat.cast_inv, hr, inv_div, one_le_div hγ_pos]; exact hγ_le_W w (hG₂_sub.2.2.1 hw)
            exact_mod_cast this
          · rw [ratHeight_inv hr_pos]
            have hx3_ge1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith)
            exact hhr.trans (by nlinarith)
        have hV2_rat : ∀ v ∈ G₂.V, ∃ ρ : ℚ, (ρ : ℝ) = v / γ ∧ (1 : ℚ) ≤ ρ ∧ (ratHeight ρ : ℝ) ≤ x ^ 6 := fun v hv => by
          obtain ⟨w, hw, hvw⟩ := hG₂_nbr v hv
          obtain ⟨r1, hr1, hhr1⟩ := hrat_of_E (hG₁_sub.2.2.2 (hG₂_sub.2.2.2 hvw))
          obtain ⟨r2, hr2, hhr2⟩ := hrat_of_E (hG₁_sub.2.2.2 (hG₂_adj w hw))
          have hr2_pos : 0 < r2 := by
            have : (0 : ℝ) < (r2 : ℝ) := by rw [hr2]; exact div_pos hγ_pos (by linarith [(hB_sub w (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hw))).1])
            exact_mod_cast this
          have hr1_pos : 0 < r1 := by
            have : (0 : ℝ) < (r1 : ℝ) := by
              rw [hr1]; exact div_pos (by linarith [(hB_sub v (hG₁_sub.2.1 (hG₂_sub.2.1 hv))).1])
                (by linarith [(hB_sub w (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hw))).1])
            exact_mod_cast this
          have hw_pos : 0 < w := by linarith [(hB_sub w (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hw))).1]
          refine ⟨r1 * r2⁻¹, ?_, ?_, ?_⟩
          · rw [Rat.cast_mul, Rat.cast_inv, hr1, hr2, inv_div]; field_simp
          · have : (1 : ℝ) ≤ ((r1 * r2⁻¹ : ℚ) : ℝ) := by
              rw [Rat.cast_mul, Rat.cast_inv, hr1, hr2, inv_div]
              have : v / w * (w / γ) = v / γ := by field_simp
              rw [this, one_le_div hγ_pos]; exact hγ_le_V v (hG₂_sub.2.1 hv)
            exact_mod_cast this
          · calc (ratHeight (r1 * r2⁻¹) : ℝ)
                ≤ (ratHeight r1 : ℝ) * (ratHeight r2⁻¹ : ℝ) := by exact_mod_cast ratHeight_mul_le r1 r2⁻¹ hr1_pos (inv_pos.mpr hr2_pos)
              _ = (ratHeight r1 : ℝ) * (ratHeight r2 : ℝ) := by rw [ratHeight_inv hr2_pos]
              _ ≤ x ^ 3 * x ^ 3 := mul_le_mul hhr1 hhr2 (by positivity) (by positivity)
              _ = x ^ 6 := by ring
        calc G.thetaWeight 4 ≤ G₁.thetaWeight 4 := hG₁_tw
          _ ≤ (1 - 1 / (4 : ℝ)) ^ (-(4 : ℝ)) * G₂.thetaWeight 3 := by simpa [show (4 : ℝ) - 1 = 3 by norm_num] using hG₂_tw
          _ ≤ (1 - 1 / (4 : ℝ)) ^ (-(4 : ℝ)) * (C_rat * 36 * (y * Real.log x) ^ 2 * Real.exp (-4 * z)) :=
              mul_le_mul_of_nonneg_left (hreduce G₂ hG₂_sub hG₂_nt hV2_rat hW2_rat) (by positivity)
          _ = K_tw * (y * Real.log x) ^ 2 * Real.exp (-4 * z) := by simp only [K_tw]; ring
      · -- `γ ∈ G₁.W`: use `exists_common_neighbor_right`!
        obtain ⟨G₂, hG₂_sub, hG₂_nt, hG₂_adj, hG₂_nbr, hG₂_tw⟩ :=
          WBGraph.exists_common_neighbor_right (by norm_num : (2 : ℝ) < 4) hG₁_nt hG₁_max hγW
        have hV2_rat : ∀ v ∈ G₂.V, ∃ ρ : ℚ, (ρ : ℝ) = v / γ ∧ (1 : ℚ) ≤ ρ ∧ (ratHeight ρ : ℝ) ≤ x ^ 6 := fun v hv => by
          obtain ⟨r, hr, hhr⟩ := hrat_of_E (hG₁_sub.2.2.2 (hG₂_adj v hv))
          have hx3_ge1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith)
          refine ⟨r, hr, ?_, hhr.trans (by nlinarith)⟩
          have : (1 : ℝ) ≤ (r : ℝ) := by rw [hr, one_le_div hγ_pos]; exact hγ_le_V v (hG₂_sub.2.1 hv)
          exact_mod_cast this
        have hW2_rat : ∀ w ∈ G₂.W, ∃ σ : ℚ, (σ : ℝ) = w / γ ∧ (1 : ℚ) ≤ σ ∧ (ratHeight σ : ℝ) ≤ x ^ 6 := fun w hw => by
          obtain ⟨v, hv, hvw⟩ := hG₂_nbr w hw
          obtain ⟨r1, hr1, hhr1⟩ := hrat_of_E (hG₁_sub.2.2.2 (hG₂_sub.2.2.2 hvw))
          obtain ⟨r2, hr2, hhr2⟩ := hrat_of_E (hG₁_sub.2.2.2 (hG₂_adj v hv))
          have hr1_pos : 0 < r1 := by
            have : (0 : ℝ) < (r1 : ℝ) := by
              rw [hr1]; exact div_pos (by linarith [(hB_sub v (hG₁_sub.2.1 (hG₂_sub.2.1 hv))).1])
                (by linarith [(hB_sub w (hG₁_sub.2.2.1 (hG₂_sub.2.2.1 hw))).1])
            exact_mod_cast this
          have hr2_pos : 0 < r2 := by
            have : (0 : ℝ) < (r2 : ℝ) := by
              rw [hr2]; exact div_pos (by linarith [(hB_sub v (hG₁_sub.2.1 (hG₂_sub.2.1 hv))).1]) hγ_pos
            exact_mod_cast this
          have hv_pos : 0 < v := by linarith [(hB_sub v (hG₁_sub.2.1 (hG₂_sub.2.1 hv))).1]
          refine ⟨r1⁻¹ * r2, ?_, ?_, ?_⟩
          · rw [Rat.cast_mul, Rat.cast_inv, hr1, hr2, inv_div]; field_simp
          · have : (1 : ℝ) ≤ ((r1⁻¹ * r2 : ℚ) : ℝ) := by
              rw [Rat.cast_mul, Rat.cast_inv, hr1, hr2, inv_div]
              have : w / v * (v / γ) = w / γ := by field_simp
              rw [this, one_le_div hγ_pos]; exact hγ_le_W w (hG₂_sub.2.2.1 hw)
            exact_mod_cast this
          · calc (ratHeight (r1⁻¹ * r2) : ℝ)
                ≤ (ratHeight r1⁻¹ : ℝ) * (ratHeight r2 : ℝ) := by exact_mod_cast ratHeight_mul_le r1⁻¹ r2 (inv_pos.mpr hr1_pos) hr2_pos
              _ = (ratHeight r1 : ℝ) * (ratHeight r2 : ℝ) := by rw [ratHeight_inv hr1_pos]
              _ ≤ x ^ 3 * x ^ 3 := mul_le_mul hhr1 hhr2 (by positivity) (by positivity)
              _ = x ^ 6 := by ring
        calc G.thetaWeight 4 ≤ G₁.thetaWeight 4 := hG₁_tw
          _ ≤ (1 - 1 / (4 : ℝ)) ^ (-(4 : ℝ)) * G₂.thetaWeight 3 := by simpa [show (4 : ℝ) - 1 = 3 by norm_num] using hG₂_tw
          _ ≤ (1 - 1 / (4 : ℝ)) ^ (-(4 : ℝ)) * (C_rat * 36 * (y * Real.log x) ^ 2 * Real.exp (-4 * z)) :=
              mul_le_mul_of_nonneg_left (hreduce G₂ hG₂_sub hG₂_nt hV2_rat hW2_rat) (by positivity)
          _ = K_tw * (y * Real.log x) ^ 2 * Real.exp (-4 * z) := by simp only [K_tw]; ring
    -- Step 2: Deduce `λ(E) ≤ K_out * y * exp(-z) * (log x)^2` from `λ(E)^4 / λ(B)^6 ≤ K_tw * (y * log x)^2 * exp(-4z)`!
    rw [WBGraph.thetaWeight_eq_div 4 hG_nt] at htw4
    have hB_wt : WBGraph.vWeight G.μ B ≤ 2 * Real.log x := by
      have heq : WBGraph.vWeight G.μ B = ∑ α ∈ B, (1 : ℝ) / α := by
        simp only [WBGraph.vWeight, G]
        exact sum_congr rfl fun α hα => if_pos (by linarith [(hB_sub α hα).1])
      rw [heq]; exact harmonic_sum_one_spaced_le hx hB_sub hB_sp
    have hden_pos : 0 < WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1) * WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1) :=
      mul_pos (Real.rpow_pos_of_pos hG_nt.vWeight_V_pos _) (Real.rpow_pos_of_pos hG_nt.vWeight_W_pos _)
    have hE4_le : WBGraph.eWeight G.μ E ^ (4 : ℝ) ≤ (K_out * y * Real.exp (-z) * (Real.log x) ^ 2) ^ (4 : ℝ) := by
      rw [div_le_iff₀ hden_pos] at htw4
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hden_le : WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1) * WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1) ≤
          64 * (Real.log x) ^ 6 := by
        have h1 : WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1) = WBGraph.vWeight G.μ B ^ 3 := by
          rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
        rw [h1]
        have hnn := WBGraph.vWeight_nonneg G.μ_pos B
        have hpow3 : WBGraph.vWeight G.μ B ^ 3 ≤ (2 * Real.log x) ^ 3 := pow_le_pow_left₀ hnn hB_wt 3
        calc WBGraph.vWeight G.μ B ^ 3 * WBGraph.vWeight G.μ B ^ 3
            ≤ (2 * Real.log x) ^ 3 * (2 * Real.log x) ^ 3 := mul_le_mul hpow3 hpow3 (pow_nonneg hnn 3) (by positivity)
          _ = 64 * (Real.log x) ^ 6 := by ring
      have h1 : WBGraph.eWeight G.μ E ^ (4 : ℝ) ≤
          (64 * K_tw) * y ^ 4 * Real.exp (-4 * z) * (Real.log x) ^ 8 := by
        have hy24 : y ^ 2 ≤ y ^ 4 := by
          have : 1 ≤ y ^ 2 := by nlinarith
          nlinarith
        calc WBGraph.eWeight G.μ E ^ (4 : ℝ)
            ≤ K_tw * (y * Real.log x) ^ 2 * Real.exp (-4 * z) *
                (WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1) * WBGraph.vWeight G.μ B ^ ((4 : ℝ) - 1)) := htw4
          _ ≤ K_tw * (y * Real.log x) ^ 2 * Real.exp (-4 * z) * (64 * (Real.log x) ^ 6) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = 64 * K_tw * y ^ 2 * Real.exp (-4 * z) * (Real.log x) ^ 8 := by ring
          _ ≤ 64 * K_tw * y ^ 4 * Real.exp (-4 * z) * (Real.log x) ^ 8 := by gcongr
      refine h1.trans_eq ?_
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, mul_pow, mul_pow]
      have hK4 : K_out ^ 4 = 64 * K_tw := by
        simp only [K_out]
        rw [← Real.rpow_natCast ((64 * K_tw) ^ _), ← Real.rpow_mul (by positivity : 0 ≤ 64 * K_tw)]
        norm_num
      have hexp4 : Real.exp (-z) ^ 4 = Real.exp (-4 * z) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hK4, hexp4]; ring
    have htake := Real.rpow_le_rpow (Real.rpow_nonneg (WBGraph.eWeight_nonneg G.μ_pos E) _) hE4_le (show 0 ≤ 1 / (4 : ℝ) by norm_num)
    rwa [← Real.rpow_mul (WBGraph.eWeight_nonneg G.μ_pos E), ← Real.rpow_mul (by positivity),
         show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at htake
  · have hemp : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG_nt
    dsimp only [G]
    rw [hemp, WBGraph.eWeight, sum_empty]
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity

end Erdos143
