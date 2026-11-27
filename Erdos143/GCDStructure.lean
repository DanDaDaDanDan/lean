import Erdos143.GCDGraphs

/-!
# GCD Graph Structure & Second Iteration Propositions (Sections 8 & 9 of KLL25)

Proves:
- `structure_step_prop` (Proposition 6.3 / `prop:StructureStep`, Section 8)
- `main_lemma_structured` (Lemma 9.1 / `lem:MainLem2`, Section 9)
- `iteration_step_2_denominators` (Proposition 6.4 / `prop:IterationStep2-denominators`, Section 9)
-/

namespace Erdos143

open Finset Real
open scoped Classical

namespace GCDGraph

/-! ### Helper Inequalities for Sections 8 & 9 -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (mem_union_left _ (mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_of_nonneg fun x _ => hf x).trans (add_le_add le_rfl ih)

/-- Weighted AM-GM / concavity inequality: `(1 - t)^r ≤ 1 - r * t` for `0 ≤ t ≤ 1`, `0 ≤ r ≤ 1`. -/
lemma one_sub_rpow_le_one_sub_mul {t r : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - t) ^ r ≤ 1 - r * t := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · simp
  have hgm := Real.geom_mean_le_arith_mean2_weighted hr0 (sub_nonneg.mpr hr1)
    (sub_nonneg.mpr ht1) zero_le_one (add_sub_cancel r 1)
  rw [Real.one_rpow, mul_one] at hgm
  linarith

/-- Elementary telescoping bound: `∑_{p ∈ S} p^{-(1+c)} ≤ 2 / (c * x^c)` for any finite set `S`
of integers `> x ≥ 2` and `0 < c ≤ 1`. -/
lemma sum_rpow_neg_one_add_le {S : Finset ℕ} {x c : ℝ} (hx : 2 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hS : ∀ n ∈ S, x < (n : ℝ)) :
    ∑ n ∈ S, (n : ℝ) ^ (-(1 + c)) ≤ 2 / (c * x ^ c) := by
  set M := S.sup id
  set N₀ := ⌊x⌋₊
  have hN₀_ge2 : 2 ≤ N₀ := Nat.le_floor hx
  have hsub : S ⊆ Icc (N₀ + 1) M := fun n hn => by
    refine mem_Icc.mpr ⟨?_, le_sup (f := id) hn⟩
    have hgt : x < (n : ℝ) := hS n hn
    have hfl : (N₀ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have : (N₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfl hgt
    exact_mod_cast this
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(1 + c)) ≤ (1 / c) * (((n : ℝ) - 1) ^ (-c) - (n : ℝ) ^ (-c)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1 : (1 - 1 / (n : ℝ)) ^ c ≤ 1 - c / n := by
      have h := one_sub_rpow_le_one_sub_mul (t := 1 / (n : ℝ)) (r := c) (by positivity)
        (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ)) hn_pos.le) hc0.le hc1
      rwa [mul_one_div] at h
    have h2 : (((n : ℝ) - 1) / n) ^ c ≤ 1 - c / n := by
      have : ((n : ℝ) - 1) / n = 1 - 1 / (n : ℝ) := by field_simp
      rwa [this]
    rw [Real.div_rpow hn1_pos.le hn_pos.le] at h2
    have h3 : (n : ℝ) ^ (-c) ≤ ((n : ℝ) - 1) ^ (-c) * (1 - c / n) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hn1_pos (-c)).le
      rw [Real.rpow_neg hn1_pos.le] at hmul ⊢
      rw [Real.rpow_neg hn_pos.le]
      have hlhs : (((n : ℝ) - 1) ^ c)⁻¹ * (((n : ℝ) - 1) ^ c / (n : ℝ) ^ c) = ((n : ℝ) ^ c)⁻¹ := by
        field_simp [(Real.rpow_pos_of_pos hn1_pos c).ne']
      rwa [hlhs] at hmul
    have h4 : c * (n : ℝ) ^ (-(1 + c)) ≤ ((n : ℝ) - 1) ^ (-c) - (n : ℝ) ^ (-c) := by
      have hle : (n : ℝ) ^ (-c) ≤ ((n : ℝ) - 1) ^ (-c) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le,
            inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos c) (Real.rpow_pos_of_pos hn1_pos c)]
        exact Real.rpow_le_rpow hn1_pos.le (by linarith) hc0.le
      have hpow : (n : ℝ) ^ (-(1 + c)) = (n : ℝ) ^ (-c) / n := by
        rw [show -(1 + c) = -c - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one]
      have h5 : c * ((n : ℝ) ^ (-c) / n) ≤ ((n : ℝ) - 1) ^ (-c) * (c / n) := by
        have h6 := mul_le_mul_of_nonneg_right hle (div_nonneg hc0.le hn_pos.le)
        have h7 : c * ((n : ℝ) ^ (-c) / n) = (n : ℝ) ^ (-c) * (c / n) := by ring
        linarith
      rw [hpow]; linarith
    rw [one_div_mul_eq_div, le_div_iff₀ hc0]; linarith
  have htel : ∀ K : ℕ, 2 ≤ K →
      ∑ n ∈ Icc (N₀ + 1) K, (((n : ℝ) - 1) ^ (-c) - (n : ℝ) ^ (-c)) ≤ (N₀ : ℝ) ^ (-c) := by
    intro K _
    rcases lt_or_ge K (N₀ + 1) with hlt | hge
    · rw [Icc_eq_empty_of_lt hlt, sum_empty]; positivity
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
      rw [hm]
      have hsum : ∀ j : ℕ,
          ∑ n ∈ Icc (N₀ + 1) (j + (N₀ + 1)), (((n : ℝ) - 1) ^ (-c) - (n : ℝ) ^ (-c)) =
          (N₀ : ℝ) ^ (-c) - ((j + (N₀ + 1) : ℕ) : ℝ) ^ (-c) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show j + 1 + (N₀ + 1) = (j + (N₀ + 1)) + 1 by omega,
              sum_Icc_succ_top (by omega : N₀ + 1 ≤ j + (N₀ + 1) + 1), ih]
          have : (((j + (N₀ + 1) + 1 : ℕ) : ℝ) - 1) = ((j + (N₀ + 1) : ℕ) : ℝ) := by push_cast; ring
          rw [this]; ring
      rw [hsum m]
      have : 0 ≤ ((m + (N₀ + 1) : ℕ) : ℝ) ^ (-c) := by positivity
      linarith
  have hN₀_ge_half : x / 2 ≤ (N₀ : ℝ) := by
    have hlt : x < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀_ge2
    linarith
  have hN₀_pow : (N₀ : ℝ) ^ (-c) ≤ 2 / x ^ c := by
    rw [Real.rpow_neg (by positivity), ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) c) (Real.rpow_pos_of_pos (by linarith) c)]
    have h1 : x ^ c ≤ 2 ^ c * (N₀ : ℝ) ^ c := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hc0.le
    have h2c : (2 : ℝ) ^ c ≤ 2 := by
      calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
        _ = 2 := Real.rpow_one 2
    nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N₀) c]
  calc ∑ n ∈ S, (n : ℝ) ^ (-(1 + c))
      ≤ ∑ n ∈ Icc (N₀ + 1) M, (n : ℝ) ^ (-(1 + c)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ n ∈ Icc (N₀ + 1) M, (1 / c) * (((n : ℝ) - 1) ^ (-c) - (n : ℝ) ^ (-c)) :=
        sum_le_sum fun n hn => hstep n (by have := (mem_Icc.mp hn).1; omega)
    _ = (1 / c) * ∑ n ∈ Icc (N₀ + 1) M, (((n : ℝ) - 1) ^ (-c) - (n : ℝ) ^ (-c)) := (mul_sum _ _ _).symm
    _ ≤ (1 / c) * (N₀ : ℝ) ^ (-c) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases lt_or_ge M 2 with hM | hM
        · rw [Icc_eq_empty_of_lt (by omega), sum_empty]; positivity
        · exact htel M hM
    _ ≤ (1 / c) * (2 / x ^ c) := mul_le_mul_of_nonneg_left hN₀_pow (by positivity)
    _ = 2 / (c * x ^ c) := by ring

/-- Key bound used in both Section 8 (`eq:NoBadEdges4`) and Section 9 (Case 2a & 2b):
If `G` is maximal and non-trivial, `p ∈ R^♯(G)` with `p > C₆`, and `k` is the majority valuation
(`α_k, β_k ≥ 1 - C₂/p`), then edges outside the 5-star centered at `k` have total weight `≤ μ(E)/p^{1+τ/4}`. -/
lemma bad_edges_outside_star_le {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    (hmax : G.IsMaximal P.θ) {p : ℕ} (hp : p ∈ G.RSharp P) (hp_C₆ : P.C₆ < (p : ℝ))
    {k : ℤ}
    (hV : 1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V)
    (hW : 1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W) :
    let E_star := G.G.E.filter fun e =>
      (padicValRatInt p e.1 - k, padicValRatInt p e.2 - k) ∈
        ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))
    WBGraph.eWeight G.G.μ (G.G.E \ E_star) ≤ WBGraph.eWeight G.G.μ G.G.E / (p : ℝ) ^ (1 + P.τ / 4) := by
  intro E_star
  have hpR : p ∈ G.R := (mem_filter.mp hp).1
  have hpp := (mem_R_iff.mp hpR).1
  have hp_not := (mem_R_iff.mp hpR).2.1
  have hno_asym := (mem_filter.mp hp).2.2 hpp hp_not
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hV_pos := hG.vWeight_V_pos
  have hW_pos := hG.vWeight_W_pos
  have hE_pos := hG.eWeight_pos
  have hC₂_pos : 0 < P.C₂ := by linarith [P.C₂_ge]
  have hp_C₄ : P.C₄ < (p : ℝ) ^ 1 := by rw [pow_one]; exact lt_of_le_of_lt P.C₆_ge_C₄ hp_C₆
  -- Set A = V \ V_{p^k}, B = W \ W_{p^k}
  set A := G.G.V \ G.Vp p k
  set B := G.G.W \ G.Wp p k
  have hA_w : WBGraph.vWeight G.G.μ A ≤ (P.C₂ / p) * WBGraph.vWeight G.G.μ G.G.V := by
    have hsplit : WBGraph.vWeight G.G.μ G.G.V = WBGraph.vWeight G.G.μ A + WBGraph.vWeight G.G.μ (G.Vp p k) := by
      simp only [WBGraph.vWeight, A, Vp]; rw [sum_sdiff (filter_subset _ _)]
    have h1 := (le_div_iff₀ hV_pos).mp hV
    linarith
  have hB_w : WBGraph.vWeight G.G.μ B ≤ (P.C₂ / p) * WBGraph.vWeight G.G.μ G.G.W := by
    have hsplit : WBGraph.vWeight G.G.μ G.G.W = WBGraph.vWeight G.G.μ B + WBGraph.vWeight G.G.μ (G.Wp p k) := by
      simp only [WBGraph.vWeight, B, Wp]; rw [sum_sdiff (filter_subset _ _)]
    have h1 := (le_div_iff₀ hW_pos).mp hW
    linarith
  -- Bound 1: `μ(E(A, B)) ≤ μ(E) / (2 * p^{1 + τ/4})` by Lemma 5.9 (`smallSet_edges`)
  have hη_le1 : P.C₂ / p ≤ 1 := (div_le_one hp_pos).mpr (lt_of_le_of_lt P.C₆_ge_C₂ hp_C₆).le
  have hAB : WBGraph.eWeight G.G.μ (G.G.inducedEdges A B) ≤
      WBGraph.eWeight G.G.μ G.G.E / (2 * (p : ℝ) ^ (1 + P.τ / 4)) := by
    have hsm := hmax.smallSet_edges (by linarith [P.θ_gt_two]) (div_pos hC₂_pos hp_pos) hη_le1 hG
      sdiff_subset sdiff_subset hA_w hB_w
    have hexp_ge : 1 + P.τ / 2.01 ≤ 2 - 2 / P.θ := by
      have h1 : 2 - 2 / P.θ = 1 + P.τ / P.θ := by
        simp only [GCDParams.τ]; field_simp [show P.θ ≠ 0 by linarith [P.θ_gt_two]]; ring
      rw [h1]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left P.τ_pos.le (by linarith [P.θ_gt_two]) P.θ_lt.le)
    have hpow_le : (P.C₂ / p) ^ (2 - 2 / P.θ) ≤ 1 / (2 * (p : ℝ) ^ (1 + P.τ / 4)) := by
      calc (P.C₂ / p) ^ (2 - 2 / P.θ)
          ≤ (P.C₂ / p) ^ (1 + P.τ / 2.01) :=
            Real.rpow_le_rpow_of_exponent_ge (div_pos hC₂_pos hp_pos) hη_le1 hexp_ge
        _ = (P.C₂ ^ (1 + P.τ / 2.01) / (p : ℝ) ^ (P.τ / 2.01 - P.τ / 4)) * (1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
            rw [Real.div_rpow hC₂_pos.le hp_pos.le]
            have hadd : (p : ℝ) ^ (P.τ / 2.01 - P.τ / 4) * (p : ℝ) ^ (1 + P.τ / 4) = (p : ℝ) ^ (1 + P.τ / 2.01) := by
              rw [← Real.rpow_add hp_pos]; congr 1; ring
            rw [← hadd]; field_simp
        _ ≤ (1 / 2) * (1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) (by norm_num)]
            have hC₂_pow : P.C₂ ^ (1 + P.τ / 2.01) ≤ P.C₂ ^ (1.1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by
                have hτ := P.τ_lt
                have h201 : (2.01 : ℝ) = 201 / 100 := by norm_num
                have h11 : (1.1 : ℝ) = 11 / 10 := by norm_num
                rw [h201, h11]; linarith)
            have hp_pow : P.C₂ ^ (2 : ℝ) ≤ (p : ℝ) ^ (P.τ / 2.01 - P.τ / 4) := by
              have hτ_pos := P.τ_pos
              have hdiff : P.τ / 5 ≤ P.τ / 2.01 - P.τ / 4 := by
                have h201 : (2.01 : ℝ) = 201 / 100 := by norm_num
                rw [h201]; linarith
              have h1 : P.C₂ ^ (10 / P.τ) ≤ p := P.C₆_ge_C₂_pow.trans hp_C₆.le
              calc P.C₂ ^ (2 : ℝ) = (P.C₂ ^ (10 / P.τ)) ^ (P.τ / 5) := by
                    rw [← Real.rpow_mul hC₂_pos.le]; congr 1; field_simp [hτ_pos.ne']; norm_num
                _ ≤ (p : ℝ) ^ (P.τ / 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
                _ ≤ (p : ℝ) ^ (P.τ / 2.01 - P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge, hp_C₆, P.C₆_ge_C₂]) hdiff
            have h2C₂ : 2 * P.C₂ ^ (1.1 : ℝ) ≤ P.C₂ ^ (2 : ℝ) := by
              have hsq : P.C₂ ^ (2 : ℝ) = P.C₂ ^ (0.9 : ℝ) * P.C₂ ^ (1.1 : ℝ) := by
                rw [← Real.rpow_add hC₂_pos]; norm_num
              have h09 : (2 : ℝ) ≤ P.C₂ ^ (0.9 : ℝ) := by
                have h10 : (10 : ℝ) ^ (0.9 : ℝ) ≤ P.C₂ ^ (0.9 : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) (by linarith [P.C₂_ge]) (by norm_num)
                have h2 : (2 : ℝ) ^ 10 ≤ ((10 : ℝ) ^ (0.9 : ℝ)) ^ 10 := by
                  rw [← Real.rpow_natCast ((10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
                exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2).trans h10
              rw [hsq]
              exact mul_le_mul_of_nonneg_right h09 (by positivity)
            linarith
        _ = 1 / (2 * (p : ℝ) ^ (1 + P.τ / 4)) := by ring
    calc WBGraph.eWeight G.G.μ (G.G.inducedEdges A B)
        ≤ (P.C₂ / p) ^ (2 - 2 / P.θ) * WBGraph.eWeight G.G.μ G.G.E := hsm
      _ ≤ (1 / (2 * (p : ℝ) ^ (1 + P.τ / 4))) * WBGraph.eWeight G.G.μ G.G.E :=
          mul_le_mul_of_nonneg_right hpow_le hE_pos.le
      _ = WBGraph.eWeight G.G.μ G.G.E / (2 * (p : ℝ) ^ (1 + P.τ / 4)) := by ring
  -- Bound 2 & 3: unbalanced edges by Lemmas 7.2 & 7.3 with `r = 1`
  have hRight : ∑ l ∈ (G.valSupport p).filter (fun l => 2 ≤ (l - k).natAbs),
      WBGraph.eWeight G.G.μ (G.Ep p k l) ≤ WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) := by
    rcases unbalanced_edges_right (P := P) hG hpR le_rfl hp_C₄ k hW with ⟨l, hlk, hq⟩ | hle
    · exfalso
      have hne : k ≠ l := by omega
      linarith [hno_asym k l hne]
    · exact hle
  have hLeft : ∑ i ∈ (G.valSupport p).filter (fun i => 2 ≤ (i - k).natAbs),
      WBGraph.eWeight G.G.μ (G.Ep p i k) ≤ WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) := by
    rcases unbalanced_edges_left (P := P) hG hpR le_rfl hp_C₄ k hV with ⟨i, hik, hq⟩ | hle
    · exfalso
      have hne : i ≠ k := by omega
      linarith [hno_asym i k hne]
    · exact hle
  -- Cover `G.G.E \ E_star` by `inducedEdges A B ∪ (⋃_{|l-k| ≥ 2} E_{p^k, p^l}) ∪ (⋃_{|i-k| ≥ 2} E_{p^i, p^k})`
  set U_R := ((G.valSupport p).filter (fun l => 2 ≤ (l - k).natAbs)).biUnion (fun l => G.Ep p k l)
  set U_L := ((G.valSupport p).filter (fun i => 2 ≤ (i - k).natAbs)).biUnion (fun i => G.Ep p i k)
  have hcover : G.G.E \ E_star ⊆ G.G.inducedEdges A B ∪ (U_R ∪ U_L) := by
    intro e he
    rw [mem_sdiff] at he
    have heE : e ∈ G.G.E := he.1
    have hnot : ¬ (padicValRatInt p e.1 - k, padicValRatInt p e.2 - k) ∈
        ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ)) := fun h =>
      he.2 (mem_filter.mpr ⟨heE, h⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or] at hnot
    have hp_e := mem_product.mp (G.G.E_sub heE)
    by_cases h1 : padicValRatInt p e.1 = k
    · by_cases h2 : padicValRatInt p e.2 = k
      · exact absurd ⟨by omega, by omega⟩ hnot.2.2.1
      · have hge2 : 2 ≤ (padicValRatInt p e.2 - k).natAbs := by
          by_contra hlt; push Not at hlt
          have hcase : padicValRatInt p e.2 - k = -1 ∨ padicValRatInt p e.2 - k = 1 := by omega
          rcases hcase with hc | hc
          · exact hnot.2.1 ⟨by omega, hc⟩
          · exact hnot.2.2.2.1 ⟨by omega, hc⟩
        refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨padicValRatInt p e.2, ?_, ?_⟩))
        · exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hp_e.2), hge2⟩
        · exact mem_inter.mpr ⟨heE, mem_product.mpr ⟨mem_filter.mpr ⟨hp_e.1, h1⟩, mem_filter.mpr ⟨hp_e.2, rfl⟩⟩⟩
    · by_cases h2 : padicValRatInt p e.2 = k
      · have hge2 : 2 ≤ (padicValRatInt p e.1 - k).natAbs := by
          by_contra hlt; push Not at hlt
          have hcase : padicValRatInt p e.1 - k = -1 ∨ padicValRatInt p e.1 - k = 1 := by omega
          rcases hcase with hc | hc
          · exact hnot.1 ⟨hc, by omega⟩
          · exact hnot.2.2.2.2 ⟨hc, by omega⟩
        refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨padicValRatInt p e.1, ?_, ?_⟩))
        · exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hp_e.1), hge2⟩
        · exact mem_inter.mpr ⟨heE, mem_product.mpr ⟨mem_filter.mpr ⟨hp_e.1, rfl⟩, mem_filter.mpr ⟨hp_e.2, h2⟩⟩⟩
      · refine mem_union_left _ (mem_inter.mpr ⟨heE, mem_product.mpr ?_⟩)
        exact ⟨mem_sdiff.mpr ⟨hp_e.1, fun hm => h1 (mem_filter.mp hm).2⟩,
               mem_sdiff.mpr ⟨hp_e.2, fun hm => h2 (mem_filter.mp hm).2⟩⟩
  have hew_nn : ∀ e : ℚ × ℚ, 0 ≤ G.G.μ e.1 * G.G.μ e.2 := fun e => mul_nonneg (G.G.μ_pos e.1).le (G.G.μ_pos e.2).le
  have hU_R : WBGraph.eWeight G.G.μ U_R ≤ ∑ l ∈ (G.valSupport p).filter (fun l => 2 ≤ (l - k).natAbs),
      WBGraph.eWeight G.G.μ (G.Ep p k l) := sum_biUnion_le_of_nonneg hew_nn
  have hU_L : WBGraph.eWeight G.G.μ U_L ≤ ∑ i ∈ (G.valSupport p).filter (fun i => 2 ≤ (i - k).natAbs),
      WBGraph.eWeight G.G.μ (G.Ep p i k) := sum_biUnion_le_of_nonneg hew_nn
  have htot : WBGraph.eWeight G.G.μ (G.G.E \ E_star) ≤
      WBGraph.eWeight G.G.μ (G.G.inducedEdges A B) + WBGraph.eWeight G.G.μ U_R + WBGraph.eWeight G.G.μ U_L := by
    calc WBGraph.eWeight G.G.μ (G.G.E \ E_star)
        ≤ WBGraph.eWeight G.G.μ (G.G.inducedEdges A B ∪ (U_R ∪ U_L)) := WBGraph.eWeight_mono G.G.μ_pos hcover
      _ ≤ WBGraph.eWeight G.G.μ (G.G.inducedEdges A B) + WBGraph.eWeight G.G.μ (U_R ∪ U_L) :=
          sum_union_le_of_nonneg fun e _ => hew_nn e
      _ ≤ WBGraph.eWeight G.G.μ (G.G.inducedEdges A B) + (WBGraph.eWeight G.G.μ U_R + WBGraph.eWeight G.G.μ U_L) := by
          have hsu := sum_union_le_of_nonneg (s₁ := U_R) (s₂ := U_L) (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
          change WBGraph.eWeight G.G.μ (U_R ∪ U_L) ≤ WBGraph.eWeight G.G.μ U_R + WBGraph.eWeight G.G.μ U_L at hsu
          linarith
      _ = _ := by ring
  have hsum_d : WBGraph.eWeight G.G.μ G.G.E / (2 * (p : ℝ) ^ (1 + P.τ / 4)) +
      WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) +
      WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) =
      WBGraph.eWeight G.G.μ G.G.E / (p : ℝ) ^ (1 + P.τ / 4) := by ring
  linarith

/-! ### Section 8: Proposition 6.3 (`prop:StructureStep`) -/

set_option maxHeartbeats 800000 in
/-- Proposition 6.3 (`prop:StructureStep`, Section 8 of KLL25):
When `G` is maximal, non-trivial, `R(G) ⊆ {p > C₆}`, and `R^♭(G) = ∅`, we can pass to a
maximal structured GCD subgraph `G'` with the same `(P, f, g)`, quality `≥ q(G)/2`, and
edgewise bound `∑_{p ∈ v/w, p ∈ R(G)} a_p ≤ C₈ * ∑_{p ∈ R(G)} a_p / p` (stated for `n = 1`
as used in Section 6; note the proof works identically for any `n`). -/
theorem structure_step_prop {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    (hmax : G.IsMaximal P.θ) (hR_big : ∀ p ∈ G.R, P.C₆ < (p : ℝ)) (hflat : G.RFlat P = ∅)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    ∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧
      G'.NonTrivial ∧ G'.IsMaximal P.θ ∧ G'.IsStructured ∧
      (∀ e ∈ G'.G.E, ∑ p ∈ G.R.filter (fun p => p ∈ ratPrimeFactors (e.1 / e.2)), a p ≤
        P.C₈ * ∑ p ∈ G.R, a p / p) ∧
      G.quality P.θ / 2 ≤ G'.quality P.θ := by
  have hE_pos := hG.eWeight_pos
  have hV_pos := hG.vWeight_V_pos
  have hW_pos := hG.vWeight_W_pos
  have hR_sharp : ∀ p ∈ G.R, p ∈ G.RSharp P := fun p hp => by
    by_contra hnot
    have hmem : p ∈ G.RFlat P := mem_sdiff.mpr ⟨hp, hnot⟩
    rw [hflat] at hmem; exact notMem_empty _ hmem
  -- For each `p ∈ G.R`, choose its majority valuation `k_p`
  let kp : ℕ → ℤ := fun p =>
    if h : p ∈ G.R then (mem_filter.mp (hR_sharp p h)).2.1.choose else 0
  have hkp_V : ∀ p, (hp : p ∈ G.R) →
      1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Vp p (kp p)) / WBGraph.vWeight G.G.μ G.G.V := fun p hp => by
    simp only [kp, dif_pos hp]; exact (mem_filter.mp (hR_sharp p hp)).2.1.choose_spec.1
  have hkp_W : ∀ p, (hp : p ∈ G.R) →
      1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Wp p (kp p)) / WBGraph.vWeight G.G.μ G.G.W := fun p hp => by
    simp only [kp, dif_pos hp]; exact (mem_filter.mp (hR_sharp p hp)).2.1.choose_spec.2
  let E_star_p : ℕ → Finset (ℚ × ℚ) := fun p =>
    G.G.E.filter fun e =>
      (padicValRatInt p e.1 - kp p, padicValRatInt p e.2 - kp p) ∈
        ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))
  set E_star : Finset (ℚ × ℚ) := G.G.E.filter fun e => ∀ p ∈ G.R, e ∈ E_star_p p
  -- Step 1: `μ(E \ E*) ≤ μ(E) / 100`
  have hbad_tot : WBGraph.eWeight G.G.μ (G.G.E \ E_star) ≤ WBGraph.eWeight G.G.μ G.G.E / 100 := by
    have hcov : G.G.E \ E_star ⊆ G.R.biUnion (fun p => G.G.E \ E_star_p p) := fun e he => by
      rw [mem_sdiff, mem_filter] at he
      have hnot : ¬ ∀ p ∈ G.R, e ∈ E_star_p p := fun hall => he.2 ⟨he.1, hall⟩
      push Not at hnot
      obtain ⟨p, hp, hpe⟩ := hnot
      exact mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨he.1, hpe⟩⟩
    have hew_nn : ∀ e : ℚ × ℚ, 0 ≤ G.G.μ e.1 * G.G.μ e.2 := fun e => mul_nonneg (G.G.μ_pos e.1).le (G.G.μ_pos e.2).le
    have hsum_p : ∑ p ∈ G.R, (p : ℝ) ^ (-(1 + P.τ / 4)) ≤ 1 / 100 := by
      have h1 := sum_rpow_neg_one_add_le (S := G.R) (x := P.C₆) (c := P.τ / 4)
        (by linarith [P.C₆_ge_C₂, P.C₂_ge]) (by linarith [P.τ_pos]) (by linarith [P.τ_lt]) hR_big
      have hC₆_pos : 0 < P.C₆ := by linarith [P.C₆_ge_C₂, P.C₂_ge]
      have hC₂_pos : 0 < P.C₂ := by linarith [P.C₂_ge]
      have hτ_pos := P.τ_pos
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      -- Need `200 ≤ (τ/4) * C₆^(τ/4)`, i.e., `800 / τ ≤ C₆^(τ/4)`
      have hC₆_pow : P.C₂ ^ (2 : ℝ) ≤ P.C₆ ^ (P.τ / 4) := by
        calc P.C₂ ^ (2 : ℝ) ≤ P.C₂ ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by norm_num)
          _ = (P.C₂ ^ (10 / P.τ)) ^ (P.τ / 4) := by
              rw [← Real.rpow_mul hC₂_pos.le]; congr 1; field_simp [hτ_pos.ne']; norm_num
          _ ≤ P.C₆ ^ (P.τ / 4) := Real.rpow_le_rpow (by positivity) P.C₆_ge_C₂_pow (by positivity)
      have hC₂_τ : 800 / P.τ ≤ P.C₂ ^ (2 : ℝ) := by
        have hC₁ : 800 / P.τ ≤ P.C₁ := by
          simp only [GCDParams.C₁]; exact div_le_div_of_nonneg_right (by norm_num) hτ_pos.le
        have hC₂_big : P.C₁ ≤ P.C₂ := by
          simp only [GCDParams.C₂]
          have h1 := P.C₁_ge; have h2 := P.hM
          have hcub : P.C₁ ≤ P.C₁ ^ 3 := by nlinarith [sq_nonneg P.C₁]
          nlinarith
        have hsq : P.C₂ ≤ P.C₂ ^ (2 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one P.C₂]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by norm_num)
        linarith
      have h800 : 800 / P.τ ≤ P.C₆ ^ (P.τ / 4) := hC₂_τ.trans hC₆_pow
      rw [div_le_iff₀ hτ_pos] at h800
      linarith
    calc WBGraph.eWeight G.G.μ (G.G.E \ E_star)
        ≤ WBGraph.eWeight G.G.μ (G.R.biUnion fun p => G.G.E \ E_star_p p) := WBGraph.eWeight_mono G.G.μ_pos hcov
      _ ≤ ∑ p ∈ G.R, WBGraph.eWeight G.G.μ (G.G.E \ E_star_p p) := sum_biUnion_le_of_nonneg hew_nn
      _ ≤ ∑ p ∈ G.R, WBGraph.eWeight G.G.μ G.G.E / (p : ℝ) ^ (1 + P.τ / 4) :=
          sum_le_sum fun p hp => bad_edges_outside_star_le hG hmax (hR_sharp p hp) (hR_big p hp) (hkp_V p hp) (hkp_W p hp)
      _ = WBGraph.eWeight G.G.μ G.G.E * ∑ p ∈ G.R, (p : ℝ) ^ (-(1 + P.τ / 4)) := by
          rw [mul_sum]; refine sum_congr rfl fun p hp => ?_
          rw [Real.rpow_neg (by exact_mod_cast (mem_R_iff.mp hp).1.pos.le), div_eq_mul_inv]
      _ ≤ WBGraph.eWeight G.G.μ G.G.E * (1 / 100) := mul_le_mul_of_nonneg_left hsum_p hE_pos.le
      _ = WBGraph.eWeight G.G.μ G.G.E / 100 := by ring
  have hE_star_sub : E_star ⊆ G.G.E := filter_subset _ _
  have hE_star_ge : (99 / 100 : ℝ) * WBGraph.eWeight G.G.μ G.G.E ≤ WBGraph.eWeight G.G.μ E_star := by
    have hsplit : WBGraph.eWeight G.G.μ G.G.E = WBGraph.eWeight G.G.μ (G.G.E \ E_star) + WBGraph.eWeight G.G.μ E_star := by
      simp only [WBGraph.eWeight]; rw [sum_sdiff hE_star_sub]
    linarith
  have hE_star_pos : 0 < WBGraph.eWeight G.G.μ E_star := by linarith
  -- Step 2: Average of `A(v/w) = ∑_{p ∈ v/w, p ∈ R(G)} a_p` over `E*`
  let A_fn : ℚ × ℚ → ℝ := fun e => ∑ p ∈ G.R.filter (fun p => p ∈ ratPrimeFactors (e.1 / e.2)), a p
  have havg : ∑ e ∈ E_star, G.G.μ e.1 * G.G.μ e.2 * A_fn e ≤
      (P.C₈ / 20) * (∑ p ∈ G.R, a p / p) * WBGraph.eWeight G.G.μ E_star := by
    -- Swap sums: `∑_{e ∈ E*} μ(e) A(e) = ∑_{p ∈ R} a_p * μ({e ∈ E* : p ∈ e.1 / e.2})`
    have hswap : ∑ e ∈ E_star, G.G.μ e.1 * G.G.μ e.2 * A_fn e =
        ∑ p ∈ G.R, a p * WBGraph.eWeight G.G.μ (E_star.filter fun e => p ∈ ratPrimeFactors (e.1 / e.2)) := by
      simp only [A_fn, WBGraph.eWeight, mul_sum]
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hswap]
    have hp_edge_bound : ∀ p ∈ G.R,
        WBGraph.eWeight G.G.μ (E_star.filter fun e => p ∈ ratPrimeFactors (e.1 / e.2)) ≤
        (P.C₈ / (20 * p)) * WBGraph.eWeight G.G.μ E_star := by
      intro p hp
      have hpp := (mem_R_iff.mp hp).1
      have hp_not := (mem_R_iff.mp hp).2.1
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hno_asym := (mem_filter.mp (hR_sharp p hp)).2.2 hpp hp_not
      set k := kp p
      -- For any `i, j` with `|i - j| = 1` and `{i, j} ∋ k`: `μ(E_{p^i, p^j}) ≤ (C₈ / (100 * p)) * μ(E)`
      have hpair : ∀ i j : ℤ, (i - j).natAbs = 1 → (i = k ∨ j = k) →
          WBGraph.eWeight G.G.μ (G.Ep p i j) ≤ (P.C₈ / (100 * p)) * WBGraph.eWeight G.G.μ G.G.E := by
        intro i j hij hjk
        have hne : i ≠ j := by omega
        have h1 := edge_ratio_le_of_quality_le (by linarith [P.θ_gt_two]) hG hpp hp_not i j
          (by linarith [P.hM]) (hno_asym i j hne).le
        rw [hij, Nat.cast_one] at h1
        have hprod_VW : (WBGraph.vWeight G.G.μ (G.Vp p i) / WBGraph.vWeight G.G.μ G.G.V) *
            (WBGraph.vWeight G.G.μ (G.Wp p j) / WBGraph.vWeight G.G.μ G.G.W) ≤ P.C₂ / p := by
          rcases hjk with rfl | rfl
          · have hVi : WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V ≤ 1 :=
              (div_le_one hV_pos).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _))
            have hWj : WBGraph.vWeight G.G.μ (G.Wp p j) / WBGraph.vWeight G.G.μ G.G.W ≤ P.C₂ / p := by
              have hdisj : Disjoint (G.Wp p k) (G.Wp p j) := Finset.disjoint_left.mpr fun w hw1 hw2 =>
                hne ((mem_filter.mp hw1).2.symm.trans (mem_filter.mp hw2).2)
              have hsub : G.Wp p k ∪ G.Wp p j ⊆ G.G.W := union_subset (filter_subset _ _) (filter_subset _ _)
              have hle : WBGraph.vWeight G.G.μ (G.Wp p k) + WBGraph.vWeight G.G.μ (G.Wp p j) ≤ WBGraph.vWeight G.G.μ G.G.W := by
                have := WBGraph.vWeight_mono G.G.μ_pos hsub
                rwa [WBGraph.vWeight, sum_union hdisj] at this
              have hWi := (le_div_iff₀ hW_pos).mp (hkp_W p hp)
              rw [div_le_iff₀ hW_pos]; linarith
            have hWnn : 0 ≤ WBGraph.vWeight G.G.μ (G.Wp p j) / WBGraph.vWeight G.G.μ G.G.W :=
              div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
            nlinarith
          · have hWj : WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W ≤ 1 :=
              (div_le_one hW_pos).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _))
            have hVi : WBGraph.vWeight G.G.μ (G.Vp p i) / WBGraph.vWeight G.G.μ G.G.V ≤ P.C₂ / p := by
              have hdisj : Disjoint (G.Vp p k) (G.Vp p i) := Finset.disjoint_left.mpr fun v hv1 hv2 =>
                hne ((mem_filter.mp hv2).2.symm.trans (mem_filter.mp hv1).2)
              have hsub : G.Vp p k ∪ G.Vp p i ⊆ G.G.V := union_subset (filter_subset _ _) (filter_subset _ _)
              have hle : WBGraph.vWeight G.G.μ (G.Vp p k) + WBGraph.vWeight G.G.μ (G.Vp p i) ≤ WBGraph.vWeight G.G.μ G.G.V := by
                have := WBGraph.vWeight_mono G.G.μ_pos hsub
                rwa [WBGraph.vWeight, sum_union hdisj] at this
              have hVj := (le_div_iff₀ hV_pos).mp (hkp_V p hp)
              rw [div_le_iff₀ hV_pos]; linarith
            have hVnn : 0 ≤ WBGraph.vWeight G.G.μ (G.Vp p i) / WBGraph.vWeight G.G.μ G.G.V :=
              div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le
            nlinarith
        have hVnn : 0 ≤ WBGraph.vWeight G.G.μ (G.Vp p i) / WBGraph.vWeight G.G.μ G.G.V :=
          div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le
        have hWnn : 0 ≤ WBGraph.vWeight G.G.μ (G.Wp p j) / WBGraph.vWeight G.G.μ G.G.W :=
          div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
        have hC₂_pos : 0 < P.C₂ := by linarith [P.C₂_ge]
        have hM_pos : 0 < P.M := by linarith [P.hM]
        have hratio_le : WBGraph.eWeight G.G.μ (G.Ep p i j) / WBGraph.eWeight G.G.μ G.G.E ≤ P.M * P.C₂ / p := by
          calc WBGraph.eWeight G.G.μ (G.Ep p i j) / WBGraph.eWeight G.G.μ G.G.E
              ≤ P.M ^ (1 / P.θ) * ((WBGraph.vWeight G.G.μ (G.Vp p i) / WBGraph.vWeight G.G.μ G.G.V) *
                  (WBGraph.vWeight G.G.μ (G.Wp p j) / WBGraph.vWeight G.G.μ G.G.W)) ^ ((P.θ - 1) / P.θ) *
                  (p : ℝ) ^ (-(1 : ℝ) / P.θ) := by
                rw [Real.mul_rpow hVnn hWnn]; linarith
            _ ≤ P.M ^ (1 / P.θ) * (P.C₂ / p) ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 : ℝ) / P.θ) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (mul_nonneg hVnn hWnn) hprod_VW (div_nonneg (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two])))
                  (by positivity)) (by positivity)
            _ = (P.M ^ (1 / P.θ) * P.C₂ ^ ((P.θ - 1) / P.θ)) / p := by
                rw [Real.div_rpow hC₂_pos.le hp_pos.le, neg_div, Real.rpow_neg hp_pos.le]
                have hp_comb : (p : ℝ) ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (1 / P.θ) = p := by
                  rw [← Real.rpow_add hp_pos, ← add_div, sub_add_cancel, div_self (by linarith [P.θ_gt_two]), Real.rpow_one]
                conv_rhs => rw [← hp_comb]
                field_simp
            _ ≤ (P.M * P.C₂) / p := by
                refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) hM_pos.le) hp_pos.le
                · calc P.M ^ (1 / P.θ) ≤ P.M ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by linarith [P.hM]) (div_le_one_of_le₀ (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
                    _ = P.M := Real.rpow_one P.M
                · calc P.C₂ ^ ((P.θ - 1) / P.θ) ≤ P.C₂ ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (div_le_one_of_le₀ (by linarith) (by linarith [P.θ_gt_two]))
                    _ = P.C₂ := Real.rpow_one P.C₂
        have hC₈_eq : P.C₈ / (100 * p) = P.M * P.C₂ / p := by simp only [GCDParams.C₈]; ring
        rw [hC₈_eq]
        exact (div_le_iff₀ hE_pos).mp hratio_le
      -- Every edge `e ∈ E*` with `p ∈ e.1 / e.2` lies in one of the 4 fibers `(k, k±1), (k±1, k)`
      have hsub4 : E_star.filter (fun e => p ∈ ratPrimeFactors (e.1 / e.2)) ⊆
          (G.Ep p k (k + 1) ∪ G.Ep p k (k - 1)) ∪ (G.Ep p (k + 1) k ∪ G.Ep p (k - 1) k) := by
        intro e he
        rw [mem_filter] at he
        have he_star := (mem_filter.mp he.1)
        have heE : e ∈ G.G.E := he_star.1
        have hp_e := mem_product.mp (G.G.E_sub heE)
        have h5 := (mem_filter.mp (he_star.2 p hp)).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
        have hpos_div : 0 < e.1 / e.2 := div_pos (G.V_pos e.1 hp_e.1) (G.W_pos e.2 hp_e.2)
        have hne_val : padicValRatInt p e.1 ≠ padicValRatInt p e.2 := by
          have hnz := (mem_ratPrimeFactors_iff hpos_div).mp he.2 |>.2
          rw [padicValRatInt_div (G.V_pos e.1 hp_e.1) (G.W_pos e.2 hp_e.2)] at hnz
          omega
        rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hp_e.1, by omega⟩, mem_filter.mpr ⟨hp_e.2, by omega⟩⟩⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hp_e.1, by omega⟩, mem_filter.mpr ⟨hp_e.2, by omega⟩⟩⟩))
        · exact absurd (by omega) hne_val
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hp_e.1, by omega⟩, mem_filter.mpr ⟨hp_e.2, by omega⟩⟩⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hp_e.1, by omega⟩, mem_filter.mpr ⟨hp_e.2, by omega⟩⟩⟩))
      have hew_nn : ∀ e : ℚ × ℚ, 0 ≤ G.G.μ e.1 * G.G.μ e.2 := fun e => mul_nonneg (G.G.μ_pos e.1).le (G.G.μ_pos e.2).le
      have h4_le : WBGraph.eWeight G.G.μ (E_star.filter fun e => p ∈ ratPrimeFactors (e.1 / e.2)) ≤
          4 * ((P.C₈ / (100 * p)) * WBGraph.eWeight G.G.μ G.G.E) := by
        have h1 := WBGraph.eWeight_mono G.G.μ_pos hsub4
        have h2 := sum_union_le_of_nonneg (s₁ := G.Ep p k (k + 1) ∪ G.Ep p k (k - 1))
          (s₂ := G.Ep p (k + 1) k ∪ G.Ep p (k - 1) k) (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
        have h3 := sum_union_le_of_nonneg (s₁ := G.Ep p k (k + 1)) (s₂ := G.Ep p k (k - 1))
          (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
        have h4 := sum_union_le_of_nonneg (s₁ := G.Ep p (k + 1) k) (s₂ := G.Ep p (k - 1) k)
          (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
        have hp1 := hpair k (k + 1) (by omega) (Or.inl rfl)
        have hp2 := hpair k (k - 1) (by omega) (Or.inl rfl)
        have hp3 := hpair (k + 1) k (by omega) (Or.inr rfl)
        have hp4 := hpair (k - 1) k (by omega) (Or.inr rfl)
        change WBGraph.eWeight G.G.μ _ ≤ WBGraph.eWeight G.G.μ _ + WBGraph.eWeight G.G.μ _ at h2 h3 h4
        linarith
      have hC₈_pos : 0 < P.C₈ := by simp only [GCDParams.C₈]; have := P.hM; have := P.C₂_ge; positivity
      have hfac : 4 * (P.C₈ / (100 * p)) ≤ (P.C₈ / (20 * p)) * (99 / 100) := by
        have h1 : 4 * (P.C₈ / (100 * p)) = (4 / 100) * (P.C₈ / p) := by ring
        have h2 : (P.C₈ / (20 * p)) * (99 / 100) = (99 / 2000) * (P.C₈ / p) := by ring
        rw [h1, h2]
        nlinarith [div_pos hC₈_pos hp_pos]
      calc WBGraph.eWeight G.G.μ (E_star.filter fun e => p ∈ ratPrimeFactors (e.1 / e.2))
          ≤ 4 * ((P.C₈ / (100 * p)) * WBGraph.eWeight G.G.μ G.G.E) := h4_le
        _ = (4 * (P.C₈ / (100 * p))) * WBGraph.eWeight G.G.μ G.G.E := by ring
        _ ≤ ((P.C₈ / (20 * p)) * (99 / 100)) * WBGraph.eWeight G.G.μ G.G.E :=
            mul_le_mul_of_nonneg_right hfac hE_pos.le
        _ = (P.C₈ / (20 * p)) * ((99 / 100) * WBGraph.eWeight G.G.μ G.G.E) := by ring
        _ ≤ (P.C₈ / (20 * p)) * WBGraph.eWeight G.G.μ E_star :=
            mul_le_mul_of_nonneg_left hE_star_ge (by positivity)
    calc ∑ p ∈ G.R, a p * WBGraph.eWeight G.G.μ (E_star.filter fun e => p ∈ ratPrimeFactors (e.1 / e.2))
        ≤ ∑ p ∈ G.R, a p * ((P.C₈ / (20 * p)) * WBGraph.eWeight G.G.μ E_star) :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hp_edge_bound p hp) (ha p)
      _ = (P.C₈ / 20) * (∑ p ∈ G.R, a p / p) * WBGraph.eWeight G.G.μ E_star := by
          rw [mul_sum, sum_mul]; refine sum_congr rfl fun p _ => by ring
  -- Step 3: Markov filter `E** = {e ∈ E* : A(e) ≤ C₈ * ∑ a_p / p}`
  set bound := P.C₈ * ∑ p ∈ G.R, a p / p
  set E_2star : Finset (ℚ × ℚ) := E_star.filter fun e => A_fn e ≤ bound
  have hE_2star_ge : (19 / 20 : ℝ) * WBGraph.eWeight G.G.μ E_star ≤ WBGraph.eWeight G.G.μ E_2star := by
    have hmarkov : WBGraph.eWeight G.G.μ (E_star \ E_2star) ≤ WBGraph.eWeight G.G.μ E_star / 20 := by
      rcases eq_or_lt_of_le (show 0 ≤ bound by
        have : 0 ≤ P.C₈ := by simp only [GCDParams.C₈]; have := P.hM; have := P.C₂_ge; positivity
        exact mul_nonneg this (sum_nonneg fun p _ => div_nonneg (ha p) (by positivity))) with hb0 | hbpos
      · have hemp : E_star \ E_2star = ∅ := by
          ext e; simp only [mem_sdiff, E_2star, mem_filter, notMem_empty, iff_false, not_and]
          intro he hnot
          apply hnot he
          have hsum0 : ∑ p ∈ G.R, a p / p = 0 := by
            have hC₈_pos : 0 < P.C₈ := by simp only [GCDParams.C₈]; have := P.hM; have := P.C₂_ge; positivity
            nlinarith [hb0]
          have ha0 : ∀ p ∈ G.R, a p = 0 := fun p hp => by
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_R_iff.mp hp).1.pos
            have hle : a p / p ≤ 0 := by
              linarith [single_le_sum (f := fun q => a q / q) (fun q _ => div_nonneg (ha q) (by positivity)) hp]
            exact le_antisymm (by have := (div_le_iff₀ hp_pos).mp hle; linarith) (ha p)
          have hA0 : A_fn e = 0 := sum_eq_zero fun p hp => ha0 p (mem_filter.mp hp).1
          linarith
        rw [hemp, WBGraph.eWeight, sum_empty]; positivity
      · have h1 : bound * WBGraph.eWeight G.G.μ (E_star \ E_2star) ≤
            ∑ e ∈ E_star, G.G.μ e.1 * G.G.μ e.2 * A_fn e := by
          rw [WBGraph.eWeight, mul_sum]
          calc ∑ e ∈ E_star \ E_2star, bound * (G.G.μ e.1 * G.G.μ e.2)
              ≤ ∑ e ∈ E_star \ E_2star, G.G.μ e.1 * G.G.μ e.2 * A_fn e := by
                refine sum_le_sum fun e he => ?_
                have hgt : bound < A_fn e := by
                  simp only [E_2star, mem_sdiff, mem_filter] at he
                  by_contra hle; push Not at hle; exact he.2 ⟨he.1, hle⟩
                have hnn : 0 ≤ G.G.μ e.1 * G.G.μ e.2 := mul_nonneg (G.G.μ_pos e.1).le (G.G.μ_pos e.2).le
                nlinarith
            _ ≤ ∑ e ∈ E_star, G.G.μ e.1 * G.G.μ e.2 * A_fn e :=
                sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ =>
                  mul_nonneg (mul_nonneg (G.G.μ_pos e.1).le (G.G.μ_pos e.2).le) (sum_nonneg fun p _ => ha p)
        have h2 : bound * WBGraph.eWeight G.G.μ (E_star \ E_2star) ≤
            (bound / 20) * WBGraph.eWeight G.G.μ E_star := by
          have : (P.C₈ / 20) * (∑ p ∈ G.R, a p / p) = bound / 20 := by simp only [bound]; ring
          linarith
        nlinarith
    have hsplit : WBGraph.eWeight G.G.μ E_star = WBGraph.eWeight G.G.μ (E_star \ E_2star) + WBGraph.eWeight G.G.μ E_2star := by
      simp only [WBGraph.eWeight]; rw [sum_sdiff (filter_subset _ _)]
    linarith
  have hE_2star_ge_G : (94 / 100 : ℝ) * WBGraph.eWeight G.G.μ G.G.E ≤ WBGraph.eWeight G.G.μ E_2star := by
    linarith
  have hE_2star_pos : 0 < WBGraph.eWeight G.G.μ E_2star := by linarith
  -- Construct `G**` and pass to maximal subgraph `G'`
  have hE_2star_subG : E_2star ⊆ G.G.E := (filter_subset _ _).trans hE_star_sub
  let H_wb : WBGraph ℚ := {
    μ := G.G.μ, μ_pos := G.G.μ_pos, V := G.G.V, W := G.G.W,
    E := E_2star, E_sub := hE_2star_subG.trans G.G.E_sub
  }
  have hH_sub : H_wb.IsSubgraph G.G := ⟨rfl, Subset.rfl, Subset.rfl, hE_2star_subG⟩
  set G_2star := G.ofWBSubgraph hH_sub
  have hG_2star_nt : G_2star.NonTrivial := (WBGraph.eWeight_pos_iff G.G.μ_pos).mp hE_2star_pos
  have hG_2star_q : G.quality P.θ / 2 ≤ G_2star.quality P.θ := by
    have htw_ratio : G_2star.G.thetaWeight P.θ =
        (WBGraph.eWeight G.G.μ E_2star / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ * G.G.thetaWeight P.θ := by
      rw [WBGraph.thetaWeight_eq_div P.θ hG_2star_nt, WBGraph.thetaWeight_eq_div P.θ hG]
      simp only [G_2star, ofWBSubgraph, H_wb]
      rw [Real.div_rpow hE_2star_pos.le hE_pos.le]
      field_simp [(Real.rpow_pos_of_pos hE_pos P.θ).ne']
    have hpow_ge : (1 / 2 : ℝ) ≤ (WBGraph.eWeight G.G.μ E_2star / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ := by
      have hrat : (94 / 100 : ℝ) ≤ WBGraph.eWeight G.G.μ E_2star / WBGraph.eWeight G.G.μ G.G.E :=
        (le_div_iff₀ hE_pos).mpr hE_2star_ge_G
      calc (1 / 2 : ℝ) ≤ (94 / 100 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (94 / 100 : ℝ) ^ P.θ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [P.θ_lt])
        _ ≤ (WBGraph.eWeight G.G.μ E_2star / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ :=
            Real.rpow_le_rpow (by norm_num) hrat (by linarith [P.θ_gt_two])
    rw [quality, quality, htw_ratio]
    have hprod_eq : ∏ p ∈ G_2star.P, (p : ℝ) ^ (G_2star.f p - G_2star.g p).natAbs =
        ∏ p ∈ G.P, (p : ℝ) ^ (G.f p - G.g p).natAbs := rfl
    rw [hprod_eq]
    have hnn : 0 ≤ G.G.thetaWeight P.θ * ∏ p ∈ G.P, (p : ℝ) ^ (G.f p - G.g p).natAbs := quality_nonneg _ _
    have := mul_le_mul_of_nonneg_right hpow_ge hnn
    linarith
  have hG_2star_struct : G_2star.IsStructured := by
    intro p hp
    have hpG : p ∈ G.R := R_subset_of_subgraph (G.ofWBSubgraph_isExactSubgraph hH_sub).1 hp
    refine ⟨kp p, fun e he => ?_⟩
    have he_star : e ∈ E_star := (mem_filter.mp he).1
    exact (mem_filter.mp ((mem_filter.mp he_star).2 p hpG)).2
  obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := G_2star.exists_maximal_gcd_subgraph P.θ
  have hq_final : G.quality P.θ / 2 ≤ G'.quality P.θ := hG_2star_q.trans hG'_q
  have hG'_nt : G'.NonTrivial := nonTrivial_of_quality_pos (by linarith [P.θ_gt_two])
    (lt_of_lt_of_le (div_pos (quality_pos_of_nonTrivial _ hG) (by norm_num)) hq_final)
  refine ⟨G', ⟨hG'_ex.1.trans (G.ofWBSubgraph_isExactSubgraph hH_sub).1, fun p hp => by
    rw [hG'_P] at hp; simp [G_2star, ofWBSubgraph] at hp⟩,
    hG'_P, hG'_f, hG'_g, hG'_nt, hG'_max, hG_2star_struct.of_subgraph hG'_ex.1, ?_, hq_final⟩
  intro e he
  have he2 : e ∈ E_2star := hG'_ex.1.1.2.2.2 he
  exact (mem_filter.mp he2).2

/-! ### Section 9: Lemma 9.1 (`lem:MainLem2`) & Proposition 6.4 (`prop:IterationStep2-denominators`) -/

set_option maxHeartbeats 800000 in
/-- Helper for Lemma 9.1 Cases 2c & 2d: weighted AM-GM contradiction when all 3 subgraphs fail (e). -/
private lemma structured_three_subgraphs_contradiction {P : GCDParams} {p : ℕ}
    (hp_C₆ : P.C₆ < (p : ℝ)) {x y E_main E_L E_R : ℝ}
    (hx0 : 0 ≤ x) (hx_le : x ≤ P.C₂ / p) (hy0 : 0 ≤ y) (hy_le : y ≤ P.C₂ / p)
    (hsum : E_main + E_L + E_R = 1)
    (hmain : E_main < ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) ^ (1 / P.θ) *
      (1 - x) ^ ((P.θ - 1) / P.θ) * (1 - y) ^ ((P.θ - 1) / P.θ))
    (hL : E_L ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) *
      x ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ)))
    (hR : E_R ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) *
      y ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ))) : False := by
  have hC₂_ge := P.C₂_ge
  have hθ_pos : 0 < P.θ := by linarith [P.θ_gt_two]
  have hp_C₂ : P.C₂ < (p : ℝ) := lt_of_le_of_lt P.C₆_ge_C₂ hp_C₆
  have hp_pos : (0 : ℝ) < p := by linarith
  have hC₂_p_lt : P.C₂ / p < 1 / 4 := by
    have h1 : 10 ^ 4 * P.M * P.C₂ ≤ P.C₆ := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_lt_iff₀ hp_pos]; nlinarith [P.hM]
  set γ : ℝ := (P.θ - 1) / P.θ
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith [P.θ_gt_two]) hθ_pos.le
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by linarith) hθ_pos.le
  have h1γ : 1 - γ = 1 / P.θ := by simp only [γ]; field_simp [hθ_pos.ne']; ring
  have h2θ0 : 0 ≤ 2 / P.θ := by positivity
  have h2θ1 : 2 / P.θ ≤ 1 := div_le_one_of_le₀ (by linarith [P.θ_gt_two]) hθ_pos.le
  set η : ℝ := (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ)
  have h1p_pos : 0 < 1 - 1 / (p : ℝ) ^ (1 + P.τ / 4) := by
    have : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
      calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [P.τ_pos])
    have : 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hη_pos : 0 < η := Real.rpow_pos_of_pos h1p_pos _
  -- Bound the 3 terms inside `η * (...)`
  have ht1 : ((1 - 1 / (p : ℝ)) ^ 2) ^ (1 / P.θ) * (1 - x) ^ γ * (1 - y) ^ γ ≤
      (1 - (2 / P.θ) * (1 / p)) * (1 - γ * x) * (1 - γ * y) := by
    have ha : ((1 - 1 / (p : ℝ)) ^ 2) ^ (1 / P.θ) ≤ 1 - (2 / P.θ) * (1 / p) := by
      have h1p_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
        linarith
      rw [← Real.rpow_natCast (1 - 1 / (p : ℝ)) 2, ← Real.rpow_mul h1p_nn, Nat.cast_ofNat, mul_one_div]
      exact one_sub_rpow_le_one_sub_mul (by positivity) ((div_le_one hp_pos).mpr (by linarith)) h2θ0 h2θ1
    have hb : (1 - x) ^ γ ≤ 1 - γ * x := one_sub_rpow_le_one_sub_mul hx0 (by linarith) hγ0 hγ1
    have hc : (1 - y) ^ γ ≤ 1 - γ * y := one_sub_rpow_le_one_sub_mul hy0 (by linarith) hγ0 hγ1
    have h1_nn : 0 ≤ 1 - (2 / P.θ) * (1 / p) := by
      have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
      nlinarith
    have h2_nn : 0 ≤ 1 - γ * x := by nlinarith
    have h3_nn : 0 ≤ (1 - x) ^ γ := Real.rpow_nonneg (by linarith) _
    have h4_nn : 0 ≤ (1 - y) ^ γ := Real.rpow_nonneg (by linarith) _
    have h12 : ((1 - 1 / (p : ℝ)) ^ 2) ^ (1 / P.θ) * (1 - x) ^ γ ≤ (1 - (2 / P.θ) * (1 / p)) * (1 - γ * x) :=
      mul_le_mul ha hb h3_nn h1_nn
    exact mul_le_mul h12 hc h4_nn (mul_nonneg h1_nn h2_nn)
  have ht2 : x ^ γ * (p : ℝ) ^ (-(1 / P.θ)) ≤ γ * x + (1 / P.θ) * (1 / p) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hγ0 (by linarith [h1γ] : 0 ≤ 1 / P.θ)
      hx0 (div_nonneg zero_le_one hp_pos.le) (by linarith [h1γ])
    have hp_eq : (1 / (p : ℝ)) ^ (1 / P.θ) = (p : ℝ) ^ (-(1 / P.θ)) := by
      rw [one_div, Real.inv_rpow hp_pos.le, Real.rpow_neg hp_pos.le]
    rwa [hp_eq] at hgm
  have ht3 : y ^ γ * (p : ℝ) ^ (-(1 / P.θ)) ≤ γ * y + (1 / P.θ) * (1 / p) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hγ0 (by linarith [h1γ] : 0 ≤ 1 / P.θ)
      hy0 (div_nonneg zero_le_one hp_pos.le) (by linarith [h1γ])
    have hp_eq : (1 / (p : ℝ)) ^ (1 / P.θ) = (p : ℝ) ^ (-(1 / P.θ)) := by
      rw [one_div, Real.inv_rpow hp_pos.le, Real.rpow_neg hp_pos.le]
    rwa [hp_eq] at hgm
  -- Expand `(1 - a)(1 - b)(1 - c) + b + c + a = 1 + ab + bc + ca - abc ≤ 1 + 3 (C₂/p)^2`
  set a := (2 / P.θ) * (1 / (p : ℝ))
  set b := γ * x
  set c := γ * y
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg hγ0 hx0
  have hc0 : 0 ≤ c := mul_nonneg hγ0 hy0
  have ha_le : a ≤ P.C₂ / p := by
    simp only [a]; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [h2θ1, hC₂_ge]) hp_pos.le
  have hb_le : b ≤ P.C₂ / p := by simp only [b]; nlinarith
  have hc_le : c ≤ P.C₂ / p := by simp only [c]; nlinarith
  have hsum_3 : (1 - a) * (1 - b) * (1 - c) + (b + (1 / P.θ) * (1 / p)) + (c + (1 / P.θ) * (1 / p)) ≤
      1 + 3 * (P.C₂ / p) ^ 2 := by
    have hid : (1 - a) * (1 - b) * (1 - c) + (b + (1 / P.θ) * (1 / p)) + (c + (1 / P.θ) * (1 / p)) =
        1 + (a * b + b * c + c * a) - a * b * c := by simp only [a]; ring
    rw [hid]
    have hab : a * b ≤ (P.C₂ / p) ^ 2 := by nlinarith
    have hbc : b * c ≤ (P.C₂ / p) ^ 2 := by nlinarith
    have hca : c * a ≤ (P.C₂ / p) ^ 2 := by nlinarith
    have habc : 0 ≤ a * b * c := by positivity
    linarith
  have h1_lt : (1 : ℝ) < η * (1 + 3 * (P.C₂ / p) ^ 2) := by
    have hmain' : E_main < η * (((1 - 1 / (p : ℝ)) ^ 2) ^ (1 / P.θ) * (1 - x) ^ γ * (1 - y) ^ γ) := by
      rw [Real.mul_rpow (sq_nonneg _) h1p_pos.le] at hmain
      linarith
    have hL' : E_L ≤ η * (x ^ γ * (p : ℝ) ^ (-(1 / P.θ))) := by linarith
    have hR' : E_R ≤ η * (y ^ γ * (p : ℝ) ^ (-(1 / P.θ))) := by linarith
    have hlt : 1 < η * ((((1 - 1 / (p : ℝ)) ^ 2) ^ (1 / P.θ) * (1 - x) ^ γ * (1 - y) ^ γ) +
        x ^ γ * (p : ℝ) ^ (-(1 / P.θ)) + y ^ γ * (p : ℝ) ^ (-(1 / P.θ))) := by linarith
    have hle : (((1 - 1 / (p : ℝ)) ^ 2) ^ (1 / P.θ) * (1 - x) ^ γ * (1 - y) ^ γ) +
        x ^ γ * (p : ℝ) ^ (-(1 / P.θ)) + y ^ γ * (p : ℝ) ^ (-(1 / P.θ)) ≤
        1 + 3 * (P.C₂ / p) ^ 2 := by linarith
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hle hη_pos.le)
  -- Bound `η ≤ 1 - 1 / (3 * p^(1 + τ/4))`
  have hη_le : η ≤ 1 - 1 / (3 * (p : ℝ) ^ (1 + P.τ / 4)) := by
    have h1 := one_sub_rpow_le_one_sub_mul (t := 1 / (p : ℝ) ^ (1 + P.τ / 4)) (r := 1 / P.θ)
      (by positivity) (by linarith) (by positivity) (div_le_one_of_le₀ (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
    have h2 : 1 / (3 * (p : ℝ) ^ (1 + P.τ / 4)) ≤ (1 / P.θ) * (1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [P.θ_lt, Real.rpow_pos_of_pos hp_pos (1 + P.τ / 4)])
    linarith
  -- Show `3 * (P.C₂ / p)^2 ≤ 1 / (3 * p^(1 + τ/4))`, i.e., `9 * C₂^2 ≤ p^(1 - τ/4)`
  have hquad_le : 3 * (P.C₂ / p) ^ 2 ≤ 1 / (3 * (p : ℝ) ^ (1 + P.τ / 4)) := by
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hp_split : (p : ℝ) ^ (1 + P.τ / 4) * (p : ℝ) ^ (1 - P.τ / 4) = (p : ℝ) ^ 2 := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast (p : ℝ) 2]; congr 1; norm_num
    have h9C₂ : 9 * P.C₂ ^ 2 ≤ (p : ℝ) ^ (1 - P.τ / 4) := by
      have h1 : P.C₂ ^ (10 / P.τ) ≤ p := P.C₆_ge_C₂_pow.trans hp_C₆.le
      have hpow : P.C₂ ^ (3 : ℝ) ≤ (p : ℝ) ^ (1 - P.τ / 4) := by
        calc P.C₂ ^ (3 : ℝ) ≤ P.C₂ ^ ((10 / P.τ) * (1 - P.τ / 4)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have : (10 / P.τ) * (1 - P.τ / 4) = 10 / P.τ - 5 / 2 := by field_simp [P.τ_pos.ne']; ring
              rw [this]
              have : (1000 : ℝ) ≤ 10 / P.τ := by rw [le_div_iff₀ P.τ_pos]; linarith [P.τ_lt]
              linarith
          _ = (P.C₂ ^ (10 / P.τ)) ^ (1 - P.τ / 4) := by rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ P.C₂)]
          _ ≤ (p : ℝ) ^ (1 - P.τ / 4) := Real.rpow_le_rpow (by positivity) h1 (by linarith [P.τ_lt])
      have h9 : 9 * P.C₂ ^ 2 ≤ P.C₂ ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        nlinarith [sq_nonneg P.C₂]
      exact h9.trans hpow
    have hmul := mul_le_mul_of_nonneg_left h9C₂ (Real.rpow_pos_of_pos hp_pos (1 + P.τ / 4)).le
    linarith
  have hprod_le : η * (1 + 3 * (P.C₂ / p) ^ 2) ≤ 1 := by
    calc η * (1 + 3 * (P.C₂ / p) ^ 2)
        ≤ (1 - 1 / (3 * (p : ℝ) ^ (1 + P.τ / 4))) * (1 + 1 / (3 * (p : ℝ) ^ (1 + P.τ / 4))) :=
          mul_le_mul hη_le (by linarith) (by positivity) (by linarith)
      _ = 1 - (1 / (3 * (p : ℝ) ^ (1 + P.τ / 4))) ^ 2 := by ring
      _ ≤ 1 := by linarith [sq_nonneg (1 / (3 * (p : ℝ) ^ (1 + P.τ / 4)))]
  linarith

/-- Helper: `G^-` for Case 2d (`k < 0`) is a valid numerator-exact GCD subgraph of `G`. -/
private def restrictPNeg (G : GCDGraph) (p : ℕ) (hp : p.Prime) (hp_not : p ∉ G.P) (k : ℤ)
    (hk_neg : k < 0)
    (hstruct : ∀ e ∈ G.G.E, (padicValRatInt p e.1 - k, padicValRatInt p e.2 - k) ∈
      ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))) : GCDGraph where
  G := G.G.induce (G.Vp p (k - 1) ∪ G.Vp p k) (G.Wp p (k - 1) ∪ G.Wp p k)
  V_pos := fun v hv => G.V_pos v ((union_subset (filter_subset _ _) (filter_subset _ _)) hv)
  W_pos := fun w hw => G.W_pos w ((union_subset (filter_subset _ _) (filter_subset _ _)) hw)
  P := insert p G.P
  P_prime := fun q hq => by rcases mem_insert.mp hq with rfl | hq'; exact hp; exact G.P_prime q hq'
  f := Function.update G.f p k
  g := Function.update G.g p k
  num_dvd_V := fun q hq v hv => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self, intPosPart_eq_zero_of_nonpos hk_neg.le, pow_zero]; exact one_dvd _
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.num_dvd_V q hq' v ((union_subset (filter_subset _ _) (filter_subset _ _)) hv)
  num_dvd_W := fun q hq w hw => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self, intPosPart_eq_zero_of_nonpos hk_neg.le, pow_zero]; exact one_dvd _
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.num_dvd_W q hq' w ((union_subset (filter_subset _ _) (filter_subset _ _)) hw)
  den_dvd_V := fun q hq v hv => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hv_pos := G.V_pos v ((union_subset (filter_subset _ _) (filter_subset _ _)) hv)
      have hval : padicValRatInt q v = k - 1 ∨ padicValRatInt q v = k := by
        rcases mem_union.mp hv with h1 | h2
        · exact Or.inl (mem_filter.mp h1).2
        · exact Or.inr (mem_filter.mp h2).2
      have hfac : intNegPart k ≤ v.den.factorization q := by
        rw [(padicValRatInt_parts hp hv_pos).2]
        rcases hval with h1 | h1
        · rw [h1]
          have := intNegPart_eq_of_nonpos (by omega : k - 1 ≤ 0)
          have := intNegPart_eq_of_nonpos hk_neg.le
          omega
        · rw [h1]
      exact (hp.pow_dvd_iff_le_factorization v.den_pos.ne').mpr hfac
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.den_dvd_V q hq' v ((union_subset (filter_subset _ _) (filter_subset _ _)) hv)
  den_dvd_W := fun q hq w hw => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hw_pos := G.W_pos w ((union_subset (filter_subset _ _) (filter_subset _ _)) hw)
      have hval : padicValRatInt q w = k - 1 ∨ padicValRatInt q w = k := by
        rcases mem_union.mp hw with h1 | h2
        · exact Or.inl (mem_filter.mp h1).2
        · exact Or.inr (mem_filter.mp h2).2
      have hfac : intNegPart k ≤ w.den.factorization q := by
        rw [(padicValRatInt_parts hp hw_pos).2]
        rcases hval with h1 | h1
        · rw [h1]
          have := intNegPart_eq_of_nonpos (by omega : k - 1 ≤ 0)
          have := intNegPart_eq_of_nonpos hk_neg.le
          omega
        · rw [h1]
      exact (hp.pow_dvd_iff_le_factorization w.den_pos.ne').mpr hfac
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.den_dvd_W q hq' w ((union_subset (filter_subset _ _) (filter_subset _ _)) hw)
  gcd_num_exact := fun q hq e he => by
    have heE : e ∈ G.G.E := (mem_inter.mp he).1
    have he1 := (mem_product.mp (mem_inter.mp he).2).1
    have he2 := (mem_product.mp (mem_inter.mp he).2).2
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self, intPosPart_eq_zero_of_nonpos hk_neg.le, min_self]
      have hv_pos := G.V_pos e.1 ((union_subset (filter_subset _ _) (filter_subset _ _)) he1)
      have hw_pos := G.W_pos e.2 ((union_subset (filter_subset _ _) (filter_subset _ _)) he2)
      rw [gcd_factorization_eq_min (rat_num_pos_of_pos hv_pos).ne' (rat_num_pos_of_pos hw_pos).ne',
          (padicValRatInt_parts hp hv_pos).1]
      have h1 : padicValRatInt q e.1 ≤ 0 := by
        rcases mem_union.mp he1 with h | h <;> have := (mem_filter.mp h).2 <;> omega
      rw [intPosPart_eq_zero_of_nonpos h1, Nat.zero_min]
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.gcd_num_exact q hq' e heE
  gcd_den_exact := fun q hq e he => by
    have heE : e ∈ G.G.E := (mem_inter.mp he).1
    have he1 := (mem_product.mp (mem_inter.mp he).2).1
    have he2 := (mem_product.mp (mem_inter.mp he).2).2
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self, min_self]
      have hv_pos := G.V_pos e.1 ((union_subset (filter_subset _ _) (filter_subset _ _)) he1)
      have hw_pos := G.W_pos e.2 ((union_subset (filter_subset _ _) (filter_subset _ _)) he2)
      rw [gcd_factorization_eq_min e.1.den_pos.ne' e.2.den_pos.ne',
          (padicValRatInt_parts hp hv_pos).2, (padicValRatInt_parts hp hw_pos).2]
      have h5 := hstruct e heE
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
      have hv_le : padicValRatInt q e.1 ≤ k := by
        rcases mem_union.mp he1 with h | h <;> have := (mem_filter.mp h).2 <;> omega
      have hw_le : padicValRatInt q e.2 ≤ k := by
        rcases mem_union.mp he2 with h | h <;> have := (mem_filter.mp h).2 <;> omega
      have hcase : (padicValRatInt q e.1 = k - 1 ∧ padicValRatInt q e.2 = k) ∨
          (padicValRatInt q e.1 = k ∧ padicValRatInt q e.2 = k - 1) ∨
          (padicValRatInt q e.1 = k ∧ padicValRatInt q e.2 = k) := by omega
      have hkm1 : intNegPart (k - 1) = intNegPart k + 1 := by
        have := intNegPart_eq_of_nonpos (by omega : k - 1 ≤ 0)
        have := intNegPart_eq_of_nonpos hk_neg.le
        omega
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hkm1]; omega
      · rw [h1, h2, hkm1]; omega
      · rw [h1, h2, min_self]
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.gcd_den_exact q hq' e heE

set_option maxHeartbeats 800000 in
/-- Lemma 9.1 (`lem:MainLem2`, denominator case `k_p < 0`):
In a maximal, non-trivial, structured GCD graph `G` with `p ∈ R(G)`, `p > C₆`, and `k_p < 0`,
there is a maximal, non-trivial, numerator-exact GCD subgraph `G'` adding `p` to `P` with
`f'(p), g'(p) ≤ 0` and quality loss at most `(1 - 1_{f'(p) = g'(p) < 0}/p)^2 * (1 - 1/p^{1+τ/4})`. -/
lemma main_lemma_structured_neg {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    (hmax : G.IsMaximal P.θ) {p : ℕ} (hp : p ∈ G.R) (hp_C₆ : P.C₆ < (p : ℝ))
    {kp : ℤ} (hkp_neg : kp < 0)
    (hstruct : ∀ e ∈ G.G.E, (padicValRatInt p e.1 - kp, padicValRatInt p e.2 - kp) ∈
      ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))) :
    ∃ G' : GCDGraph, G'.IsNumExactSubgraph G ∧ G'.NonTrivial ∧ G'.IsMaximal P.θ ∧
      G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧
      G'.f p ≤ 0 ∧ G'.g p ≤ 0 ∧
      G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
        (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G'.quality P.θ := by
  have hpp := (mem_R_iff.mp hp).1
  have hp_not := (mem_R_iff.mp hp).2.1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hp_C₂ : P.C₂ < (p : ℝ) := lt_of_le_of_lt P.C₆_ge_C₂ hp_C₆
  have hqG_pos : 0 < G.quality P.θ := quality_pos_of_nonTrivial _ hG
  have hfac_le1 : ∀ a b : ℤ,
      (1 - (if a = b ∧ a < 0 then 1 else 0) / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ 1 := by
    intro a b
    have h1 : 0 ≤ 1 - (if a = b ∧ a < 0 then 1 else 0) / (p : ℝ) := by
      split_ifs
      · have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hpp.one_le)
        linarith
      · norm_num
    have h2 : 1 - (if a = b ∧ a < 0 then 1 else 0) / (p : ℝ) ≤ 1 := by
      split_ifs
      · have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
      · norm_num
    have h3 : (1 - (if a = b ∧ a < 0 then 1 else 0) / (p : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have h4 : 0 ≤ 1 - 1 / (p : ℝ) ^ (1 + P.τ / 4) := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.one_le_rpow (by exact_mod_cast hpp.one_le) (by linarith [P.τ_pos])
      have : 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 := (div_le_one (by positivity)).mpr this
      linarith
    have h5 : 1 - 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 := by
      have : 0 ≤ 1 / (p : ℝ) ^ (1 + P.τ / 4) := by positivity
      linarith
    nlinarith
  have hfac_pos : ∀ a b : ℤ,
      0 < (1 - (if a = b ∧ a < 0 then 1 else 0) / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
    intro a b
    have h1 : 0 < 1 - (if a = b ∧ a < 0 then 1 else 0) / (p : ℝ) := by
      split_ifs
      · have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpp.two_le)
        linarith
      · norm_num
    have h2 : 0 < 1 - 1 / (p : ℝ) ^ (1 + P.τ / 4) := by
      have : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
        calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast hpp.two_le
          _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith [P.τ_pos])
      have : 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    positivity
  -- Helper: any exact subgraph `G'` of `G` with `G'.P = insert p G.P`, `G'.NonTrivial`, automatically has `G'.f p, G'.g p ≤ 0`!
  have hexact_le0 : ∀ G' : GCDGraph, G'.IsExactSubgraph G → G'.NonTrivial → G'.P = insert p G.P →
      G'.f p ≤ 0 ∧ G'.g p ≤ 0 := by
    intro G' hEx hnt hP
    obtain ⟨e, he⟩ := hnt
    have heG : e ∈ G.G.E := hEx.1.1.2.2.2 he
    have hp_diff : p ∈ G'.P \ G.P := mem_sdiff.mpr ⟨by rw [hP]; exact mem_insert_self p G.P, hp_not⟩
    have hv : padicValRatInt p e.1 = G'.f p := (hEx.2 p hp_diff).1 e.1 (mem_product.mp (G'.G.E_sub he)).1
    have hw : padicValRatInt p e.2 = G'.g p := (hEx.2 p hp_diff).2 e.2 (mem_product.mp (G'.G.E_sub he)).2
    have h5 := hstruct e heG
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
    omega
  -- Helper: finish from any exact `G.restrictP p hpp hp_not i j` with `q ≥ q(G)`
  have hfinish_exact : ∀ i j : ℤ, G.quality P.θ ≤ (G.restrictP p hpp hp_not i j).quality P.θ →
      ∃ G' : GCDGraph, G'.IsNumExactSubgraph G ∧ G'.NonTrivial ∧ G'.IsMaximal P.θ ∧
        G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧ G'.f p ≤ 0 ∧ G'.g p ≤ 0 ∧
        G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
          (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G'.quality P.θ := by
    intro i j hq
    set H := G.restrictP p hpp hp_not i j
    obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := H.exists_maximal_gcd_subgraph P.θ
    have hex_G : G'.IsExactSubgraph G := by
      refine ⟨hG'_ex.1.trans (G.restrictP_isExactSubgraph p hpp hp_not i j).1, fun q hq' => ?_⟩
      have hqH : q ∈ H.P \ G.P := by rwa [← hG'_P]
      have h1 := (G.restrictP_isExactSubgraph p hpp hp_not i j).2 q hqH
      rw [hG'_f, hG'_g]
      exact ⟨fun v hv => h1.1 v (hG'_ex.1.1.2.1 hv), fun w hw => h1.2 w (hG'_ex.1.1.2.2.1 hw)⟩
    have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (by linarith [P.θ_gt_two]) (lt_of_lt_of_le hqG_pos (hq.trans hG'_q))
    have hfg := hexact_le0 G' hex_G hnt (by rw [hG'_P]; rfl)
    refine ⟨G', hex_G.isNumExactSubgraph, hnt, hG'_max, by rw [hG'_P]; rfl,
      (R_subset_of_subgraph hG'_ex.1).trans (G.R_restrictP_subset p hpp hp_not i j), hfg.1, hfg.2, ?_⟩
    calc G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
          (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))
        = G.quality P.θ * ((1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
          (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) := by ring
      _ ≤ G.quality P.θ * 1 := mul_le_mul_of_nonneg_left (hfac_le1 _ _) hqG_pos.le
      _ = G.quality P.θ := mul_one _
      _ ≤ G'.quality P.θ := hq.trans hG'_q
  -- Case 1 vs Case 2: is `p ∈ RSharp P`?
  by_cases hsharp : p ∈ G.RSharp P
  · -- Case 2: `p ∈ R^♯(G)`
    obtain ⟨k, hkV, hkW⟩ := (mem_filter.mp hsharp).2.1
    have hE_star := bad_edges_outside_star_le hG hmax hsharp hp_C₆ hkV hkW
    set E_star := G.G.E.filter fun e =>
      (padicValRatInt p e.1 - k, padicValRatInt p e.2 - k) ∈
        ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))
    have hE_star_half : WBGraph.eWeight G.G.μ G.G.E / 2 ≤ WBGraph.eWeight G.G.μ E_star := by
      have hsplit : WBGraph.eWeight G.G.μ G.G.E = WBGraph.eWeight G.G.μ (G.G.E \ E_star) + WBGraph.eWeight G.G.μ E_star := by
        simp only [WBGraph.eWeight]; rw [sum_sdiff (filter_subset _ _)]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
        calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast hpp.two_le
          _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith [P.τ_pos])
      have h1 : WBGraph.eWeight G.G.μ G.G.E / (p : ℝ) ^ (1 + P.τ / 4) ≤ WBGraph.eWeight G.G.μ G.G.E / 2 :=
        div_le_div_of_nonneg_left hG.eWeight_pos.le (by norm_num) hp2
      linarith
    -- Check `k` relative to `kp`:
    -- If `k ≠ kp`: EVERY edge in `E_star` has `e_p(e.1) ≠ e_p(e.2)` (or `E_star` is empty if `|k - kp| ≥ 2`!)
    -- Wait: if `|k - kp| ≥ 2`, can `E_star` even be nonempty? Check:
    -- `e ∈ E_star` has `(e_p v, e_p w) ∈ {(k-1,k),(k,k-1),(k,k),(k,k+1),(k+1,k)} ∩ {(kp-1,kp),(kp,kp-1),(kp,kp),(kp,kp+1),(kp+1,kp)}`!
    -- Notice: if `k ≠ kp`, ANY edge in that intersection has `e_p(v) ≠ e_p(w)`!
    -- Wait: check `k = kp + 2`: `(k-1, k) = (kp+1, kp+2) ∉ star(kp)`, `(k, k-1) = (kp+2, kp+1) ∉ star(kp)`,
    -- so for `|k - kp| ≥ 2`, the intersection is EMPTY (contradicting `μ(E*) ≥ μ(E)/2 > 0`)!
    -- And for `k = kp - 1`: intersection is `⊆ {(k, k+1), (k+1, k)}`!
    -- And for `k = kp + 1`: intersection is `⊆ {(k-1, k), (k, k-1)}`!
    by_cases hkkp : k = kp
    · -- Case 2d: `k = kp < 0`!
      subst hkkp
      set G_neg := G.restrictPNeg p hpp hp_not k hkp_neg hstruct
      -- Check if any of `G_neg`, `G_{p^k, p^{k+1}}`, `G_{p^{k+1}, p^k}` satisfies property (e)
      have hG_neg_numEx : G_neg.IsNumExactSubgraph G := by
        refine ⟨⟨WBGraph.induce_isSubgraph (union_subset (filter_subset _ _) (filter_subset _ _))
            (union_subset (filter_subset _ _) (filter_subset _ _)),
          subset_insert p G.P, fun q hq => Function.update_of_ne (fun h : q = p => hp_not (h ▸ hq)) _ _,
          fun q hq => Function.update_of_ne (fun h : q = p => hp_not (h ▸ hq)) _ _⟩, fun q hq => ?_⟩
        simp only [G_neg, restrictPNeg, mem_sdiff, mem_insert] at hq
        have hqp : q = p := by rcases hq.1 with rfl | h; rfl; exact absurd h hq.2
        subst hqp
        simp only [G_neg, restrictPNeg, WBGraph.induce, Function.update_self, intPosPart_eq_zero_of_nonpos hkp_neg.le]
        constructor
        · intro v hv
          have hv_pos := G.V_pos v ((union_subset (filter_subset _ _) (filter_subset _ _)) hv)
          rw [(padicValRatInt_parts hpp hv_pos).1]
          have hle : padicValRatInt q v ≤ 0 := by rcases mem_union.mp hv with h | h <;> have := (mem_filter.mp h).2 <;> omega
          exact intPosPart_eq_zero_of_nonpos hle
        · intro w hw
          have hw_pos := G.W_pos w ((union_subset (filter_subset _ _) (filter_subset _ _)) hw)
          rw [(padicValRatInt_parts hpp hw_pos).1]
          have hle : padicValRatInt q w ≤ 0 := by rcases mem_union.mp hw with h | h <;> have := (mem_filter.mp h).2 <;> omega
          exact intPosPart_eq_zero_of_nonpos hle
      by_cases h1 : G.quality P.θ * (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G_neg.quality P.θ
      · obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := G_neg.exists_maximal_gcd_subgraph P.θ
        have hf' : G'.f p = k := by rw [hG'_f]; exact Function.update_self p k G.f
        have hg' : G'.g p = k := by rw [hG'_g]; exact Function.update_self p k G.g
        have hq' : G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G'.quality P.θ := by
          rw [hf', hg', if_pos ⟨rfl, hkp_neg⟩]; exact h1.trans hG'_q
        have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (θ := P.θ) (by linarith [P.θ_gt_two]) (by
          have hp_f := hfac_pos (G'.f p) (G'.g p)
          have hpos : 0 < G.quality P.θ * ((1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
              (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) := mul_pos hqG_pos hp_f
          rw [← mul_assoc] at hpos; linarith)
        have hnum_G : G'.IsNumExactSubgraph G := by
          refine ⟨hG'_ex.1.trans hG_neg_numEx.1, fun q hq => ?_⟩
          have hqH : q ∈ G_neg.P \ G.P := by rwa [← hG'_P]
          have h2 := hG_neg_numEx.2 q hqH
          rw [hG'_f, hG'_g]
          exact ⟨fun v hv => h2.1 v (hG'_ex.1.1.2.1 hv), fun w hw => h2.2 w (hG'_ex.1.1.2.2.1 hw)⟩
        have hR_sub : G'.R ⊆ G.R.erase p := by
          intro q hq
          have hsub := R_mono_subgraph (hG'_ex.1.trans hG_neg_numEx.1) hq
          rw [mem_sdiff] at hsub
          exact mem_erase.mpr ⟨fun heq => hsub.2 (mem_sdiff.mpr ⟨by rw [heq, hG'_P]; exact mem_insert_self p G.P, heq ▸ hp_not⟩), hsub.1⟩
        exact ⟨G', hnum_G, hnt, hG'_max, by rw [hG'_P]; rfl, hR_sub, by rw [hf']; omega, by rw [hg']; omega, hq'⟩
      by_cases h2 : G.quality P.θ * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ (G.restrictP p hpp hp_not (k + 1) k).quality P.θ
      · set H := G.restrictP p hpp hp_not (k + 1) k
        obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := H.exists_maximal_gcd_subgraph P.θ
        have hf' : G'.f p = k + 1 := by rw [hG'_f]; exact Function.update_self p (k + 1) G.f
        have hg' : G'.g p = k := by rw [hG'_g]; exact Function.update_self p k G.g
        have hq' : G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G'.quality P.θ := by
          rw [hf', hg', if_neg (by omega)]; simp only [zero_div, sub_zero, one_pow, mul_one]; exact h2.trans hG'_q
        have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (θ := P.θ) (by linarith [P.θ_gt_two]) (by
          have hp_f := hfac_pos (G'.f p) (G'.g p)
          have hpos : 0 < G.quality P.θ * ((1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
              (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) := mul_pos hqG_pos hp_f
          rw [← mul_assoc] at hpos; linarith)
        have hex_G : G'.IsExactSubgraph G := by
          refine ⟨hG'_ex.1.trans (G.restrictP_isExactSubgraph p hpp hp_not (k + 1) k).1, fun q hq' => ?_⟩
          have hqH : q ∈ H.P \ G.P := by rwa [← hG'_P]
          have h3 := (G.restrictP_isExactSubgraph p hpp hp_not (k + 1) k).2 q hqH
          rw [hG'_f, hG'_g]
          exact ⟨fun v hv => h3.1 v (hG'_ex.1.1.2.1 hv), fun w hw => h3.2 w (hG'_ex.1.1.2.2.1 hw)⟩
        exact ⟨G', hex_G.isNumExactSubgraph, hnt, hG'_max, by rw [hG'_P]; rfl,
          (R_subset_of_subgraph hG'_ex.1).trans (G.R_restrictP_subset p hpp hp_not (k + 1) k),
          by rw [hf']; omega, by rw [hg']; omega, hq'⟩
      by_cases h3 : G.quality P.θ * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ (G.restrictP p hpp hp_not k (k + 1)).quality P.θ
      · set H := G.restrictP p hpp hp_not k (k + 1)
        obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := H.exists_maximal_gcd_subgraph P.θ
        have hf' : G'.f p = k := by rw [hG'_f]; exact Function.update_self p k G.f
        have hg' : G'.g p = k + 1 := by rw [hG'_g]; exact Function.update_self p (k + 1) G.g
        have hq' : G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G'.quality P.θ := by
          rw [hf', hg', if_neg (by omega)]; simp only [zero_div, sub_zero, one_pow, mul_one]; exact h3.trans hG'_q
        have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (θ := P.θ) (by linarith [P.θ_gt_two]) (by
          have hp_f := hfac_pos (G'.f p) (G'.g p)
          have hpos : 0 < G.quality P.θ * ((1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
              (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) := mul_pos hqG_pos hp_f
          rw [← mul_assoc] at hpos; linarith)
        have hex_G : G'.IsExactSubgraph G := by
          refine ⟨hG'_ex.1.trans (G.restrictP_isExactSubgraph p hpp hp_not k (k + 1)).1, fun q hq' => ?_⟩
          have hqH : q ∈ H.P \ G.P := by rwa [← hG'_P]
          have h4 := (G.restrictP_isExactSubgraph p hpp hp_not k (k + 1)).2 q hqH
          rw [hG'_f, hG'_g]
          exact ⟨fun v hv => h4.1 v (hG'_ex.1.1.2.1 hv), fun w hw => h4.2 w (hG'_ex.1.1.2.2.1 hw)⟩
        exact ⟨G', hex_G.isNumExactSubgraph, hnt, hG'_max, by rw [hG'_P]; rfl,
          (R_subset_of_subgraph hG'_ex.1).trans (G.R_restrictP_subset p hpp hp_not k (k + 1)),
          by rw [hf']; omega, by rw [hg']; omega, hq'⟩
      -- All 3 failed: derive contradiction via `structured_three_subgraphs_contradiction`!
      exfalso
      push Not at h1 h2 h3
      have hV_pos := hG.vWeight_V_pos
      have hW_pos := hG.vWeight_W_pos
      have hE_pos := hG.eWeight_pos
      set x := WBGraph.vWeight G.G.μ (G.Vp p (k + 1)) / WBGraph.vWeight G.G.μ G.G.V
      set y := WBGraph.vWeight G.G.μ (G.Wp p (k + 1)) / WBGraph.vWeight G.G.μ G.G.W
      have hx0 : 0 ≤ x := div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le
      have hy0 : 0 ≤ y := div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
      have hx_le : x ≤ P.C₂ / p := by
        have hdisj : Disjoint (G.Vp p k) (G.Vp p (k + 1)) := Finset.disjoint_left.mpr fun v hv1 hv2 =>
          (by omega : k ≠ k + 1) ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
        have hsub : G.Vp p k ∪ G.Vp p (k + 1) ⊆ G.G.V := union_subset (filter_subset _ _) (filter_subset _ _)
        have hle := WBGraph.vWeight_mono G.G.μ_pos hsub
        rw [WBGraph.vWeight, sum_union hdisj] at hle
        change WBGraph.vWeight G.G.μ (G.Vp p k) + WBGraph.vWeight G.G.μ (G.Vp p (k + 1)) ≤ WBGraph.vWeight G.G.μ G.G.V at hle
        have := (le_div_iff₀ hV_pos).mp hkV
        rw [div_le_iff₀ hV_pos]; linarith
      have hy_le : y ≤ P.C₂ / p := by
        have hdisj : Disjoint (G.Wp p k) (G.Wp p (k + 1)) := Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (by omega : k ≠ k + 1) ((mem_filter.mp hw1).2.symm.trans (mem_filter.mp hw2).2)
        have hsub : G.Wp p k ∪ G.Wp p (k + 1) ⊆ G.G.W := union_subset (filter_subset _ _) (filter_subset _ _)
        have hle := WBGraph.vWeight_mono G.G.μ_pos hsub
        rw [WBGraph.vWeight, sum_union hdisj] at hle
        change WBGraph.vWeight G.G.μ (G.Wp p k) + WBGraph.vWeight G.G.μ (G.Wp p (k + 1)) ≤ WBGraph.vWeight G.G.μ G.G.W at hle
        have := (le_div_iff₀ hW_pos).mp hkW
        rw [div_le_iff₀ hW_pos]; linarith
      -- Partition `G.G.E = G_neg.G.E ⊔ Ep (k+1) k ⊔ Ep k (k+1)`
      have hdisj1 : Disjoint G_neg.G.E (G.Ep p (k + 1) k) := Finset.disjoint_left.mpr fun e h1e h2e => by
        have hv1 := (mem_product.mp (mem_inter.mp h1e).2).1
        have hv2 := (mem_product.mp (mem_inter.mp h2e).2).1
        have hval2 := (mem_filter.mp hv2).2
        rcases mem_union.mp hv1 with ha | ha <;> have := (mem_filter.mp ha).2 <;> omega
      have hdisj2 : Disjoint (G_neg.G.E ∪ G.Ep p (k + 1) k) (G.Ep p k (k + 1)) := Finset.disjoint_left.mpr fun e h1e h2e => by
        have hw2 := (mem_filter.mp (mem_product.mp (mem_inter.mp h2e).2).2).2
        rcases mem_union.mp h1e with ha | hb
        · have hw1 := (mem_product.mp (mem_inter.mp ha).2).2
          rcases mem_union.mp hw1 with hc | hc <;> have := (mem_filter.mp hc).2 <;> omega
        · have hw1 := (mem_filter.mp (mem_product.mp (mem_inter.mp hb).2).2).2
          omega
      have hunion : G.G.E = (G_neg.G.E ∪ G.Ep p (k + 1) k) ∪ G.Ep p k (k + 1) := by
        ext e; constructor
        · intro he
          have h5 := hstruct e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
          have hpe := mem_product.mp (G.G.E_sub he)
          rcases h5 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he, mem_product.mpr
              ⟨mem_union_left _ (mem_filter.mpr ⟨hpe.1, by omega⟩), mem_union_right _ (mem_filter.mpr ⟨hpe.2, by omega⟩)⟩⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he, mem_product.mpr
              ⟨mem_union_right _ (mem_filter.mpr ⟨hpe.1, by omega⟩), mem_union_left _ (mem_filter.mpr ⟨hpe.2, by omega⟩)⟩⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he, mem_product.mpr
              ⟨mem_union_right _ (mem_filter.mpr ⟨hpe.1, by omega⟩), mem_union_right _ (mem_filter.mpr ⟨hpe.2, by omega⟩)⟩⟩))
          · exact mem_union_right _ (mem_inter.mpr ⟨he, mem_product.mpr
              ⟨mem_filter.mpr ⟨hpe.1, by omega⟩, mem_filter.mpr ⟨hpe.2, by omega⟩⟩⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨he, mem_product.mpr
              ⟨mem_filter.mpr ⟨hpe.1, by omega⟩, mem_filter.mpr ⟨hpe.2, by omega⟩⟩⟩))
        · intro he
          rcases mem_union.mp he with h12 | h3e
          · rcases mem_union.mp h12 with h1e | h2e
            · exact (mem_inter.mp h1e).1
            · exact (mem_inter.mp h2e).1
          · exact (mem_inter.mp h3e).1
      set E_main := WBGraph.eWeight G.G.μ G_neg.G.E / WBGraph.eWeight G.G.μ G.G.E
      set E_L := WBGraph.eWeight G.G.μ (G.Ep p (k + 1) k) / WBGraph.eWeight G.G.μ G.G.E
      set E_R := WBGraph.eWeight G.G.μ (G.Ep p k (k + 1)) / WBGraph.eWeight G.G.μ G.G.E
      have hE_sum : E_main + E_L + E_R = 1 := by
        simp only [E_main, E_L, E_R, ← add_div]
        rw [div_eq_one_iff_eq hE_pos.ne']
        conv_rhs => rw [hunion, WBGraph.eWeight, sum_union hdisj2, sum_union hdisj1]
        rfl
      -- Strict upper bounds on `E_main`, `E_L`, `E_R`
      have hmain_lt : E_main < ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) ^ (1 / P.θ) *
          (1 - x) ^ ((P.θ - 1) / P.θ) * (1 - y) ^ ((P.θ - 1) / P.θ) := by
        have hV_sub : WBGraph.vWeight G.G.μ G_neg.G.V / WBGraph.vWeight G.G.μ G.G.V ≤ 1 - x := by
          have hdisj : Disjoint G_neg.G.V (G.Vp p (k + 1)) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
            have hval := (mem_filter.mp hv2).2
            rcases mem_union.mp hv1 with ha | ha <;> have := (mem_filter.mp ha).2 <;> omega
          have hsub : G_neg.G.V ∪ G.Vp p (k + 1) ⊆ G.G.V := union_subset
            (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
          have hle := WBGraph.vWeight_mono G.G.μ_pos hsub
          rw [WBGraph.vWeight, sum_union hdisj] at hle
          change WBGraph.vWeight G.G.μ G_neg.G.V + WBGraph.vWeight G.G.μ (G.Vp p (k + 1)) ≤ WBGraph.vWeight G.G.μ G.G.V at hle
          rw [div_le_iff₀ hV_pos]; have : x * WBGraph.vWeight G.G.μ G.G.V = WBGraph.vWeight G.G.μ (G.Vp p (k + 1)) := by
            simp only [x]; field_simp
          linarith
        have hW_sub : WBGraph.vWeight G.G.μ G_neg.G.W / WBGraph.vWeight G.G.μ G.G.W ≤ 1 - y := by
          have hdisj : Disjoint G_neg.G.W (G.Wp p (k + 1)) := Finset.disjoint_left.mpr fun w hw1 hw2 => by
            have hval := (mem_filter.mp hw2).2
            rcases mem_union.mp hw1 with ha | ha <;> have := (mem_filter.mp ha).2 <;> omega
          have hsub : G_neg.G.W ∪ G.Wp p (k + 1) ⊆ G.G.W := union_subset
            (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
          have hle := WBGraph.vWeight_mono G.G.μ_pos hsub
          rw [WBGraph.vWeight, sum_union hdisj] at hle
          change WBGraph.vWeight G.G.μ G_neg.G.W + WBGraph.vWeight G.G.μ (G.Wp p (k + 1)) ≤ WBGraph.vWeight G.G.μ G.G.W at hle
          rw [div_le_iff₀ hW_pos]; have : y * WBGraph.vWeight G.G.μ G.G.W = WBGraph.vWeight G.G.μ (G.Wp p (k + 1)) := by
            simp only [y]; field_simp
          linarith
        have h1_pos : 0 < (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := by
          have := hfac_pos k k; rwa [if_pos (And.intro rfl hkp_neg)] at this
        have hx1 : 0 < 1 - x := by
          have : P.C₂ / p < 1 / 4 := by
            have : 10 ^ 4 * P.M * P.C₂ ≤ P.C₆ := (le_max_left _ _).trans (le_max_right _ _)
            rw [div_lt_iff₀ hp_pos]; nlinarith [P.hM, P.C₂_ge]
          linarith
        have hy1 : 0 < 1 - y := by
          have : P.C₂ / p < 1 / 4 := by
            have : 10 ^ 4 * P.M * P.C₂ ≤ P.C₆ := (le_max_left _ _).trans (le_max_right _ _)
            rw [div_lt_iff₀ hp_pos]; nlinarith [P.hM, P.C₂_ge]
          linarith
        by_cases hnt_neg : G_neg.NonTrivial
        · have hprod_eq : ∏ q ∈ G_neg.P, (q : ℝ) ^ (G_neg.f q - G_neg.g q).natAbs =
              ∏ q ∈ G.P, (q : ℝ) ^ (G.f q - G.g q).natAbs := by
            simp only [G_neg, restrictPNeg]
            rw [prod_insert hp_not, Function.update_self, Function.update_self, sub_self, Int.natAbs_zero, pow_zero, one_mul]
            refine prod_congr rfl fun q hq => ?_
            have hne : q ≠ p := fun h => hp_not (h ▸ hq)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
          have htw_lt : G_neg.G.thetaWeight P.θ <
              ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) * G.G.thetaWeight P.θ := by
            simp only [quality, hprod_eq] at h1
            have hprod_pos : 0 < ∏ q ∈ G.P, (q : ℝ) ^ (G.f q - G.g q).natAbs :=
              prod_pos fun q hq => pow_pos (by exact_mod_cast (G.P_prime q hq).pos) _
            nlinarith
          rw [WBGraph.thetaWeight_eq_div P.θ hnt_neg, WBGraph.thetaWeight_eq_div P.θ hG] at htw_lt
          have hVn := hnt_neg.vWeight_V_pos
          have hWn := hnt_neg.vWeight_W_pos
          have hpow : E_main ^ P.θ < ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) *
              (1 - x) ^ (P.θ - 1) * (1 - y) ^ (P.θ - 1) := by
            have hdiv_lt : (WBGraph.eWeight G.G.μ G_neg.G.E / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ <
                ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) *
                (WBGraph.vWeight G.G.μ G_neg.G.V / WBGraph.vWeight G.G.μ G.G.V) ^ (P.θ - 1) *
                (WBGraph.vWeight G.G.μ G_neg.G.W / WBGraph.vWeight G.G.μ G.G.W) ^ (P.θ - 1) := by
              have hμ_eq : G_neg.G.μ = G.G.μ := rfl
              rw [hμ_eq] at htw_lt hVn hWn
              rw [Real.div_rpow (show 0 ≤ WBGraph.eWeight G.G.μ G_neg.G.E from hnt_neg.eWeight_pos.le) hE_pos.le,
                  Real.div_rpow hVn.le hV_pos.le, Real.div_rpow hWn.le hW_pos.le]
              have hd1 : 0 < WBGraph.vWeight G.G.μ G_neg.G.V ^ (P.θ - 1) * WBGraph.vWeight G.G.μ G_neg.G.W ^ (P.θ - 1) :=
                mul_pos (Real.rpow_pos_of_pos hVn _) (Real.rpow_pos_of_pos hWn _)
              have hd2 : 0 < WBGraph.vWeight G.G.μ G.G.V ^ (P.θ - 1) * WBGraph.vWeight G.G.μ G.G.W ^ (P.θ - 1) :=
                mul_pos (Real.rpow_pos_of_pos hV_pos _) (Real.rpow_pos_of_pos hW_pos _)
              rw [div_lt_iff₀ hd1] at htw_lt
              have hE_p : 0 < WBGraph.eWeight G.G.μ G.G.E ^ P.θ := Real.rpow_pos_of_pos hE_pos _
              rw [div_lt_iff₀ hE_p]
              have hrhs_eq : ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) *
                  (WBGraph.vWeight G.G.μ G_neg.G.V ^ (P.θ - 1) / WBGraph.vWeight G.G.μ G.G.V ^ (P.θ - 1)) *
                  (WBGraph.vWeight G.G.μ G_neg.G.W ^ (P.θ - 1) / WBGraph.vWeight G.G.μ G.G.W ^ (P.θ - 1)) *
                  WBGraph.eWeight G.G.μ G.G.E ^ P.θ =
                  ((1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) *
                  (WBGraph.eWeight G.G.μ G.G.E ^ P.θ /
                    (WBGraph.vWeight G.G.μ G.G.V ^ (P.θ - 1) * WBGraph.vWeight G.G.μ G.G.W ^ (P.θ - 1))) *
                  (WBGraph.vWeight G.G.μ G_neg.G.V ^ (P.θ - 1) * WBGraph.vWeight G.G.μ G_neg.G.W ^ (P.θ - 1)) := by
                field_simp [(Real.rpow_pos_of_pos hV_pos (P.θ - 1)).ne', (Real.rpow_pos_of_pos hW_pos (P.θ - 1)).ne']
              rw [hrhs_eq]; exact htw_lt
            refine hdiv_lt.trans_le ?_
            have h1_nn : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) := h1_pos.le
            have hθ1_nn : 0 ≤ P.θ - 1 := by linarith [P.θ_gt_two]
            have hVx := Real.rpow_le_rpow (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le) hV_sub hθ1_nn
            have hWy := Real.rpow_le_rpow (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le) hW_sub hθ1_nn
            exact mul_le_mul (mul_le_mul_of_nonneg_left hVx h1_nn) hWy
              (Real.rpow_nonneg (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le) _)
              (mul_nonneg h1_nn (Real.rpow_nonneg hx1.le _))
          have hθ_pos : 0 < P.θ := by linarith [P.θ_gt_two]
          have htake := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg (WBGraph.eWeight_nonneg G.G.μ_pos _) hE_pos.le) _)
            hpow (show 0 < 1 / P.θ by positivity)
          rw [← Real.rpow_mul (div_nonneg (WBGraph.eWeight_nonneg G.G.μ_pos _) hE_pos.le),
              mul_one_div_cancel hθ_pos.ne', Real.rpow_one,
              Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow h1_pos.le (by positivity),
              ← Real.rpow_mul hx1.le, ← Real.rpow_mul hy1.le, mul_one_div] at htake
          exact htake
        · have hemp : G_neg.G.E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnt_neg
          have h0 : E_main = 0 := by simp [E_main, hemp, WBGraph.eWeight]
          rw [h0]; positivity
      have h1p_pos : 0 < 1 - 1 / (p : ℝ) ^ (1 + P.τ / 4) := by
        have : (2 : ℝ) ≤ (p : ℝ) ^ (1 + P.τ / 4) := by
          calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact_mod_cast hpp.two_le
            _ ≤ (p : ℝ) ^ (1 + P.τ / 4) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith [P.τ_pos])
        have : 1 / (p : ℝ) ^ (1 + P.τ / 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have hL_le : E_L ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) *
          x ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by
        have h_er := edge_ratio_le_of_quality_le (θ := P.θ) (by linarith [P.θ_gt_two]) hG hpp hp_not (k + 1) k
          h1p_pos.le (by linarith)
        have hW_le1 : (WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) ≤ 1 :=
          Real.rpow_le_one (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le)
            ((div_le_one hW_pos).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _)))
            (div_nonneg (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
        have habs : (k + 1 - k).natAbs = 1 := by omega
        rw [habs, Nat.cast_one, neg_div] at h_er
        calc E_L ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) * x ^ ((P.θ - 1) / P.θ) *
              (WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
              (p : ℝ) ^ (-(1 / P.θ)) := h_er
          _ ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) * x ^ ((P.θ - 1) / P.θ) * 1 *
              (p : ℝ) ^ (-(1 / P.θ)) := by gcongr
          _ = (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) * x ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by ring
      have hR_le : E_R ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) *
          y ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by
        have h_er := edge_ratio_le_of_quality_le (θ := P.θ) (by linarith [P.θ_gt_two]) hG hpp hp_not k (k + 1)
          h1p_pos.le (by linarith)
        have hV_le1 : (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ ((P.θ - 1) / P.θ) ≤ 1 :=
          Real.rpow_le_one (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le)
            ((div_le_one hV_pos).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _)))
            (div_nonneg (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
        have habs : (k - (k + 1)).natAbs = 1 := by omega
        rw [habs, Nat.cast_one, neg_div] at h_er
        calc E_R ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) *
              (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ ((P.θ - 1) / P.θ) *
              y ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := h_er
          _ ≤ (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) * 1 * y ^ ((P.θ - 1) / P.θ) *
              (p : ℝ) ^ (-(1 / P.θ)) := by gcongr
          _ = (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ^ (1 / P.θ) * y ^ ((P.θ - 1) / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by ring
      exact structured_three_subgraphs_contradiction hp_C₆ hx0 hx_le hy0 hy_le hE_sum hmain_lt hL_le hR_le
    · -- Case 2a / 2b: `k ≠ kp`!
      -- Every edge in `E_star` has `(e_p v, e_p w) ∈ {(k, k+1), (k+1, k)}` (if `k = kp - 1`) or `{(k-1, k), (k, k-1)}` (if `k = kp + 1`),
      -- and for `|k - kp| ≥ 2`, `E_star = ∅` (impossible since `μ(E*) ≥ μ(E)/2 > 0`).
      have hne_pair : E_star ⊆ G.Ep p k (k + 1) ∪ G.Ep p (k + 1) k ∪ (G.Ep p k (k - 1) ∪ G.Ep p (k - 1) k) := by
        intro e he
        have heE := (mem_filter.mp he).1
        have hpe := mem_product.mp (G.G.E_sub heE)
        have h5k := (mem_filter.mp he).2
        have h5kp := hstruct e heE
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5k h5kp
        rcases h5k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hpe.1, by omega⟩, mem_filter.mpr ⟨hpe.2, by omega⟩⟩⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hpe.1, by omega⟩, mem_filter.mpr ⟨hpe.2, by omega⟩⟩⟩))
        · exfalso; omega
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hpe.1, by omega⟩, mem_filter.mpr ⟨hpe.2, by omega⟩⟩⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨heE, mem_product.mpr
            ⟨mem_filter.mpr ⟨hpe.1, by omega⟩, mem_filter.mpr ⟨hpe.2, by omega⟩⟩⟩))
      have hew_nn : ∀ e : ℚ × ℚ, 0 ≤ G.G.μ e.1 * G.G.μ e.2 := fun e => mul_nonneg (G.G.μ_pos e.1).le (G.G.μ_pos e.2).le
      have hsum4 : WBGraph.eWeight G.G.μ G.G.E / 2 ≤
          WBGraph.eWeight G.G.μ (G.Ep p k (k + 1)) + WBGraph.eWeight G.G.μ (G.Ep p (k + 1) k) +
          WBGraph.eWeight G.G.μ (G.Ep p k (k - 1)) + WBGraph.eWeight G.G.μ (G.Ep p (k - 1) k) := by
        have h1 := WBGraph.eWeight_mono G.G.μ_pos hne_pair
        have h2 := sum_union_le_of_nonneg (s₁ := G.Ep p k (k + 1) ∪ G.Ep p (k + 1) k)
          (s₂ := G.Ep p k (k - 1) ∪ G.Ep p (k - 1) k) (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
        have h3 := sum_union_le_of_nonneg (s₁ := G.Ep p k (k + 1)) (s₂ := G.Ep p (k + 1) k)
          (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
        have h4 := sum_union_le_of_nonneg (s₁ := G.Ep p k (k - 1)) (s₂ := G.Ep p (k - 1) k)
          (f := fun e => G.G.μ e.1 * G.G.μ e.2) fun e _ => hew_nn e
        change WBGraph.eWeight G.G.μ _ ≤ WBGraph.eWeight G.G.μ _ + WBGraph.eWeight G.G.μ _ at h2 h3 h4
        linarith
      -- By pigeonhole, one of the 4 pairs `(i, j)` with `|i - j| = 1` has `μ(E_{p^i, p^j}) ≥ μ(E) / 8`,
      -- giving `q(G_{p^i, p^j}) / q(G) ≥ 8^{-θ} * p ≥ 1`!
      have hfrom_8 : ∀ i j : ℤ, (i - j).natAbs = 1 →
          WBGraph.eWeight G.G.μ G.G.E / 8 ≤ WBGraph.eWeight G.G.μ (G.Ep p i j) →
          G.quality P.θ ≤ (G.restrictP p hpp hp_not i j).quality P.θ := by
        intro i j hij h8
        have hEij_pos : 0 < WBGraph.eWeight G.G.μ (G.Ep p i j) := by linarith [hG.eWeight_pos]
        obtain ⟨e, he⟩ := (WBGraph.eWeight_pos_iff G.G.μ_pos).mp hEij_pos
        have hVi : 0 < WBGraph.vWeight G.G.μ (G.Vp p i) :=
          (WBGraph.vWeight_pos_iff G.G.μ_pos).mpr ⟨e.1, (mem_product.mp (mem_inter.mp he).2).1⟩
        have hWj : 0 < WBGraph.vWeight G.G.μ (G.Wp p j) :=
          (WBGraph.vWeight_pos_iff G.G.μ_pos).mpr ⟨e.2, (mem_product.mp (mem_inter.mp he).2).2⟩
        rw [← one_le_div hqG_pos, quality_restrictP_div (by linarith [P.θ_gt_two]) hG hpp hp_not i j hVi hWj, hij, pow_one]
        have h1 : (1 / 8 : ℝ) ^ P.θ ≤ (WBGraph.eWeight G.G.μ (G.Ep p i j) / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ :=
          Real.rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ hG.eWeight_pos]; linarith) (by linarith [P.θ_gt_two])
        have h2 : 1 ≤ (WBGraph.vWeight G.G.μ G.G.V / WBGraph.vWeight G.G.μ (G.Vp p i)) ^ (P.θ - 1) :=
          Real.one_le_rpow ((one_le_div hVi).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _))) (by linarith [P.θ_gt_two])
        have h3 : 1 ≤ (WBGraph.vWeight G.G.μ G.G.W / WBGraph.vWeight G.G.μ (G.Wp p j)) ^ (P.θ - 1) :=
          Real.one_le_rpow ((one_le_div hWj).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _))) (by linarith [P.θ_gt_two])
        have h8p : (1 : ℝ) ≤ (1 / 8 : ℝ) ^ P.θ * p := by
          have h83 : (1 / 512 : ℝ) ≤ (1 / 8 : ℝ) ^ P.θ := by
            calc (1 / 512 : ℝ) = (1 / 8 : ℝ) ^ (3 : ℝ) := by norm_num
              _ ≤ (1 / 8 : ℝ) ^ P.θ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [P.θ_lt])
          have hp512 : (512 : ℝ) ≤ p := by linarith [hp_C₂, P.C₂_ge]
          nlinarith
        calc (1 : ℝ) ≤ (1 / 8 : ℝ) ^ P.θ * 1 * 1 * p := by linarith
          _ ≤ (WBGraph.eWeight G.G.μ (G.Ep p i j) / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ *
              (WBGraph.vWeight G.G.μ G.G.V / WBGraph.vWeight G.G.μ (G.Vp p i)) ^ (P.θ - 1) *
              (WBGraph.vWeight G.G.μ G.G.W / WBGraph.vWeight G.G.μ (G.Wp p j)) ^ (P.θ - 1) * p := by
              have hnn1 : 0 ≤ (WBGraph.eWeight G.G.μ (G.Ep p i j) / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ :=
                Real.rpow_nonneg (div_nonneg hEij_pos.le hG.eWeight_pos.le) _
              have hnn2 : 0 ≤ (WBGraph.vWeight G.G.μ G.G.V / WBGraph.vWeight G.G.μ (G.Vp p i)) ^ (P.θ - 1) :=
                Real.rpow_nonneg (div_nonneg hG.vWeight_V_pos.le hVi.le) _
              have hnn3 : 0 ≤ (WBGraph.vWeight G.G.μ G.G.W / WBGraph.vWeight G.G.μ (G.Wp p j)) ^ (P.θ - 1) :=
                Real.rpow_nonneg (div_nonneg hG.vWeight_W_pos.le hWj.le) _
              have h12 : (1 / 8 : ℝ) ^ P.θ * 1 ≤ (WBGraph.eWeight G.G.μ (G.Ep p i j) / WBGraph.eWeight G.G.μ G.G.E) ^ P.θ *
                  (WBGraph.vWeight G.G.μ G.G.V / WBGraph.vWeight G.G.μ (G.Vp p i)) ^ (P.θ - 1) :=
                mul_le_mul h1 h2 (by norm_num) hnn1
              have h123 := mul_le_mul h12 h3 (by norm_num) (mul_nonneg hnn1 hnn2)
              exact mul_le_mul_of_nonneg_right h123 hp_pos.le
      by_cases c1 : WBGraph.eWeight G.G.μ G.G.E / 8 ≤ WBGraph.eWeight G.G.μ (G.Ep p k (k + 1))
      · exact hfinish_exact k (k + 1) (hfrom_8 k (k + 1) (by omega) c1)
      by_cases c2 : WBGraph.eWeight G.G.μ G.G.E / 8 ≤ WBGraph.eWeight G.G.μ (G.Ep p (k + 1) k)
      · exact hfinish_exact (k + 1) k (hfrom_8 (k + 1) k (by omega) c2)
      by_cases c3 : WBGraph.eWeight G.G.μ G.G.E / 8 ≤ WBGraph.eWeight G.G.μ (G.Ep p k (k - 1))
      · exact hfinish_exact k (k - 1) (hfrom_8 k (k - 1) (by omega) c3)
      have c4 : WBGraph.eWeight G.G.μ G.G.E / 8 ≤ WBGraph.eWeight G.G.μ (G.Ep p (k - 1) k) := by linarith
      exact hfinish_exact (k - 1) k (hfrom_8 (k - 1) k (by omega) c4)
  · -- Case 1: `p ∈ R^♭(G)`
    rcases main_lemma_large_prime (P := P) hG hp hp_C₂ with ⟨G', hG'_ex, hG'_nt, hG'_max, hG'_P, hG'_R, hG'_q⟩ | ⟨k, hkV, hkW⟩
    · have hfg := hexact_le0 G' hG'_ex hG'_nt hG'_P
      refine ⟨G', hG'_ex.isNumExactSubgraph, hG'_nt, hG'_max, hG'_P, hG'_R, hfg.1, hfg.2, ?_⟩
      have hM1 : (1 : ℝ) ≤ if G'.f p ≠ G'.g p then P.M else 1 := by split_ifs <;> linarith [P.hM]
      have hq1 : G.quality P.θ ≤ G'.quality P.θ := by nlinarith
      calc G.quality P.θ * (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))
          = G.quality P.θ * ((1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4))) := by ring
        _ ≤ G.quality P.θ * 1 := mul_le_mul_of_nonneg_left (hfac_le1 _ _) hqG_pos.le
        _ ≤ G'.quality P.θ := by linarith
    · -- Since `p ∉ RSharp P` but `k` exists, there is `i ≠ j` with `q(G_{p^i, p^j}) ≥ M * q(G) ≥ q(G)`
      have hfail : ¬ (∀ (hp' : p.Prime) (hnot' : p ∉ G.P) (i j : ℤ), i ≠ j →
          (G.restrictP p hp' hnot' i j).quality P.θ < P.M * G.quality P.θ) := fun hall =>
        hsharp (mem_filter.mpr ⟨hp, ⟨k, hkV, hkW⟩, hall⟩)
      push Not at hfail
      obtain ⟨_, _, i, j, _, hq⟩ := hfail
      exact hfinish_exact i j (by nlinarith [P.hM])

/-- Proposition 6.4 (`prop:IterationStep2-denominators`, Section 9 of KLL25):
When `G` is maximal, non-trivial, structured, `R(G) ⊆ {p > C₆}`, and `R_-(G) ≠ ∅`,
we can enlarge `P` inside `P ∪ R_-(G)` with a maximal numerator-exact GCD subgraph. -/
theorem iteration_step_2_denominators {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    (hmax : G.IsMaximal P.θ) (hstruct : G.IsStructured)
    (hR_big : ∀ p ∈ G.R, P.C₆ < (p : ℝ)) (hneg : G.RNeg.Nonempty) :
    ∃ G' : GCDGraph, G'.IsNumExactSubgraph G ∧ G'.NonTrivial ∧ G'.IsMaximal P.θ ∧
      G.P ⊂ G'.P ∧ G'.P ⊆ G.P ∪ G.RNeg ∧ G'.RNeg ⊂ G.RNeg ∧ G'.RPos ⊆ G.RPos ∧
      (∀ p ∈ G'.P \ G.P, G'.f p ≤ 0 ∧ G'.g p ≤ 0) ∧
      G.quality P.θ * ∏ p ∈ G'.P \ G.P,
        (1 - (if G'.f p = G'.g p ∧ G'.f p < 0 then 1 else 0) / (p : ℝ)) ^ 2 *
        (1 - 1 / (p : ℝ) ^ (1 + P.τ / 4)) ≤ G'.quality P.θ := by
  obtain ⟨p, hp_neg⟩ := hneg
  have hpR : p ∈ G.R := (mem_filter.mp hp_neg).1
  have hp_le0 := (mem_filter.mp hp_neg).2
  have hp_not := (mem_R_iff.mp hpR).2.1
  obtain ⟨kp, hkp⟩ := hstruct p hpR
  have hkp_ne := structured_k_ne_zero hpR hkp
  have hkp_neg : kp < 0 := by
    obtain ⟨hpp, _, e, he, hdvd⟩ := mem_R_iff.mp hpR
    have hle := hp_le0 e he
    have h5 := hkp e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h5
    by_contra hge; push Not at hge
    have h01 : padicValRatInt p e.1 = 0 := by omega
    have h02 : padicValRatInt p e.2 = 0 := by omega
    have hv := G.V_pos e.1 (mem_product.mp (G.G.E_sub he)).1
    have hw := G.W_pos e.2 (mem_product.mp (G.G.E_sub he)).2
    rcases hpp.dvd_mul.mp hdvd with h1 | h2
    · exact absurd ((padicValRatInt_pos_iff hpp hv).mpr (h1.trans (Nat.gcd_dvd_left _ _))) (by omega)
    · exact absurd ((padicValRatInt_neg_iff hpp).mpr (h2.trans (Nat.gcd_dvd_left _ _))) (by omega)
  obtain ⟨G', hG'_ne, hG'_nt, hG'_max, hG'_P, hG'_R, hfp, hgp, hq⟩ :=
    main_lemma_structured_neg hG hmax hpR (hR_big p hpR) hkp_neg hkp
  have hsdiff : G'.P \ G.P = {p} := by
    rw [hG'_P]; ext q; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | h; rfl; exact absurd h h2, fun h => ⟨Or.inl h, h ▸ hp_not⟩⟩
  refine ⟨G', hG'_ne, hG'_nt, hG'_max, ?_, ?_, ?_, RPos_mono_subgraph hG'_ne.1 hstruct, ?_, ?_⟩
  · rw [hG'_P]; exact ssubset_insert hp_not
  · rw [hG'_P]; exact insert_subset (mem_union_right _ hp_neg) subset_union_left
  · refine ssubset_of_subset_of_ne (RNeg_mono_subgraph hG'_ne.1 hstruct) fun heq => ?_
    have hp_in : p ∈ G'.R := (mem_filter.mp (heq ▸ hp_neg)).1
    exact (mem_erase.mp (hG'_R hp_in)).1 rfl
  · intro q hq'; rw [hsdiff, mem_singleton] at hq'; subst hq'; exact ⟨hfp, hgp⟩
  · rw [hsdiff, prod_singleton]; linarith

end GCDGraph

end Erdos143
