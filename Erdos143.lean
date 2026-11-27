import Erdos143.OverlapRational
import Erdos143.RationalProp

/-!
# Erdős Problem #143 (Koukoulopoulos–Lamzouri–Lichtman 2025, `arXiv:2502.09539`)

Complete, unconditional, clean-room formalization of Theorem 1 of Koukoulopoulos,
Lamzouri, and Lichtman (*"Erdős's integer dilation approximation problem and GCD graphs"*,
Feb 2025), proving **Erdős Problem #143, Part (i)**:

- `Erdos143.erdos_143_log_sum`: For every well-separated set `A ⊆ (1, ∞)`
  (`|k * x - y| ≥ 1` for all `x ≠ y ∈ A` and `k ≥ 1`),
  `(∑ α ∈ (A ∩ Set.Icc 1 x).toFinset, 1 / α) / Real.log x → 0` as `x → ∞`.
- `Erdos143.erdos_143.parts.i`: For every well-separated set `A`,
  `liminf (fun x => (A ∩ Set.Icc 1 x).ncard / x) atTop = 0`.
-/

namespace Erdos143

open Finset Nat Real MeasureTheory Filter Topology
open scoped Classical

private lemma tsum_inv_eq_finset_sum {S : Set ℝ} (hS : S.Finite) :
    (∑' α : S, (1 : ℝ) / (α : ℝ)) = ∑ α ∈ hS.toFinset, (1 : ℝ) / α := by
  have : Fintype S := hS.fintype
  rw [tsum_fintype, ← Finset.sum_coe_sort hS.toFinset (fun α => (1 : ℝ) / α)]
  refine Finset.sum_bij (fun (a : S) _ => ⟨a.1, hS.mem_toFinset.mpr a.2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↑hS.toFinset → ℝ) h))
    (fun b _ => ⟨⟨b.1, hS.mem_toFinset.mp b.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b ∈ s.biUnion t, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← sum_union_inter]
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b hb =>
        hf b (mem_biUnion.mpr ⟨a, mem_insert_self a s, (mem_inter.mp hb).1⟩)
      linarith
    exact h1.trans (add_le_add le_rfl (ih fun b hb => by
      obtain ⟨x, hx, hbx⟩ := mem_biUnion.mp hb
      exact hf b (mem_biUnion.mpr ⟨x, mem_insert_of_mem hx, hbx⟩)))

/-! ### Part 1: 1-Spaced Sets, Reduction to `[2, ∞)`, and Discrete Abel Summation -/

private lemma one_spaced_inter_Icc_finite {A : Set ℝ}
    (h1sp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ |x - y|) (x : ℝ) :
    (A ∩ Set.Icc (1 : ℝ) x).Finite := by
  have hinj : Set.InjOn (fun t : ℝ => ⌊t⌋₊) (A ∩ Set.Icc 1 x) := by
    intro a ha b hb hfl
    dsimp only at hfl
    by_contra hne
    have h1 := h1sp a ha.1 b hb.1 hne
    have ha1 : (⌊a⌋₊ : ℝ) ≤ a ∧ a < (⌊a⌋₊ : ℝ) + 1 :=
      ⟨Nat.floor_le (by linarith [ha.2.1]), Nat.lt_floor_add_one a⟩
    have hb1 : (⌊b⌋₊ : ℝ) ≤ b ∧ b < (⌊b⌋₊ : ℝ) + 1 :=
      ⟨Nat.floor_le (by linarith [hb.2.1]), Nat.lt_floor_add_one b⟩
    rw [hfl] at ha1
    have hlt : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hmaps : Set.MapsTo (fun t : ℝ => ⌊t⌋₊) (A ∩ Set.Icc 1 x) (Icc 0 ⌊x⌋₊ : Set ℕ) := fun t ht => by
    simp only [mem_coe, mem_Icc]
    exact ⟨Nat.zero_le _, Nat.floor_mono ht.2.2⟩
  exact Set.Finite.of_finite_image ((Finset.finite_toSet (Icc 0 ⌊x⌋₊)).subset hmaps.image_subset) hinj

private lemma one_spaced_ncard_le {A : Set ℝ}
    (h1sp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ |x - y|) {x : ℝ} (hx : 1 ≤ x) :
    ((A ∩ Set.Icc (1 : ℝ) x).ncard : ℝ) ≤ x + 1 := by
  have hfin := one_spaced_inter_Icc_finite h1sp x
  set S : Finset ℝ := hfin.toFinset
  have hinj : Set.InjOn (fun t : ℝ => ⌊t⌋₊) ↑S := fun a ha b hb hfl => by
    dsimp only at hfl
    have ha' := hfin.mem_toFinset.mp ha
    have hb' := hfin.mem_toFinset.mp hb
    by_contra hne
    have h1 := h1sp a ha'.1 b hb'.1 hne
    have ha1 : (⌊a⌋₊ : ℝ) ≤ a ∧ a < (⌊a⌋₊ : ℝ) + 1 :=
      ⟨Nat.floor_le (by linarith [ha'.2.1]), Nat.lt_floor_add_one a⟩
    have hb1 : (⌊b⌋₊ : ℝ) ≤ b ∧ b < (⌊b⌋₊ : ℝ) + 1 :=
      ⟨Nat.floor_le (by linarith [hb'.2.1]), Nat.lt_floor_add_one b⟩
    rw [hfl] at ha1
    have hlt : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : S.image (fun t => ⌊t⌋₊) ⊆ Icc 1 ⌊x⌋₊ := fun n hn => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    have ht' := hfin.mem_toFinset.mp ht
    exact mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast ht'.2.1), Nat.floor_mono ht'.2.2⟩
  have hcard : S.card ≤ ⌊x⌋₊ := by
    calc S.card = (S.image (fun t => ⌊t⌋₊)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 ⌊x⌋₊).card := card_le_card hsub
      _ = ⌊x⌋₊ := by rw [Nat.card_Icc]; omega
  have hnc : (A ∩ Set.Icc (1 : ℝ) x).ncard = S.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hnc]
  calc (S.card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ x := Nat.floor_le (by linarith)
    _ ≤ x + 1 := by linarith

private lemma wellSeparated_no_nat_multiple {A : Set ℝ}
    (hgt1 : A ⊆ Set.Ioi (1 : ℝ))
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y|)
    {α β : ℝ} (hα : α ∈ A) (hβ : β ∈ A) (hne : α ≠ β) (k : ℕ) :
    α ≠ (k : ℝ) * β := by
  intro heq
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_mul] at heq
    have : 1 < α := hgt1 hα
    linarith
  · have h1 := hsep β hβ α hα hne.symm k (Nat.pos_of_ne_zero hk0)
    rw [heq, sub_self, abs_zero] at h1
    linarith

private lemma abel_sum_identity (c : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, c k / (k : ℝ) =
      (∑ k ∈ Icc 1 N, c k) / (N : ℝ) +
      ∑ k ∈ Icc 1 (N - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hsub : n + 1 - 1 = n := by omega
      have hpred : (n - 1) + 1 = n := by omega
      have hrhs_split : ∑ k ∈ Icc 1 n, (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
          (∑ k ∈ Icc 1 (n - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Icc 1 n, c j) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
        have h := sum_Icc_succ_top
          (f := fun k => (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))
          (by omega : 1 ≤ (n - 1) + 1)
        rwa [hpred] at h
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih hn1, hsub,
          sum_Icc_succ_top (by omega : 1 ≤ n + 1), hrhs_split]
      ring

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div hn_pos.ne' (by positivity)] at h1
        have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hn1]

private lemma harmonic_tail_ge_log_diff {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Icc M (N - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp
    · have hMn : M ≤ n := by omega
      have hsub : n + 1 - 1 = n := by omega
      have hpred : (n - 1) + 1 = n := by omega
      rw [hsub, ← hpred, sum_Icc_succ_top (by omega : M ≤ (n - 1) + 1), hpred]
      have hstep : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have h2 : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hih := ih hMn
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      linarith

/-- Discrete Abel summation (upper): density `→ 0` implies log-sum `/ log x → 0`. -/
private lemma tendsto_log_sum_of_tendsto_density {A : Set ℝ}
    (h1sp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ |x - y|)
    (hdens : Tendsto (fun T : ℝ => ((A ∩ Set.Icc (1 : ℝ) T).ncard : ℝ) / T) atTop (nhds 0)) :
    Tendsto (fun x : ℝ => (∑' α : ↑(A ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hdens) (ε / 8) (by positivity)
  set M : ℕ := max 2 (⌈max X₀ 2⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_bound : ∀ n : ℕ, M ≤ n → ((A ∩ Set.Icc (1 : ℝ) (n : ℝ)).ncard : ℝ) ≤ (ε / 8) * (n : ℝ) := fun n hn => by
    have hn_ge : X₀ ≤ (n : ℝ) := by
      have h1 : ⌈max X₀ 2⌉₊ ≤ M := by omega
      have h2 : max X₀ 2 ≤ (⌈max X₀ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max X₀ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h1.trans hn)
      linarith [le_max_left X₀ 2]
    have hdist := hX₀ (n : ℝ) hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (div_le_iff₀ hn_pos).mp hdist.le
  set C_M : ℝ := ∑ k ∈ Icc 1 (M - 1), ((k : ℝ) + 2) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
  have hCM_nn : 0 ≤ C_M := sum_nonneg fun k hk => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hdiff : (0 : ℝ) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [one_div_le_one_div_of_le (by linarith) hle]
    exact mul_nonneg (by linarith) hdiff
  set X₁ : ℝ := max ((M : ℝ) + 2) (Real.exp ((4 * (C_M + ε + 1)) / ε))
  refine ⟨X₁, fun x hx => ?_⟩
  have hxM : (M : ℝ) + 2 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_large : (4 * (C_M + ε + 1)) / ε ≤ Real.log x := by
    have h1 := (le_max_right ((M : ℝ) + 2) _).trans hx
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hfin := one_spaced_inter_Icc_finite h1sp x
  set S : Finset ℝ := hfin.toFinset
  rw [tsum_inv_eq_finset_sum hfin]
  have hS_mem : ∀ α, α ∈ S ↔ α ∈ A ∧ 1 ≤ α ∧ α ≤ x := fun α => by
    simp only [S, hfin.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc]
  have hsum_nn : 0 ≤ ∑ α ∈ S, (1 : ℝ) / α := sum_nonneg fun α hα => by
    have := ((hS_mem α).mp hα).2.1; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum_nn hlog_pos.le)]
  -- Partition `S` by `k = ⌊α⌋₊ ∈ Icc 1 N` where `N = ⌊x⌋₊ ≥ M + 1`
  set N : ℕ := ⌊x⌋₊
  have hMN : M + 1 ≤ N := by
    have : (M + 1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact this
  let c : ℕ → ℝ := fun k => ((S.filter (fun α => ⌊α⌋₊ = k)).card : ℝ)
  have hsum_le_c : ∑ α ∈ S, (1 : ℝ) / α ≤ ∑ k ∈ Icc 1 N, c k / (k : ℝ) := by
    have hmaps : ∀ α ∈ S, ⌊α⌋₊ ∈ Icc 1 N := fun α hα => by
      have h := (hS_mem α).mp hα
      exact mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast h.2.1), Nat.floor_mono h.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    calc ∑ α ∈ S.filter (fun α => ⌊α⌋₊ = k), (1 : ℝ) / α
        ≤ ∑ _α ∈ S.filter (fun α => ⌊α⌋₊ = k), (1 : ℝ) / (k : ℝ) := by
          refine sum_le_sum fun α hα => ?_
          have hfl : ⌊α⌋₊ = k := (mem_filter.mp hα).2
          have hα1 := ((hS_mem α).mp (mem_filter.mp hα).1).2.1
          have hkle : (k : ℝ) ≤ α := hfl ▸ Nat.floor_le (by linarith)
          exact one_div_le_one_div_of_le (by linarith) hkle
      _ = c k / (k : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
  have hpart_le : ∀ n : ℕ, ∑ k ∈ Icc 1 n, c k ≤ ((A ∩ Set.Icc (1 : ℝ) ((n + 1 : ℕ) : ℝ)).ncard : ℝ) := fun n => by
    have hfin_n := one_spaced_inter_Icc_finite h1sp ((n + 1 : ℕ) : ℝ)
    have hdisj : (Icc 1 n : Set ℕ).PairwiseDisjoint (fun k => S.filter (fun α => ⌊α⌋₊ = k)) :=
      fun a _ b _ hab => Finset.disjoint_left.mpr fun α h1 h2 =>
        hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hcard_eq : (∑ k ∈ Icc 1 n, (S.filter (fun α => ⌊α⌋₊ = k)).card) =
        ((Icc 1 n).biUnion (fun k => S.filter (fun α => ⌊α⌋₊ = k))).card :=
      (card_biUnion hdisj).symm
    have hsub : (Icc 1 n).biUnion (fun k => S.filter (fun α => ⌊α⌋₊ = k)) ⊆ hfin_n.toFinset := fun α hα => by
      obtain ⟨k, hk, hαk⟩ := mem_biUnion.mp hα
      have hSα := (hS_mem α).mp (mem_filter.mp hαk).1
      have hfl : ⌊α⌋₊ = k := (mem_filter.mp hαk).2
      have hlt : α < (k : ℝ) + 1 := hfl ▸ Nat.lt_floor_add_one α
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
      exact hfin_n.mem_toFinset.mpr ⟨hSα.1, hSα.2.1, by push_cast; linarith⟩
    have hnc : (A ∩ Set.Icc (1 : ℝ) ((n + 1 : ℕ) : ℝ)).ncard = hfin_n.toFinset.card :=
      Set.ncard_eq_toFinset_card _ hfin_n
    rw [hnc]
    have : ∑ k ∈ Icc 1 n, c k = ((∑ k ∈ Icc 1 n, (S.filter (fun α => ⌊α⌋₊ = k)).card : ℕ) : ℝ) := by
      dsimp only [c]; push_cast; rfl
    rw [this, hcard_eq]
    exact_mod_cast card_le_card hsub
  rw [abel_sum_identity c N (by omega)] at hsum_le_c
  -- Bound the boundary term `(∑_{k=1}^N c k) / N ≤ ε / 4`
  have hbdry : (∑ k ∈ Icc 1 N, c k) / (N : ℝ) ≤ ε / 4 := by
    have h1 := (hpart_le N).trans (hM_bound (N + 1) (by omega))
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      push_cast; linarith
    rw [div_le_iff₀ hN_pos]
    calc ∑ k ∈ Icc 1 N, c k ≤ (ε / 8) * ((N + 1 : ℕ) : ℝ) := h1
      _ ≤ (ε / 8) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hN1 (by positivity)
      _ = ε / 4 * (N : ℝ) := by ring
  -- Split `∑ k ∈ Icc 1 (N - 1)` at `M - 1`
  have hsplit : ∑ k ∈ Icc 1 (N - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Icc 1 (M - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) +
      (∑ k ∈ Icc M (N - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by
    have hdisj : Disjoint (Icc 1 (M - 1)) (Icc M (N - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
    have hunion : Icc 1 (N - 1) = Icc 1 (M - 1) ∪ Icc M (N - 1) := by
      ext k; simp only [mem_Icc, mem_union]; omega
    rw [hunion, sum_union hdisj]
  have hhead : ∑ k ∈ Icc 1 (M - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ C_M := by
    refine sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hdiff : (0 : ℝ) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [one_div_le_one_div_of_le (by linarith) hle]
    have hSk : ∑ j ∈ Icc 1 k, c j ≤ (k : ℝ) + 2 := by
      have h1 := (hpart_le k).trans (one_spaced_ncard_le h1sp (by push_cast; linarith))
      push_cast at h1; linarith
    exact mul_le_mul_of_nonneg_right hSk hdiff
  have htail : ∑ k ∈ Icc M (N - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      (ε / 8) * (1 + Real.log x) := by
    have hterm : ∀ k ∈ Icc M (N - 1),
        (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ (ε / 8) * ((1 : ℝ) / (k : ℝ)) := fun k hk => by
      have hkM : M ≤ k := (mem_Icc.mp hk).1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hSk : ∑ j ∈ Icc 1 k, c j ≤ (ε / 8) * ((k + 1 : ℕ) : ℝ) :=
        (hpart_le k).trans (hM_bound (k + 1) (by omega))
      have hdiff_eq : (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      have hdiff_nn : 0 ≤ (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by rw [hdiff_eq]; positivity
      calc (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
          ≤ ((ε / 8) * ((k + 1 : ℕ) : ℝ)) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
            rw [← hdiff_eq]; exact mul_le_mul_of_nonneg_right hSk hdiff_nn
        _ = (ε / 8) * ((1 : ℝ) / (k : ℝ)) := by
            have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    calc ∑ k ∈ Icc M (N - 1), (∑ j ∈ Icc 1 k, c j) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Icc M (N - 1), (ε / 8) * ((1 : ℝ) / (k : ℝ)) := sum_le_sum hterm
      _ = (ε / 8) * ∑ k ∈ Icc M (N - 1), (1 : ℝ) / (k : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (ε / 8) * ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
          intro k hk; rw [mem_Icc] at hk ⊢; omega
      _ ≤ (ε / 8) * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N (by omega)) (by positivity)
      _ ≤ (ε / 8) * (1 + Real.log x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (Nat.floor_le (by linarith))))
            (by positivity)
  have htot : ∑ α ∈ S, (1 : ℝ) / α ≤ ε / 4 + C_M + (ε / 8) * (1 + Real.log x) := by
    linarith [hsum_le_c, hbdry, hsplit, hhead, htail]
  have hC_small : (C_M + ε + 1) / Real.log x ≤ ε / 4 := by
    rw [div_le_iff₀ hlog_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog_large (show (0 : ℝ) ≤ ε / 4 by positivity)
    have hrew : ε / 4 * (4 * (C_M + ε + 1) / ε) = C_M + ε + 1 := by field_simp
    linarith
  rw [div_lt_iff₀ hlog_pos]
  have h1 : C_M + ε / 4 + ε / 8 ≤ C_M + ε + 1 := by linarith
  have h2 : (C_M + ε + 1) ≤ (ε / 4) * Real.log x := (div_le_iff₀ hlog_pos).mp hC_small
  linarith

/-- Discrete Abel summation (lower): `log-sum / log x → 0` implies `liminf |A ∩ [1, x]| / x = 0`. -/
private lemma liminf_density_eq_zero_of_log_sum {A : Set ℝ}
    (hgt1 : A ⊆ Set.Ioi (1 : ℝ))
    (h1sp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ |x - y|)
    (hlog : Tendsto (fun x : ℝ => (∑' α : ↑(A ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x)
      atTop (nhds 0)) :
    liminf (fun x : ℝ => ((A ∩ Set.Icc (1 : ℝ) x).ncard : ℝ) / x) atTop = 0 := by
  set f : ℝ → ℝ := fun x => ((A ∩ Set.Icc (1 : ℝ) x).ncard : ℝ) / x
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨0, eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
    simp only [Set.mem_ofPred_eq, f]
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨2, eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
    simp only [Set.mem_ofPred_eq, f]
    rw [div_le_iff₀ (by linarith)]
    linarith [one_spaced_ncard_le h1sp hx]
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop f := hbdd_above.isCoboundedUnder_ge
  refine le_antisymm ?_ ?_
  · -- Show `liminf f atTop ≤ 0` by proving `liminf f atTop ≤ δ` for every `δ > 0`
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le ?_ hbdd_below
    -- Prove `∃ᶠ x in atTop, f x ≤ δ` by contradiction!
    by_contra hnotfreq
    rw [Filter.not_frequently] at hnotfreq
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hnotfreq
    set M : ℕ := max 2 (⌈max X₀ 2⌉₊ + 1)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_lo : ∀ n : ℕ, M ≤ n → δ * (n : ℝ) ≤ ((A ∩ Set.Icc (1 : ℝ) (n : ℝ)).ncard : ℝ) := fun n hn => by
      have hn_ge : X₀ ≤ (n : ℝ) := by
        have h1 : ⌈max X₀ 2⌉₊ ≤ M := by omega
        have h2 : max X₀ 2 ≤ (⌈max X₀ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈max X₀ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h1.trans hn)
        linarith [le_max_left X₀ 2]
      have hgt : δ < f (n : ℝ) := lt_of_not_ge (hX₀ (n : ℝ) hn_ge)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact (lt_div_iff₀ hn_pos).mp hgt |>.le
    -- Obtain `X₁` from `hlog` where `log_sum / log x < δ / 2`
    obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlog) (δ / 2) (by positivity)
    set N : ℕ := max (M + 2) (max (⌈X₁⌉₊ + 1) ((M + 1) ^ 4))
    have hMN : M + 2 ≤ N := le_max_left _ _
    have hN_ge_X1 : X₁ ≤ (N : ℝ) := by
      have h1 : ⌈X₁⌉₊ ≤ N := le_trans (by omega) (le_max_right _ _)
      exact (Nat.le_ceil X₁).trans (by exact_mod_cast h1)
    have hfinN := one_spaced_inter_Icc_finite h1sp (N : ℝ)
    have hN_hi : (∑ α ∈ hfinN.toFinset, (1 : ℝ) / α) / Real.log (N : ℝ) < δ / 2 := by
      have hd := hX₁ (N : ℝ) hN_ge_X1
      rw [tsum_inv_eq_finset_sum hfinN] at hd
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hnn : 0 ≤ ∑ α ∈ hfinN.toFinset, (1 : ℝ) / α := sum_nonneg fun α hα => by
        have := (hfinN.mem_toFinset.mp hα).2.1; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn hlog_pos.le)] at hd
      exact hd
    -- Lower-bound `∑ α ∈ hfinN.toFinset, 1 / α` by `δ * (log N - log (M + 1))`
    let S_fn : ℕ → ℝ := fun k => ((A ∩ Set.Icc (1 : ℝ) (k : ℝ)).ncard : ℝ)
    have hS1 : S_fn 1 = 0 := by
      have hemp : A ∩ Set.Icc (1 : ℝ) (1 : ℝ) = ∅ := by
        ext α; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hα h12
        have : 1 < α := hgt1 hα
        linarith
      simp only [S_fn, Nat.cast_one, hemp, Set.ncard_empty, Nat.cast_zero]
    have hlo_sum : ∑ k ∈ Icc 1 (N - 1), (S_fn (k + 1) - S_fn k) / ((k + 1 : ℕ) : ℝ) ≤
        ∑ α ∈ hfinN.toFinset, (1 : ℝ) / α := by
      let G : ℕ → Finset ℝ := fun k => hfinN.toFinset.filter (fun α => (k : ℝ) < α ∧ α ≤ ((k + 1 : ℕ) : ℝ))
      have hdisj : (Icc 1 (N - 1) : Set ℕ).PairwiseDisjoint G := fun a _ b _ hab =>
        Finset.disjoint_left.mpr fun α h1 h2 => by
          have ha := (mem_filter.mp h1).2
          have hb := (mem_filter.mp h2).2
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
            linarith
          · have : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hgt
            linarith
      have hunion : (Icc 1 (N - 1)).biUnion G = hfinN.toFinset := by
        ext α; simp only [mem_biUnion, mem_Icc, G, mem_filter]
        constructor
        · rintro ⟨_, _, hα, _⟩; exact hα
        · intro hα
          have hmem := hfinN.mem_toFinset.mp hα
          have hαgt1 : 1 < α := hgt1 hmem.1
          set k := ⌈α⌉₊ - 1
          have hceil_ge2 : 2 ≤ ⌈α⌉₊ := by
            by_contra hlt; push Not at hlt
            have : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
            have : (⌈α⌉₊ : ℝ) ≤ 1 := by exact_mod_cast (show ⌈α⌉₊ ≤ 1 by omega)
            linarith
          have hceil_leN : ⌈α⌉₊ ≤ N := Nat.ceil_le.mpr hmem.2.2
          refine ⟨k, ⟨by omega, by omega⟩, hα, ?_, ?_⟩
          · have hlt : (k : ℝ) < α := by
              by_contra hle; push Not at hle
              have : ⌈α⌉₊ ≤ k := Nat.ceil_le.mpr hle
              omega
            exact hlt
          · have heq : k + 1 = ⌈α⌉₊ := by omega
            rw [heq]; exact Nat.le_ceil α
      rw [← hunion, sum_biUnion hdisj]
      refine sum_le_sum fun k hk => ?_
      have hk_le : k + 1 ≤ N := by have := (mem_Icc.mp hk).2; omega
      have hcard_G : (G k).card = (A ∩ Set.Icc (1 : ℝ) ((k + 1 : ℕ) : ℝ)).ncard - (A ∩ Set.Icc (1 : ℝ) (k : ℝ)).ncard := by
        have hfk := one_spaced_inter_Icc_finite h1sp (k : ℝ)
        have hfk1 := one_spaced_inter_Icc_finite h1sp ((k + 1 : ℕ) : ℝ)
        have hsub : hfk.toFinset ⊆ hfk1.toFinset := fun α hα => by
          have h := hfk.mem_toFinset.mp hα
          exact hfk1.mem_toFinset.mpr ⟨h.1, h.2.1, h.2.2.trans (by push_cast; linarith)⟩
        have hG_eq : G k = hfk1.toFinset \ hfk.toFinset := by
          ext α; simp only [G, mem_filter, hfinN.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc,
            Finset.mem_sdiff, hfk1.mem_toFinset, hfk.mem_toFinset]
          constructor
          · rintro ⟨⟨hαA, h1, _⟩, hgt, hle⟩
            exact ⟨⟨hαA, h1, hle⟩, fun h => by linarith [h.2.2]⟩
          · rintro ⟨⟨hαA, h1, hle⟩, hnot⟩
            have hgt : (k : ℝ) < α := by
              by_contra hle'; push Not at hle'
              exact hnot ⟨hαA, h1, hle'⟩
            have hleN : α ≤ (N : ℝ) := hle.trans (by exact_mod_cast hk_le)
            exact ⟨⟨hαA, h1, hleN⟩, hgt, hle⟩
        rw [hG_eq, card_sdiff_of_subset hsub,
            Set.ncard_eq_toFinset_card _ hfk1, Set.ncard_eq_toFinset_card _ hfk]
      have hmono_S : (A ∩ Set.Icc (1 : ℝ) (k : ℝ)).ncard ≤ (A ∩ Set.Icc (1 : ℝ) ((k + 1 : ℕ) : ℝ)).ncard :=
        Set.ncard_le_ncard (fun α hα => ⟨hα.1, hα.2.1, hα.2.2.trans (by push_cast; linarith)⟩)
          (one_spaced_inter_Icc_finite h1sp ((k + 1 : ℕ) : ℝ))
      have hG_real : ((G k).card : ℝ) = S_fn (k + 1) - S_fn k := by
        rw [hcard_G, Nat.cast_sub hmono_S]
      calc (S_fn (k + 1) - S_fn k) / ((k + 1 : ℕ) : ℝ)
          = ∑ _α ∈ G k, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div, hG_real]
        _ ≤ ∑ α ∈ G k, (1 : ℝ) / α := by
            refine sum_le_sum fun α hα => ?_
            have h := (mem_filter.mp hα).2
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
            exact one_div_le_one_div_of_le (by linarith) h.2
    -- Apply summation by parts to `∑_{k=1}^{N-1} (S(k+1) - S(k)) / (k+1)`
    have hparts : ∑ k ∈ Icc 1 (N - 1), (S_fn (k + 1) - S_fn k) / ((k + 1 : ℕ) : ℝ) =
        S_fn N / (N : ℝ) - S_fn 1 / 2 +
        ∑ k ∈ Icc 2 (N - 1), S_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      have hsub_gen : ∀ n : ℕ, 2 ≤ n →
          ∑ k ∈ Icc 1 (n - 1), (S_fn (k + 1) - S_fn k) / ((k + 1 : ℕ) : ℝ) =
            S_fn n / (n : ℝ) - S_fn 1 / 2 +
            ∑ k ∈ Icc 2 (n - 1), S_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le hn with heq | hlt
          · have hm : m = 1 := by omega
            subst hm; simp; ring
          · have hm2 : 2 ≤ m := by omega
            have h1 : m + 1 - 1 = m := by omega
            have hpred : (m - 1) + 1 = m := by omega
            rw [h1, ← hpred, sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1),
                sum_Icc_succ_top (by omega : 2 ≤ (m - 1) + 1), hpred, ih hm2]
            have hne1 : (m : ℝ) ≠ 0 := by positivity
            have hne2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            ring
      exact hsub_gen N (by omega)
    have htail_lo : δ * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Icc 2 (N - 1), S_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      have hsub : Icc M (N - 1) ⊆ Icc 2 (N - 1) := fun k hk => by
        rw [mem_Icc] at hk ⊢; omega
      have hnn : ∀ k ∈ Icc 2 (N - 1), 0 ≤ S_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := fun k hk => by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (mem_Icc.mp hk).1; omega)
        have hdiff : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith [one_div_le_one_div_of_le (by linarith) hle]
        exact mul_nonneg (Nat.cast_nonneg _) hdiff
      calc δ * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ))
          ≤ δ * ∑ k ∈ Icc M (N - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (harmonic_tail_ge_log_diff (by omega) (by omega)) hδ.le
        _ = ∑ k ∈ Icc M (N - 1), δ / ((k + 1 : ℕ) : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ Icc M (N - 1), S_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun k hk => ?_
            have hkM : M ≤ k := (mem_Icc.mp hk).1
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
            have hdiff_eq : (1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            rw [hdiff_eq]
            have hSk := hM_lo k hkM
            calc δ / ((k + 1 : ℕ) : ℝ)
                = (δ * (k : ℝ)) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by field_simp
              _ ≤ S_fn k * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hSk (by positivity)
        _ ≤ ∑ k ∈ Icc 2 (N - 1), S_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnn k hk
    have hlog_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
      have hM4 : ((M + 1 : ℕ) : ℝ) ^ 4 ≤ (N : ℝ) := by
        have h1 : (M + 1) ^ 4 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
        exact_mod_cast h1
      have hlogM4 : 4 * Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hM4
        rwa [Real.log_pow] at h1
      have hlogN1 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by push_cast; linarith)
      have hlogM_nn : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 1 by omega))
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hSN_nn : 0 ≤ S_fn N / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hfinal : (δ / 2) * Real.log (N : ℝ) ≤ ∑ α ∈ hfinN.toFinset, (1 : ℝ) / α := by
      have h1 : δ * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ≤
          δ * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge hδ.le
      rw [hS1, zero_div, sub_zero] at hparts
      linarith
    have hcontra := (div_lt_iff₀ hlogN_pos).mp hN_hi
    linarith
  · -- Show `0 ≤ liminf f atTop`
    refine Filter.le_liminf_of_le hcobdd ?_
    exact eventually_atTop.mpr ⟨1, fun x hx => div_nonneg (Nat.cast_nonneg _) (by linarith)⟩

/-! ### Part 2: Lemma 2.13 (`lem:contribution of diagonal error terms`) -/

/-- For a 1-spaced finset `S ⊆ [M, ∞)` (`M ≥ 2`), `∑ x ∈ S, 1 / x^2 ≤ 1 / (M - 1)`. -/
private lemma sum_inv_sq_one_spaced {S : Finset ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hS_lo : ∀ α ∈ S, (M : ℝ) ≤ α)
    (hS_sp : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → 1 ≤ |α - β|) :
    ∑ α ∈ S, (1 : ℝ) / α ^ 2 ≤ 1 / ((M : ℝ) - 1) := by
  have hinj : Set.InjOn (fun α : ℝ => ⌊α⌋₊) ↑S := fun α hα β hβ hfl => by
    dsimp only at hfl
    by_contra hne
    have h1 := hS_sp α hα β hβ hne
    have hα0 : 0 ≤ α := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith [hS_lo α hα]
    have hβ0 : 0 ≤ β := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith [hS_lo β hβ]
    have hα1 : (⌊α⌋₊ : ℝ) ≤ α ∧ α < (⌊α⌋₊ : ℝ) + 1 := ⟨Nat.floor_le hα0, Nat.lt_floor_add_one α⟩
    have hβ1 : (⌊β⌋₊ : ℝ) ≤ β ∧ β < (⌊β⌋₊ : ℝ) + 1 := ⟨Nat.floor_le hβ0, Nat.lt_floor_add_one β⟩
    rw [hfl] at hα1
    have hlt : |α - β| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  set N : ℕ := max M (S.image (fun α => ⌊α⌋₊) |>.sup id)
  have hmaps : S.image (fun α => ⌊α⌋₊) ⊆ Icc M N := fun n hn => by
    obtain ⟨α, hα, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Nat.le_floor (hS_lo α hα),
      le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)⟩
  have htelesc : ∀ n : ℕ, M ≤ n →
      ∑ k ∈ Icc M n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hn with heq | hlt
      · rw [← heq]
        simp only [Icc_self, sum_singleton]
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
        rw [show (1 : ℝ) / ((M : ℝ) - 1) - 1 / (M : ℝ) = 1 / (((M : ℝ) - 1) * (M : ℝ)) by
          field_simp [show (M : ℝ) - 1 ≠ 0 by linarith, show (M : ℝ) ≠ 0 by linarith]; ring]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      · have hMm : M ≤ m := by omega
        rw [sum_Icc_succ_top (by omega : M ≤ m + 1)]
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [show (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
            push_cast; field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        linarith [ih hMm]
  calc ∑ α ∈ S, (1 : ℝ) / α ^ 2
      ≤ ∑ n ∈ S.image (fun α => ⌊α⌋₊), (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [sum_image hinj]
        refine sum_le_sum fun α hα => ?_
        have hMα : (M : ℝ) ≤ α := hS_lo α hα
        have hfl_ge : (M : ℝ) ≤ (⌊α⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hMα
        have hfl_le : (⌊α⌋₊ : ℝ) ≤ α := Nat.floor_le (by
          have : (2 : ℝ) ≤ M := by exact_mod_cast hM
          linarith)
        have hpos : (0 : ℝ) < (⌊α⌋₊ : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ M := by exact_mod_cast hM
          exact sq_pos_of_pos (by linarith)
        exact one_div_le_one_div_of_le hpos (sq_le_sq' (by linarith) hfl_le)
    _ ≤ ∑ n ∈ Icc M N, (1 : ℝ) / (n : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
    _ ≤ 1 / ((M : ℝ) - 1) - 1 / (N : ℝ) := htelesc N (le_max_left _ _)
    _ ≤ 1 / ((M : ℝ) - 1) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- **Lemma 2.13 (`lem:contribution of diagonal error terms`)**:
For any 1-spaced finset `C ⊆ [2, ∞)`,
`∑_{α ∈ C} ∑_{β ∈ C, β < α} κ(α) κ(β) (1/β + log(2β) / (α/β)) ≤ K_diag * ∑_{α ∈ C} κ(α)`. -/
private theorem diagonal_error_bound :
    ∃ K_diag > 0, ∀ C : Finset ℝ,
      (∀ α ∈ C, 2 ≤ α) →
      (∀ α ∈ C, ∀ β ∈ C, α ≠ β → 1 ≤ |α - β|) →
      ∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α),
          kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β)) ≤
        K_diag * ∑ α ∈ C, kappa α := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hM3⟩ := mertens_prod_one_sub_inv_p
  refine ⟨1 + 4 * c₂, by positivity, fun C hC2 hCsp => ?_⟩
  have hkappa_le_inv : ∀ α : ℝ, 2 ≤ α → kappa α ≤ 1 / α := fun α hα => by
    have hprod_le : ∏ p ∈ primesLE ⌊α⌋₊, (1 - (1 : ℝ) / p) ≤ 1 :=
      Finset.prod_le_one (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2])
        (fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
          linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity])
    calc kappa α = (1 / α) * ∏ p ∈ primesLE ⌊α⌋₊, (1 - (1 : ℝ) / p) := rfl
      _ ≤ (1 / α) * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 1 / α := mul_one _
  have hkappa_le_mert : ∀ α : ℝ, 2 ≤ α → kappa α ≤ c₂ / (α * Real.log α) := fun α hα => by
    calc kappa α = (1 / α) * ∏ p ∈ primesLE ⌊α⌋₊, (1 - (1 : ℝ) / p) := rfl
      _ ≤ (1 / α) * (c₂ / Real.log α) := mul_le_mul_of_nonneg_left (hM3 α hα).2 (by positivity)
      _ = c₂ / (α * Real.log α) := by ring
  -- Split into Term 1 (`1 / β`) and Term 2 (`log(2β) / (α / β)`)
  have hsplit : ∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α),
        kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β)) =
      (∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α), kappa α * kappa β * (1 / β)) +
      (∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α), kappa α * kappa β * (Real.log (2 * β) / (α / β))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun β _ => by ring
  rw [hsplit]
  -- Term 1: `≤ ∑ α ∈ C, kappa α`
  have hT1 : ∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α), kappa α * kappa β * (1 / β) ≤
      ∑ α ∈ C, kappa α := by
    refine sum_le_sum fun α hα => ?_
    have hκ_pos : 0 ≤ kappa α := (kappa_pos (by linarith [hC2 α hα])).le
    calc ∑ β ∈ C.filter (fun β => β < α), kappa α * kappa β * (1 / β)
        = kappa α * ∑ β ∈ C.filter (fun β => β < α), kappa β * (1 / β) := by
          rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
      _ ≤ kappa α * ∑ β ∈ C.filter (fun β => β < α), (1 : ℝ) / β ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun β hβ => ?_) hκ_pos
          have hβ2 := hC2 β (mem_filter.mp hβ).1
          calc kappa β * (1 / β) ≤ (1 / β) * (1 / β) :=
                mul_le_mul_of_nonneg_right (hkappa_le_inv β hβ2) (by positivity)
            _ = 1 / β ^ 2 := by ring
      _ ≤ kappa α * (1 / ((2 : ℕ) - 1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_inv_sq_one_spaced (M := 2) le_rfl
            (fun β hβ => by exact_mod_cast hC2 β (mem_filter.mp hβ).1)
            (fun a ha b hb hne => hCsp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)) hκ_pos
      _ = kappa α := by norm_num
  -- Term 2: swap order (`β` outer, `α > β` inner), `≤ 4 * c₂ * ∑ β ∈ C, kappa β`
  have hswap : ∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α), kappa α * kappa β * (Real.log (2 * β) / (α / β)) =
      ∑ β ∈ C, ∑ α ∈ C.filter (fun α => β < α), kappa α * kappa β * (Real.log (2 * β) / (α / β)) := by
    simp only [sum_filter]
    rw [sum_comm]
  have hT2 : ∑ α ∈ C, ∑ β ∈ C.filter (fun β => β < α), kappa α * kappa β * (Real.log (2 * β) / (α / β)) ≤
      4 * c₂ * ∑ β ∈ C, kappa β := by
    rw [hswap, mul_sum]
    refine sum_le_sum fun β hβ => ?_
    have hβ2 := hC2 β hβ
    have hκβ_pos : 0 ≤ kappa β := (kappa_pos (by linarith)).le
    have hlogβ_pos : 0 < Real.log β := Real.log_pos (by linarith)
    have hlog2β : Real.log (2 * β) ≤ 2 * Real.log β := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) hβ2]
    have hfl_ge2 : 2 ≤ ⌊β⌋₊ := Nat.le_floor (by exact_mod_cast hβ2)
    have hα_ge : ∀ α ∈ C.filter (fun α => β < α), ((⌊β⌋₊ + 1 : ℕ) : ℝ) ≤ α := fun α hα => by
      have hαC := (mem_filter.mp hα).1
      have hβα := (mem_filter.mp hα).2
      have h1 := hCsp α hαC β hβ hβα.ne'
      rw [abs_of_pos (by linarith)] at h1
      have hfl_le : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le (by linarith)
      push_cast; linarith
    have hinv_sq := sum_inv_sq_one_spaced (M := ⌊β⌋₊ + 1) (by omega) hα_ge
      (fun a ha b hb hne => hCsp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    have hfl_inv : (1 : ℝ) / (((⌊β⌋₊ + 1 : ℕ) : ℝ) - 1) ≤ 2 / β := by
      have hsimp : (((⌊β⌋₊ + 1 : ℕ) : ℝ) - 1) = (⌊β⌋₊ : ℝ) := by push_cast; ring
      rw [hsimp]
      have hfl_pos : (0 : ℝ) < ⌊β⌋₊ := by exact_mod_cast (show 0 < ⌊β⌋₊ by omega)
      rw [div_le_div_iff₀ hfl_pos (by linarith)]
      have hlt : β < (⌊β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one β
      have h2 : (1 : ℝ) ≤ ⌊β⌋₊ := by exact_mod_cast (show 1 ≤ ⌊β⌋₊ by omega)
      linarith
    calc ∑ α ∈ C.filter (fun α => β < α), kappa α * kappa β * (Real.log (2 * β) / (α / β))
        ≤ ∑ α ∈ C.filter (fun α => β < α), kappa β * (2 * c₂ * β) * (1 / α ^ 2) := by
          refine sum_le_sum fun α hα => ?_
          have hα2 := hC2 α (mem_filter.mp hα).1
          have hβα := (mem_filter.mp hα).2
          have hlog_le : Real.log β ≤ Real.log α := Real.log_le_log (by linarith) hβα.le
          have hκα : kappa α ≤ c₂ / (α * Real.log β) :=
            (hkappa_le_mert α hα2).trans (div_le_div_of_nonneg_left hc₂.le (by positivity)
              (mul_le_mul_of_nonneg_left hlog_le (by linarith)))
          have hlog_nn : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
          calc kappa α * kappa β * (Real.log (2 * β) / (α / β))
              ≤ (c₂ / (α * Real.log β)) * kappa β * ((2 * Real.log β) / (α / β)) := by gcongr
            _ = kappa β * (2 * c₂ * β) * (1 / α ^ 2) := by
                field_simp [hlogβ_pos.ne', show α ≠ 0 by linarith, show β ≠ 0 by linarith]
      _ = kappa β * (2 * c₂ * β) * ∑ α ∈ C.filter (fun α => β < α), (1 : ℝ) / α ^ 2 := (mul_sum _ _ _).symm
      _ ≤ kappa β * (2 * c₂ * β) * (2 / β) :=
          mul_le_mul_of_nonneg_left (hinv_sq.trans hfl_inv) (by positivity)
      _ = 4 * c₂ * kappa β := by field_simp [show β ≠ 0 by linarith]; ring
  linarith

/-! ### Part 3: Section 2.5 — Recursive Block Construction via Behrend's Bound -/

/-- Recursive construction of `J` well-separated blocks `B 0, ..., B (J-1)` inside `A₂ ⊆ [2, ∞)`
satisfying `x j < (x i)^c` for `j < i`, `∑_{α ∈ B j} 1/α ≥ c * log(x j)`, and
`[α, β] > 10^β` whenever `α ∈ B i`, `β ∈ B j` with `j < i` and `α/β ∈ ℚ`. -/
private lemma exists_block_family {A₂ : Set ℝ}
    (hA₂_ge2 : ∀ x ∈ A₂, 2 ≤ x)
    (hA₂_sep : ∀ x ∈ A₂, ∀ y ∈ A₂, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y|)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 10)
    (hfreq : ∀ X : ℝ, ∃ x ≥ X, 4 * c * Real.log x ≤ ∑' α : ↑(A₂ ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) :
    ∀ J : ℕ, ∃ (x : ℕ → ℝ) (B : ℕ → Finset ℝ),
      (∀ j < J, 3 ≤ (x j) ^ c ∧ 3 ≤ x j) ∧
      (∀ j < J, ∀ i < J, j < i → x j < (x i) ^ c) ∧
      (∀ j < J, (B j : Set ℝ) ⊆ A₂ ∩ Set.Icc ((x j) ^ c) (x j)) ∧
      (∀ j < J, c * Real.log (x j) ≤ ∑ α ∈ B j, (1 : ℝ) / α) ∧
      (∀ j < J, ∀ i < J, j < i → ∀ α ∈ B i, ∀ β ∈ B j, RatioRat α β → (10 : ℝ) ^ β < bracket α β) := by
  have h1sp : ∀ x ∈ A₂, ∀ y ∈ A₂, x ≠ y → 1 ≤ |x - y| := fun x hx y hy hne => by
    simpa using hA₂_sep x hx y hy hne 1 le_rfl
  -- Step 0: Upgrade `hfreq` to annuli `[x^c, x]` with lower bound `2 * c * log x`
  have hfreq_ann : ∀ X : ℝ, ∃ x ≥ X, ∃ (Ann : Finset ℝ),
      3 ≤ x ^ c ∧ 3 ≤ x ∧
      (∀ α, α ∈ Ann ↔ α ∈ A₂ ∧ x ^ c ≤ α ∧ α ≤ x) ∧
      2 * c * Real.log x ≤ ∑ α ∈ Ann, (1 : ℝ) / α := by
    intro X
    obtain ⟨x, hxX, hx_sum⟩ := hfreq (max X (max 3 ((3 : ℝ) ^ (1 / c))))
    have hx3 : 3 ≤ x := (le_max_left 3 _).trans ((le_max_right X _).trans hxX)
    have hxc3 : 3 ≤ x ^ c := by
      have h1 : (3 : ℝ) ^ (1 / c) ≤ x := (le_max_right 3 _).trans ((le_max_right X _).trans hxX)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hc0.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc0.ne', Real.rpow_one] at h2
    have hfin_x := one_spaced_inter_Icc_finite h1sp x
    have hfin_xc := one_spaced_inter_Icc_finite h1sp (x ^ c)
    have hfin_ann : (A₂ ∩ Set.Icc (x ^ c) x).Finite :=
      hfin_x.subset fun α hα => ⟨hα.1, by linarith [hα.2.1], hα.2.2⟩
    rw [tsum_inv_eq_finset_sum hfin_x] at hx_sum
    have hsub_union : hfin_x.toFinset ⊆ hfin_xc.toFinset ∪ hfin_ann.toFinset := by
      intro α hα
      rw [hfin_x.mem_toFinset] at hα
      rw [mem_union, hfin_xc.mem_toFinset, hfin_ann.mem_toFinset]
      rcases le_total α (x ^ c) with hle | hge
      · exact Or.inl ⟨hα.1, hα.2.1, hle⟩
      · exact Or.inr ⟨hα.1, hge, hα.2.2⟩
    have hle_split' : ∑ α ∈ hfin_x.toFinset, (1 : ℝ) / α ≤
        (∑ α ∈ hfin_xc.toFinset, (1 : ℝ) / α) +
        (∑ α ∈ hfin_ann.toFinset, (1 : ℝ) / α) := by
      have h1 := sum_le_sum_of_subset_of_nonneg hsub_union (f := fun α : ℝ => (1 : ℝ) / α) fun α hα _ => by
        rw [mem_union, hfin_xc.mem_toFinset, hfin_ann.mem_toFinset] at hα
        rcases hα with h | h
        · have := h.2.1; positivity
        · have : (1 : ℝ) ≤ α := by linarith [h.2.1]
          positivity
      have h2 : ∑ α ∈ hfin_xc.toFinset ∪ hfin_ann.toFinset, (1 : ℝ) / α ≤
          (∑ α ∈ hfin_xc.toFinset, (1 : ℝ) / α) +
          (∑ α ∈ hfin_ann.toFinset, (1 : ℝ) / α) := by
        rw [← sum_union_inter]
        have hnn : 0 ≤ ∑ α ∈ hfin_xc.toFinset ∩ hfin_ann.toFinset, (1 : ℝ) / α :=
          sum_nonneg fun α hα => by
            have := (hfin_xc.mem_toFinset.mp (mem_inter.mp hα).1).2.1; positivity
        linarith
      exact h1.trans h2
    have hxc_ub : ∑ α ∈ hfin_xc.toFinset, (1 : ℝ) / α ≤ 2 * c * Real.log x := by
      have h1 := harmonic_sum_one_spaced_le hxc3
        (B := hfin_xc.toFinset)
        (fun α hα => (hfin_xc.mem_toFinset.mp hα).2)
        (fun α hα β hβ hne => h1sp α (hfin_xc.mem_toFinset.mp hα).1 β (hfin_xc.mem_toFinset.mp hβ).1 hne)
      rw [Real.log_rpow (by linarith)] at h1
      linarith
    exact ⟨x, (le_max_left X _).trans hxX, hfin_ann.toFinset, hxc3, hx3,
      fun α => by simp only [hfin_ann.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc], by linarith⟩
  -- Obtain Behrend's bound for constant function `f = 1_{n ≥ 1}` (`B = 1, C₀ = 1`)
  obtain ⟨K_beh, hKbeh_pos, hbeh⟩ := behrend_corollary (B := 1) (C₀ := 1) le_rfl le_rfl
  let f1 : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  have hf1_bm : IsBoundedMult f1 1 := {
    map_zero := by simp [f1]
    map_one := by simp [f1]
    nonneg := fun n => by dsimp [f1]; split_ifs <;> norm_num
    map_mul_coprime := fun a b _ => by
      dsimp [f1]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    prime_pow_le := fun p a _ _ => by dsimp [f1]; split_ifs <;> norm_num
  }
  have hf1_ge1 : ∀ p : ℕ, p.Prime → 1 ≤ f1 p := fun p hp => by simp [f1, hp.ne_zero]
  -- Induction on `J`
  intro J
  induction J with
  | zero =>
    exact ⟨fun _ => 3, fun _ => ∅, fun _ h => by omega, fun _ h => by omega,
      fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | succ J ih =>
    obtain ⟨x_old, B_old, hx_old, hord_old, hsub_old, hsum_old, hbr_old⟩ := ih
    set U_prev : Finset ℝ := (Finset.range J).biUnion B_old
    have hU_sub : ∀ β ∈ U_prev, β ∈ A₂ ∧ 2 ≤ β := fun β hβ => by
      obtain ⟨j, hj, hβj⟩ := mem_biUnion.mp hβ
      have hmem := hsub_old j (mem_range.mp hj) hβj
      exact ⟨hmem.1, hA₂_ge2 β hmem.1⟩
    set x_prev : ℝ := if h : 0 < J then x_old (J - 1) else 3
    have hU_le_prev : ∀ β ∈ U_prev, β ≤ x_prev := fun β hβ => by
      obtain ⟨j, hj, hβj⟩ := mem_biUnion.mp hβ
      have hjJ : j < J := mem_range.mp hj
      have hJpos : 0 < J := by omega
      simp only [x_prev, dif_pos hJpos]
      have hβ_le : β ≤ x_old j := (hsub_old j hjJ hβj).2.2
      rcases eq_or_lt_of_le (show j ≤ J - 1 by omega) with rfl | hlt
      · exact hβ_le
      · have h1 := hord_old j hjJ (J - 1) (by omega) hlt
        have h2 : (x_old (J - 1)) ^ c ≤ x_old (J - 1) := by
          conv_rhs => rw [← Real.rpow_one (x_old (J - 1))]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [(hx_old (J - 1) (by omega)).2]) (by linarith)
        linarith
    -- Constant for Behrend bound on `bad_set x`
    set C_prev : ℝ := K_beh * ∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊, (t : ℝ) / β
    have hCprev_nn : 0 ≤ C_prev := mul_nonneg hKbeh_pos.le (sum_nonneg fun β hβ =>
      sum_nonneg fun t _ => div_nonneg (Nat.cast_nonneg _) (by linarith [(hU_sub β hβ).2]))
    -- Choose `X_big` large enough so `X_big ^ c > x_prev` and `C_prev / sqrt(log log X_big) ≤ c`
    set X_big : ℝ := max (max 16 ((max x_prev 3 + 1) ^ (1 / c)))
      (Real.exp (Real.exp ((C_prev / c + 1) ^ 2)))
    obtain ⟨x_new, hx_ge, Ann, hxc3, hx3, hAnn_mem, hsum_ann⟩ := hfreq_ann X_big
    have hx_prev_lt : x_prev < x_new ^ c := by
      have h1 : (max x_prev 3 + 1) ^ (1 / c) ≤ x_new :=
        (le_max_right 16 _).trans ((le_max_left _ _).trans hx_ge)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hc0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc0.ne', Real.rpow_one] at h2
      linarith [le_max_left x_prev 3]
    have hsq_ge : C_prev / c + 1 ≤ Real.sqrt (Real.log (Real.log x_new)) := by
      have h1 : Real.exp (Real.exp ((C_prev / c + 1) ^ 2)) ≤ x_new :=
        (le_max_right _ _).trans hx_ge
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      have h4 := Real.sqrt_le_sqrt h3
      rwa [Real.sqrt_sq (by positivity)] at h4
    set Bad : Finset ℝ := Ann.filter (fun α => ∃ β ∈ U_prev, RatioRat α β ∧ bracket α β ≤ (10 : ℝ) ^ β)
    set B_new : Finset ℝ := Ann.filter (fun α => ∀ β ∈ U_prev, RatioRat α β → (10 : ℝ) ^ β < bracket α β)
    -- Bound `∑ α ∈ Bad, 1 / α ≤ c * log x_new` via `behrend_corollary`!
    have hBad_ub : ∑ α ∈ Bad, (1 : ℝ) / α ≤ c * Real.log x_new := by
      -- Cover `Bad` by `⋃ β ∈ U_prev, ⋃ t ∈ Icc 1 ⌊β * 10^β⌋₊, {β * s / t : s ∈ S_{β,t}}`
      let S_bt : ℝ → ℕ → Finset ℕ := fun β t =>
        (Icc t ⌊(t : ℝ) * x_new⌋₊).filter (fun s => β * (s : ℝ) / (t : ℝ) ∈ A₂)
      have hBad_cover : Bad ⊆ U_prev.biUnion (fun β =>
          (Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊).biUnion (fun t =>
            (S_bt β t).image (fun s : ℕ => β * (s : ℝ) / (t : ℝ)))) := by
        intro α hα
        obtain ⟨hαAnn, β, hβU, hrat, hbr_le⟩ := mem_filter.mp hα
        have hαm := (hAnn_mem α).mp hαAnn
        have hβ2 := (hU_sub β hβU).2
        have hβα : β < α := by linarith [hU_le_prev β hβU, hαm.2.1]
        obtain ⟨q, hq⟩ := hrat
        have hq_pos : 0 < q := by
          have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos (by linarith) (by linarith)
          exact_mod_cast this
        set s := q.num.natAbs
        set t := q.den
        have hs_pos : 0 < s := rat_num_pos_of_pos hq_pos
        have ht_pos : 0 < t := q.den_pos
        have hdiv : α / β = (s : ℝ) / (t : ℝ) := by
          rw [← hq, rat_eq_div_num_den hq_pos]; push_cast; rfl
        have hbr := bracket_of_reduced (by linarith) (by linarith) hs_pos ht_pos q.reduced hdiv
        have ht_le : t ≤ ⌊β * (10 : ℝ) ^ β⌋₊ := Nat.le_floor (by
          rw [hbr.2] at hbr_le
          have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < β)).mp hbr_le
          linarith)
        have hα_eq : β * (s : ℝ) / (t : ℝ) = α := by
          rw [mul_div_assoc, ← hdiv, mul_div_cancel₀ _ (by linarith)]
        have ht_le_s : t ≤ s := by
          have h1 : (1 : ℝ) ≤ (s : ℝ) / (t : ℝ) := by rw [← hdiv, one_le_div (by linarith)]; exact hβα.le
          have h2 : (t : ℝ) ≤ (s : ℝ) := (one_le_div (by positivity)).mp h1
          exact_mod_cast h2
        have hs_le : s ≤ ⌊(t : ℝ) * x_new⌋₊ := Nat.le_floor (by
          have h1 : (s : ℝ) = α * (t : ℝ) / β := by
            have : α * (t : ℝ) = β * (s : ℝ) := by
              rw [div_eq_div_iff (by linarith) (by positivity)] at hdiv; linarith
            rw [eq_div_iff (by linarith)]; linarith
          rw [h1]
          calc α * (t : ℝ) / β ≤ x_new * (t : ℝ) / 2 := by gcongr; exact hαm.2.2
            _ ≤ (t : ℝ) * x_new := by nlinarith [show (0 : ℝ) ≤ (t : ℝ) * x_new by positivity])
        refine mem_biUnion.mpr ⟨β, hβU, mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht_pos, ht_le⟩,
          mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht_le_s, hs_le⟩, by rw [hα_eq]; exact hαm.1⟩, hα_eq⟩⟩⟩
      -- Bound `∑_{s ∈ S_bt β t} 1 / s` via `behrend_corollary`!
      have hSbt_beh : ∀ β ∈ U_prev, ∀ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊,
          ∑ s ∈ S_bt β t, (1 : ℝ) / (s : ℝ) ≤
            K_beh * (Real.log x_new / Real.sqrt (Real.log (Real.log x_new))) := fun β hβU t ht => by
        have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
        have hβ2 := (hU_sub β hβU).2
        have hprim : IsPrimitive (S_bt β t : Set ℕ) := by
          refine ⟨fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ hne hdvd => ?_⟩
          · exact le_trans ht1 (mem_Icc.mp (mem_filter.mp hs).1).1
          · obtain ⟨k, hk⟩ := hdvd
            have hk1 : 1 ≤ k := by
              rcases eq_or_ne k 0 with rfl | hk0
              · have hs2 : 1 ≤ s₂ := le_trans ht1 (mem_Icc.mp (mem_filter.mp hs₂).1).1
                omega
              · exact Nat.pos_of_ne_zero hk0
            have hx1 : β * (s₁ : ℝ) / (t : ℝ) ∈ A₂ := (mem_filter.mp hs₁).2
            have hx2 : β * (s₂ : ℝ) / (t : ℝ) ∈ A₂ := (mem_filter.mp hs₂).2
            have hne_R : β * (s₁ : ℝ) / (t : ℝ) ≠ β * (s₂ : ℝ) / (t : ℝ) := fun heq => by
              have h1 : (s₁ : ℝ) = (s₂ : ℝ) := by
                have h2 := congrArg (fun u => u * (t : ℝ) / β) heq
                field_simp [show (t : ℝ) ≠ 0 by positivity, show β ≠ 0 by linarith] at h2
                exact h2
              exact hne (by exact_mod_cast h1)
            have hsep := hA₂_sep _ hx1 _ hx2 hne_R k hk1
            have hzero : (k : ℝ) * (β * (s₁ : ℝ) / (t : ℝ)) - β * (s₂ : ℝ) / (t : ℝ) = 0 := by
              rw [hk]; push_cast; ring
            rw [hzero, abs_zero] at hsep; linarith
        have hsub_rng : ∀ s ∈ S_bt β t, ((t : ℝ) * x_new) / x_new ≤ (s : ℝ) ∧ (s : ℝ) ≤ (t : ℝ) * x_new := fun s hs => by
          have hm := mem_Icc.mp (mem_filter.mp hs).1
          rw [mul_div_cancel_right₀ _ (by linarith)]
          exact ⟨by exact_mod_cast hm.1, (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))⟩
        have hbeh_app := hbeh hf1_bm hf1_ge1 hprim hx3
          (by nlinarith [show (1 : ℝ) ≤ t by exact_mod_cast ht1] : x_new ≤ (t : ℝ) * x_new)
          hsub_rng (q := 1) le_rfl (by simp; linarith)
        have hfilt1 : (S_bt β t).filter (fun a => a.Coprime 1) = S_bt β t :=
          filter_true_of_mem fun a _ => Nat.coprime_one_right a
        have hsum_eq : ∑ s ∈ S_bt β t, f1 s / (s : ℝ) = ∑ s ∈ S_bt β t, (1 : ℝ) / (s : ℝ) :=
          sum_congr rfl fun s hs => by
            have hs1 : 1 ≤ s := le_trans ht1 (mem_Icc.mp (mem_filter.mp hs).1).1
            simp [f1, show s ≠ 0 by omega]
        have hexp0 : Real.exp (∑ p ∈ primesLE ⌊(t : ℝ) * x_new⌋₊, (f1 p - 1) / (p : ℝ)) = 1 := by
          have h0 : ∑ p ∈ primesLE ⌊(t : ℝ) * x_new⌋₊, (f1 p - 1) / (p : ℝ) = 0 :=
            sum_eq_zero fun p hp => by
              have hne := (mem_primesLE.mp hp).2.ne_zero
              simp [f1, hne]
          rw [h0, Real.exp_zero]
        rw [hfilt1, hsum_eq, hexp0] at hbeh_app
        simpa [Nat.totient_one] using hbeh_app
      -- Sum `1 / α` over the covering biUnion!
      have hcov_sum : ∑ α ∈ Bad, (1 : ℝ) / α ≤
          ∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊,
            ∑ s ∈ S_bt β t, (1 : ℝ) / (β * (s : ℝ) / (t : ℝ)) := by
        have hnn_cov : ∀ α ∈ U_prev.biUnion (fun β =>
            (Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊).biUnion (fun t =>
              (S_bt β t).image (fun s : ℕ => β * (s : ℝ) / (t : ℝ)))), (0 : ℝ) ≤ 1 / α := fun α hα => by
          obtain ⟨β, hβU, hα1⟩ := mem_biUnion.mp hα
          obtain ⟨t, _, hα2⟩ := mem_biUnion.mp hα1
          obtain ⟨s, _, rfl⟩ := mem_image.mp hα2
          have hβ2 := (hU_sub β hβU).2
          exact one_div_nonneg.mpr (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg s)) (Nat.cast_nonneg t))
        calc ∑ α ∈ Bad, (1 : ℝ) / α
            ≤ ∑ α ∈ U_prev.biUnion (fun β =>
                (Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊).biUnion (fun t =>
                  (S_bt β t).image (fun s : ℕ => β * (s : ℝ) / (t : ℝ)))), (1 : ℝ) / α :=
              sum_le_sum_of_subset_of_nonneg hBad_cover fun α hα _ => hnn_cov α hα
          _ ≤ ∑ β ∈ U_prev, ∑ α ∈ (Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊).biUnion (fun t =>
                (S_bt β t).image (fun s : ℕ => β * (s : ℝ) / (t : ℝ))), (1 : ℝ) / α :=
              sum_biUnion_le_of_nonneg U_prev _ _ fun α hα => hnn_cov α hα
          _ ≤ ∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊,
                ∑ α ∈ (S_bt β t).image (fun s : ℕ => β * (s : ℝ) / (t : ℝ)), (1 : ℝ) / α := by
              refine sum_le_sum fun β hβU => sum_biUnion_le_of_nonneg _ _ _ fun α hα => ?_
              exact hnn_cov α (mem_biUnion.mpr ⟨β, hβU, hα⟩)
          _ ≤ ∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊,
                ∑ s ∈ S_bt β t, (1 : ℝ) / (β * (s : ℝ) / (t : ℝ)) := by
              refine sum_le_sum fun β hβU => sum_le_sum fun t ht => ?_
              refine Finset.sum_image_le_of_nonneg fun s hs => ?_
              have hβ2 := (hU_sub β hβU).2
              have hα : s ∈ (S_bt β t).image (fun k : ℕ => β * (k : ℝ) / (t : ℝ)) := hs
              exact hnn_cov s (mem_biUnion.mpr ⟨β, hβU, mem_biUnion.mpr ⟨t, ht, hα⟩⟩)
      calc ∑ α ∈ Bad, (1 : ℝ) / α
          ≤ ∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊,
              ((t : ℝ) / β) * ∑ s ∈ S_bt β t, (1 : ℝ) / (s : ℝ) := by
            refine hcov_sum.trans_eq (sum_congr rfl fun β hβU => sum_congr rfl fun t ht => ?_)
            have hβ2 := (hU_sub β hβU).2
            have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
            rw [mul_sum]
            refine sum_congr rfl fun s hs => ?_
            have hs1 : 1 ≤ s := le_trans ht1 (mem_Icc.mp (mem_filter.mp hs).1).1
            field_simp [show β ≠ 0 by linarith, show (t : ℝ) ≠ 0 by positivity, show (s : ℝ) ≠ 0 by positivity]
        _ ≤ ∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊,
              ((t : ℝ) / β) * (K_beh * (Real.log x_new / Real.sqrt (Real.log (Real.log x_new)))) :=
            sum_le_sum fun β hβU => sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left (hSbt_beh β hβU t ht)
                (div_nonneg (Nat.cast_nonneg _) (by linarith [(hU_sub β hβU).2]))
        _ = (∑ β ∈ U_prev, ∑ t ∈ Icc 1 ⌊β * (10 : ℝ) ^ β⌋₊, (t : ℝ) / β) *
              (K_beh * (Real.log x_new / Real.sqrt (Real.log (Real.log x_new)))) := by
            rw [sum_mul]; exact sum_congr rfl fun β _ => (sum_mul _ _ _).symm
        _ = C_prev * (Real.log x_new / Real.sqrt (Real.log (Real.log x_new))) := by
            simp only [C_prev]; ring
        _ ≤ c * Real.log x_new := by
            have hlog_nn : 0 ≤ Real.log x_new := Real.log_nonneg (by linarith)
            have hsq_pos : 0 < Real.sqrt (Real.log (Real.log x_new)) := by linarith [show 0 ≤ C_prev / c by positivity]
            have hCdiv : C_prev / Real.sqrt (Real.log (Real.log x_new)) ≤ c := by
              rw [div_le_iff₀ hsq_pos]
              have h1 := mul_le_mul_of_nonneg_left hsq_ge hc0.le
              have h2 : c * (C_prev / c + 1) = C_prev + c := by field_simp
              linarith
            calc C_prev * (Real.log x_new / Real.sqrt (Real.log (Real.log x_new)))
                = (C_prev / Real.sqrt (Real.log (Real.log x_new))) * Real.log x_new := by ring
              _ ≤ c * Real.log x_new := mul_le_mul_of_nonneg_right hCdiv hlog_nn
    have hBnew_sum : c * Real.log x_new ≤ ∑ α ∈ B_new, (1 : ℝ) / α := by
      have hdisj : Disjoint B_new Bad := Finset.disjoint_left.mpr fun α h1 h2 => by
        obtain ⟨_, β, hβU, hrat, hbr⟩ := mem_filter.mp h2
        linarith [(mem_filter.mp h1).2 β hβU hrat]
      have hunion : B_new ∪ Bad = Ann := by
        ext α; simp only [mem_union, B_new, Bad, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hex : ∃ β ∈ U_prev, RatioRat α β ∧ bracket α β ≤ (10 : ℝ) ^ β
          · exact Or.inr ⟨h, hex⟩
          · push Not at hex; exact Or.inl ⟨h, hex⟩
      have hadd : ∑ α ∈ B_new, (1 : ℝ) / α + ∑ α ∈ Bad, (1 : ℝ) / α = ∑ α ∈ Ann, (1 : ℝ) / α := by
        rw [← sum_union hdisj, hunion]
      linarith
    -- Extend `(x_old, B_old)` to `J + 1`!
    refine ⟨fun j => if j < J then x_old j else x_new,
            fun j => if j < J then B_old j else B_new, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h : j < J
      · simp only [if_pos h]; exact hx_old j h
      · simp only [if_neg h]; exact ⟨hxc3, hx3⟩
    · intro j hj i hi hji
      by_cases hiJ : i < J
      · have hjJ : j < J := by omega
        simp only [if_pos hjJ, if_pos hiJ]; exact hord_old j hjJ i hiJ hji
      · have hjJ : j < J := by omega
        simp only [if_pos hjJ, if_neg hiJ]
        have hJpos : 0 < J := by omega
        have hx_le : x_old j ≤ x_prev := by
          simp only [x_prev, dif_pos hJpos]
          rcases eq_or_lt_of_le (show j ≤ J - 1 by omega) with rfl | hlt
          · exact le_rfl
          · have h1 := hord_old j hjJ (J - 1) (by omega) hlt
            have h2 : (x_old (J - 1)) ^ c ≤ x_old (J - 1) := by
              conv_rhs => rw [← Real.rpow_one (x_old (J - 1))]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith [(hx_old (J - 1) (by omega)).2]) (by linarith)
            linarith
        linarith
    · intro j hj
      by_cases h : j < J
      · simp only [if_pos h]; exact hsub_old j h
      · simp only [if_neg h]
        intro α hα
        have hm := (hAnn_mem α).mp (mem_filter.mp hα).1
        exact ⟨hm.1, hm.2.1, hm.2.2⟩
    · intro j hj
      by_cases h : j < J
      · simp only [if_pos h]; exact hsum_old j h
      · simp only [if_neg h]; exact hBnew_sum
    · intro j hj i hi hji α hα β hβ hrat
      by_cases hiJ : i < J
      · have hjJ : j < J := by omega
        simp only [if_pos hiJ] at hα
        simp only [if_pos hjJ] at hβ
        exact hbr_old j hjJ i hiJ hji α hα β hβ hrat
      · have hjJ : j < J := by omega
        simp only [if_neg hiJ] at hα
        simp only [if_pos hjJ] at hβ
        exact (mem_filter.mp hα).2 β (mem_biUnion.mpr ⟨j, mem_range.mpr hjJ, hβ⟩) hrat

/-! ### Part 4: Section 2.6 — Second Moment Assembly & Proof of `erdos_143_log_sum` -/

/-- Elementary finite sum bound used for `E_3`:
`∑_{i=0}^{I_max} ∑_{r=0}^i ((i + 1) / (r + 1)) * 2^r * exp(-2^i) ≤ 24`. -/
private lemma E3_dyadic_sum_le (I_max : ℕ) :
    ∑ i ∈ Finset.range (I_max + 1),
      ∑ r ∈ Finset.range (i + 1),
        (((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i)) ≤ 24 := by
  have hinner : ∀ i : ℕ,
      ∑ r ∈ Finset.range (i + 1),
        (((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i)) ≤
      12 / (2 : ℝ) ^ i := fun i => by
    have hi_le : (i : ℝ) + 1 ≤ (2 : ℝ) ^ i := by
      have hgen : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := fun n => by
        induction n with
        | zero => norm_num
        | succ k ih =>
          rw [pow_succ, Nat.cast_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
      exact hgen i
    have hgeom : ∑ r ∈ Finset.range (i + 1), (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ i := by
      have hgen : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), (2 : ℝ) ^ r ≤ 2 * (2 : ℝ) ^ n := fun n => by
        induction n with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          linarith
      exact hgen i
    have hexp_lo : ((2 : ℝ) ^ i) ^ 3 / 6 ≤ Real.exp ((2 : ℝ) ^ i) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ i) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      have hnn0 : (0 : ℝ) ≤ 1 := by norm_num
      have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ i := by positivity
      have hnn2 : (0 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 2 / 2 := by positivity
      norm_num at h ⊢
      linarith
    have hexp_neg : Real.exp (-((2 : ℝ) ^ i)) ≤ 6 / ((2 : ℝ) ^ i) ^ 3 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    calc ∑ r ∈ Finset.range (i + 1),
            (((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i))
        ≤ ∑ r ∈ Finset.range (i + 1), ((i : ℝ) + 1) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i)) := by
          refine sum_le_sum fun r _ => ?_
          have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
          have hdiv : ((i : ℝ) + 1) / ((r : ℝ) + 1) ≤ (i : ℝ) + 1 :=
            div_le_self (by positivity) hr1
          gcongr
      _ = ((i : ℝ) + 1) * Real.exp (-((2 : ℝ) ^ i)) * ∑ r ∈ Finset.range (i + 1), (2 : ℝ) ^ r := by
          rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ ≤ (2 : ℝ) ^ i * (6 / ((2 : ℝ) ^ i) ^ 3) * (2 * (2 : ℝ) ^ i) := by gcongr
      _ = 12 / (2 : ℝ) ^ i := by
          have hne : (2 : ℝ) ^ i ≠ 0 := by positivity
          field_simp; ring
  have hgeom_inv : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (2 : ℝ) ^ i ≤ 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h_exact : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / (2 : ℝ) ^ i = 2 - 1 / (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ j ihj =>
          rw [Finset.sum_range_succ, ihj, pow_succ]
          have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp; ring
      rw [h_exact k, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have : (2 : ℝ) - 1 / (2 : ℝ) ^ k + 1 / ((2 : ℝ) ^ k * 2) = 2 - 1 / ((2 : ℝ) ^ k * 2) := by
        field_simp; ring
      linarith [show (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ k * 2) by positivity]
  calc ∑ i ∈ Finset.range (I_max + 1),
          ∑ r ∈ Finset.range (i + 1),
            (((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i))
      ≤ ∑ i ∈ Finset.range (I_max + 1), 12 / (2 : ℝ) ^ i := sum_le_sum fun i _ => hinner i
    _ = 12 * ∑ i ∈ Finset.range (I_max + 1), (1 : ℝ) / (2 : ℝ) ^ i := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ 12 * 2 := mul_le_mul_of_nonneg_left (hgeom_inv I_max) (by norm_num)
    _ = 24 := by norm_num

set_option maxHeartbeats 1600000 in
/-- Core theorem for `A₂ ⊆ [2, ∞)`: `(∑_{α ∈ A₂ ∩ [1, x]} 1/α) / log x → 0`. -/
private lemma log_sum_tendsto_zero_ge_two {A₂ : Set ℝ}
    (hA₂_ge2 : ∀ x ∈ A₂, 2 ≤ x)
    (hA₂_sep : ∀ x ∈ A₂, ∀ y ∈ A₂, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y|) :
    Tendsto (fun x : ℝ => (∑' α : ↑(A₂ ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x)
      atTop (nhds 0) := by
  have h1sp : ∀ x ∈ A₂, ∀ y ∈ A₂, x ≠ y → 1 ≤ |x - y| := fun x hx y hy hne => by
    simpa using hA₂_sep x hx y hy hne 1 le_rfl
  have hnotN : ∀ α ∈ A₂, ∀ β ∈ A₂, α ≠ β → ∀ k : ℕ, α ≠ (k : ℝ) * β :=
    fun α hα β hβ hne k => wellSeparated_no_nat_multiple
      (fun x hx => Set.mem_Ioi.mpr (by linarith [hA₂_ge2 x hx])) hA₂_sep hα hβ hne k
  by_contra hnot_tend
  have hnot_tend_orig := hnot_tend
  -- Extract `c ∈ (0, 1/10)` such that `∑_{A₂ ∩ [1, x]} 1/α ≥ 4 * c * log x` infinitely often
  rw [Metric.tendsto_atTop] at hnot_tend
  push Not at hnot_tend
  obtain ⟨ε₀, hε₀_pos, hε₀_freq⟩ := hnot_tend
  set c : ℝ := min (1 / 20) (ε₀ / 4)
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hfreq : ∀ X : ℝ, ∃ x ≥ X, 4 * c * Real.log x ≤ ∑' α : ↑(A₂ ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ) := by
    intro X
    obtain ⟨x, hxX, hx_dist⟩ := hε₀_freq (max X 3)
    have hx3 : 3 ≤ x := (le_max_right X 3).trans hxX
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hfin := one_spaced_inter_Icc_finite h1sp x
    rw [tsum_inv_eq_finset_sum hfin] at hx_dist
    have hnn : 0 ≤ ∑ α ∈ hfin.toFinset, (1 : ℝ) / α := sum_nonneg fun α hα => by
      have := (hfin.mem_toFinset.mp hα).2.1; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn hlog_pos.le)] at hx_dist
    have h4c : 4 * c ≤ ε₀ := by linarith [min_le_right (1 / 20 : ℝ) (ε₀ / 4)]
    refine ⟨x, (le_max_left X 3).trans hxX, ?_⟩
    rw [tsum_inv_eq_finset_sum hfin]
    exact (le_div_iff₀ hlog_pos).mp (h4c.trans hx_dist)
  -- Gather all universal constants (independent of `J`)
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hM3⟩ := mertens_prod_one_sub_inv_p
  obtain ⟨C_lr, hClr_pos, h_lr⟩ := overlap_rational_large_R
  obtain ⟨C_typ, hCtyp_pos, h_typ⟩ := overlap_rational_typical
  obtain ⟨C_kp, hCkp_pos, h_kp⟩ := key_proposition
  obtain ⟨K_diag, hKdiag_pos, h_diag⟩ := diagonal_error_bound
  set K_ov : ℝ := max C_lr C_typ
  have hKov_pos : 0 < K_ov := lt_of_lt_of_le hClr_pos (le_max_left _ _)
  -- Define `M_c` (depending only on `c` and the universal constants)
  set M_c : ℝ :=
    2 * c₂ / c +
    2 * K_ov * K_diag * (2 * c₂ / c) +
    2 * C_typ * (2 * c₂ / c) ^ 2 +
    48 * C_typ * (c₂ / c) ^ 2 * C_kp
  have hMc_pos : 0 < M_c := by positivity
  -- Prove `Tendsto (fun T => ((A₂ ∩ Set.Icc 1 T).ncard : ℝ) / T) atTop (nhds 0)`!
  have hdens_zero : Tendsto (fun T : ℝ => ((A₂ ∩ Set.Icc (1 : ℝ) T).ncard : ℝ) / T) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose `J ≥ 1` large enough that `M_c / ((c₁ * c)^2 * J) < ε / 4`
    set J : ℕ := max 1 (⌈4 * M_c / ((c₁ * c) ^ 2 * ε)⌉₊ + 1)
    have hJ_pos : 1 ≤ J := le_max_left _ _
    have hJ_large : 4 * M_c / ((c₁ * c) ^ 2 * ε) < (J : ℝ) := by
      have h1 : ⌈4 * M_c / ((c₁ * c) ^ 2 * ε)⌉₊ + 1 ≤ J := le_max_right _ _
      have h2 : 4 * M_c / ((c₁ * c) ^ 2 * ε) ≤ (⌈4 * M_c / ((c₁ * c) ^ 2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈4 * M_c / ((c₁ * c) ^ 2 * ε)⌉₊ + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    obtain ⟨x_seq, B_seq, hx_seq, hord_seq, hsub_seq, hsum_seq, hbr_seq⟩ :=
      exists_block_family hA₂_ge2 hA₂_sep hc0 hc1 hfreq J
    set A' : Finset ℝ := (Finset.range J).biUnion B_seq
    have hA'_sub : (A' : Set ℝ) ⊆ A₂ := fun α hα => by
      obtain ⟨j, hj, hαj⟩ := mem_biUnion.mp hα
      exact (hsub_seq j (mem_range.mp hj) hαj).1
    have hA'_ge2 : ∀ α ∈ A', 2 ≤ α := fun α hα => hA₂_ge2 α (hA'_sub hα)
    have hA'_sp : ∀ α ∈ A', ∀ β ∈ A', α ≠ β → 1 ≤ |α - β| := fun α hα β hβ hne =>
      h1sp α (hA'_sub hα) β (hA'_sub hβ) hne
    have hB_disj : (Finset.range J : Set ℕ).PairwiseDisjoint B_seq := fun j hj i hi hne =>
      Finset.disjoint_left.mpr fun α hαj hαi => by
        have hjJ := mem_range.mp hj; have hiJ := mem_range.mp hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [(hsub_seq j hjJ hαj).2.2, (hsub_seq i hiJ hαi).2.1, hord_seq j hjJ i hiJ hlt]
        · linarith [(hsub_seq i hiJ hαi).2.2, (hsub_seq j hjJ hαj).2.1, hord_seq i hiJ j hjJ hgt]
    -- Per-block `kappa` bounds: `c₁ * c ≤ ∑_{α ∈ B j} kappa α ≤ 2 * c₂ / c`
    have hkappa_block : ∀ j < J, c₁ * c ≤ ∑ α ∈ B_seq j, kappa α ∧ ∑ α ∈ B_seq j, kappa α ≤ 2 * c₂ / c := fun j hj => by
      have hx3 := (hx_seq j hj).2
      have hxc3 := (hx_seq j hj).1
      have hlogx_pos : 0 < Real.log (x_seq j) := Real.log_pos (by linarith)
      constructor
      · calc c₁ * c = (c₁ / Real.log (x_seq j)) * (c * Real.log (x_seq j)) := by field_simp
          _ ≤ (c₁ / Real.log (x_seq j)) * ∑ α ∈ B_seq j, (1 : ℝ) / α :=
              mul_le_mul_of_nonneg_left (hsum_seq j hj) (by positivity)
          _ = ∑ α ∈ B_seq j, (1 / α) * (c₁ / Real.log (x_seq j)) := by
              rw [mul_sum]; exact sum_congr rfl fun α _ => by ring
          _ ≤ ∑ α ∈ B_seq j, kappa α := by
              refine sum_le_sum fun α hα => ?_
              have hm := hsub_seq j hj hα
              have hα2 := hA₂_ge2 α hm.1
              have hlog_le : Real.log α ≤ Real.log (x_seq j) := Real.log_le_log (by linarith) hm.2.2
              have h1 := (hM3 α hα2).1
              have h2 : c₁ / Real.log (x_seq j) ≤ c₁ / Real.log α :=
                div_le_div_of_nonneg_left hc₁_pos.le (Real.log_pos (by linarith)) hlog_le
              exact mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
      · have hharm_B : ∑ α ∈ B_seq j, (1 : ℝ) / α ≤ 2 * Real.log (x_seq j) :=
          harmonic_sum_one_spaced_le hx3
            (fun α hα => ⟨by linarith [hA₂_ge2 α (hsub_seq j hj hα).1], (hsub_seq j hj hα).2.2⟩)
            (fun α hα β hβ hne => h1sp α (hsub_seq j hj hα).1 β (hsub_seq j hj hβ).1 hne)
        calc ∑ α ∈ B_seq j, kappa α
            ≤ ∑ α ∈ B_seq j, (1 / α) * (c₂ / (c * Real.log (x_seq j))) := by
              refine sum_le_sum fun α hα => ?_
              have hm := hsub_seq j hj hα
              have hα2 := hA₂_ge2 α hm.1
              have hlog_lo : c * Real.log (x_seq j) ≤ Real.log α := by
                rw [← Real.log_rpow (by linarith)]
                exact Real.log_le_log (by linarith) hm.2.1
              have h1 := (hM3 α hα2).2
              have h2 : c₂ / Real.log α ≤ c₂ / (c * Real.log (x_seq j)) :=
                div_le_div_of_nonneg_left hc₂_pos.le (by positivity) hlog_lo
              exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ = (c₂ / (c * Real.log (x_seq j))) * ∑ α ∈ B_seq j, (1 : ℝ) / α := by
              rw [mul_sum]; exact sum_congr rfl fun α _ => by ring
          _ ≤ (c₂ / (c * Real.log (x_seq j))) * (2 * Real.log (x_seq j)) :=
              mul_le_mul_of_nonneg_left hharm_B (by positivity)
          _ = 2 * c₂ / c := by field_simp
    have hkappa_A'_lo : (c₁ * c) * (J : ℝ) ≤ ∑ α ∈ A', kappa α := by
      rw [sum_biUnion hB_disj]
      calc (c₁ * c) * (J : ℝ) = ∑ _j ∈ Finset.range J, c₁ * c := by
            rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ Finset.range J, ∑ α ∈ B_seq j, kappa α :=
            sum_le_sum fun j hj => (hkappa_block j (mem_range.mp hj)).1
    have hkappa_A'_hi : ∑ α ∈ A', kappa α ≤ (2 * c₂ / c) * (J : ℝ) := by
      rw [sum_biUnion hB_disj]
      calc ∑ j ∈ Finset.range J, ∑ α ∈ B_seq j, kappa α
          ≤ ∑ _j ∈ Finset.range J, (2 * c₂ / c) :=
            sum_le_sum fun j hj => (hkappa_block j (mem_range.mp hj)).2
        _ = (2 * c₂ / c) * (J : ℝ) := by
            rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    -- Existence & upper bound of pairwise overlap limits `L α β` for all `(α, β) ∈ A' ×ˢ A'`
    -- For ordered pairs `β < α` in `A'`, extract limit + structured bound:
    have hpair_ord : ∀ α ∈ A', ∀ β ∈ A', β < α →
        ∃ L : ℝ, Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds L) ∧
          (¬ RatioRat α β → L = kappa α * kappa β) ∧
          (RatioRat α β → bracket α β ≤ 1 → L = 0) ∧
          (RatioRat α β → min (α ^ 2) ((10 : ℝ) ^ β) ≤ bracket α β →
            L ≤ kappa α * kappa β * (1 + C_lr * (Real.log (2 * β) / (α / β) + 1 / β))) ∧
          (RatioRat α β → 1 < bracket α β → bracket α β < min (α ^ 2) ((10 : ℝ) ^ β) →
            (LReal α β (bracket α β) ≤ 1 →
              L ≤ kappa α * kappa β * (C_typ * (1 + Real.log (2 * β) / (α / β)))) ∧
            (1 < LReal α β (bracket α β) →
              ∃ i : ℕ, 1 < LReal α β ((2 : ℝ) ^ i) ∧ bracket α β < 2 * (2 : ℝ) ^ i ∧
                L ≤ kappa α * kappa β *
                  (C_typ * (Real.log (2 * (2 : ℝ) ^ i) / Real.log (2 * bracket α β) +
                    Real.log (2 * β) / (α / β))))) := fun α hα β hβ hβα => by
      have hα2 := hA'_ge2 α hα
      have hβ2 := hA'_ge2 β hβ
      have hαβ_notN : ∀ k : ℕ, α ≠ (k : ℝ) * β := hnotN α (hA'_sub hα) β (hA'_sub hβ) hβα.ne'
      have hκ_pos : 0 < kappa α * kappa β := mul_pos (kappa_pos (by linarith)) (kappa_pos (by linarith))
      by_cases hrat : RatioRat α β
      · by_cases hR1 : bracket α β ≤ 1
        · have hdisj := NSet_disjoint_of_bracket_le_one (by linarith) hβα hrat hαβ_notN hR1
          have h0 : Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds 0) := by
            have heq : NSet α ∩ NSet β = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
            simp only [heq, PT, Set.empty_inter, measure_empty, ENNReal.toReal_zero, zero_div]
            exact tendsto_const_nhds
          refine ⟨0, h0, fun h => absurd hrat h, fun _ _ => rfl, fun _ hbig => ?_, fun _ hgt _ => absurd hgt (not_lt.mpr hR1)⟩
          have : (4 : ℝ) ≤ min (α ^ 2) ((10 : ℝ) ^ β) := le_min (by nlinarith)
            ((by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (2 : ℝ)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ2))
          linarith
        · push Not at hR1
          by_cases hRbig : min (α ^ 2) ((10 : ℝ) ^ β) ≤ bracket α β
          · obtain ⟨L, hTend, hbd⟩ := h_lr hβ2 hβα hrat hαβ_notN hRbig
            exact ⟨L, hTend, fun h => absurd hrat h, fun _ hle => absurd hle (not_le.mpr hR1),
              fun _ _ => (div_le_iff₀ hκ_pos).mp hbd |>.trans_eq (by ring),
              fun _ _ hlt => absurd hlt (not_lt.mpr hRbig)⟩
          · push Not at hRbig
            obtain ⟨L, hTend, hcase1, hcase2⟩ := h_typ hβ2 hβα hrat hαβ_notN hR1
            refine ⟨L, hTend, fun h => absurd hrat h, fun _ hle => absurd hle (not_le.mpr hR1),
              fun _ hge => absurd hge (not_le.mpr hRbig), fun _ _ _ => ⟨fun hL1 => ?_, fun hL1 => ?_⟩⟩
            · exact ((div_le_iff₀ hκ_pos).mp (hcase1 hL1)).trans_eq (by ring)
            · obtain ⟨i, hi1, hi2, hi3⟩ := hcase2 hL1
              exact ⟨i, hi1, hi2, ((div_le_iff₀ hκ_pos).mp hi3).trans_eq (by ring)⟩
      · exact ⟨kappa α * kappa β, PT_NSet_inter_tendsto_irrational hα2 hβ2 hrat,
          fun _ => rfl, fun h => absurd h hrat, fun h => absurd h hrat, fun h => absurd h hrat⟩
    -- Package limit function `L : ℝ → ℝ → ℝ` on `A' × A'`
    let L : ℝ → ℝ → ℝ := fun α β =>
      if h : α ∈ A' ∧ β ∈ A' then
        if hlt : β < α then (hpair_ord α h.1 β h.2 hlt).choose
        else if hgt : α < β then (hpair_ord β h.2 α h.1 hgt).choose
        else kappa α
      else 0
    have hL_tend : ∀ α ∈ A', ∀ β ∈ A', Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds (L α β)) := fun α hα β hβ => by
      dsimp only [L]
      rw [dif_pos ⟨hα, hβ⟩]
      by_cases hlt : β < α
      · rw [dif_pos hlt]; exact (hpair_ord α hα β hβ hlt).choose_spec.1
      · rw [dif_neg hlt]
        by_cases hgt : α < β
        · rw [dif_pos hgt]
          have h := (hpair_ord β hβ α hα hgt).choose_spec.1
          simpa [Set.inter_comm] using h
        · rw [dif_neg hgt]
          have heq : α = β := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
          subst heq
          simpa [Set.inter_self] using PT_NSet_tendsto (by linarith [hA'_ge2 α hα])
    have hL_symm : ∀ α ∈ A', ∀ β ∈ A', L α β = L β α := fun α hα β hβ => by
      dsimp only [L]
      rw [dif_pos (⟨hα, hβ⟩ : α ∈ A' ∧ β ∈ A'), dif_pos (⟨hβ, hα⟩ : β ∈ A' ∧ α ∈ A')]
      by_cases hlt : β < α
      · rw [dif_pos hlt, dif_neg (not_lt.mpr hlt.le), dif_pos hlt]
      · rw [dif_neg hlt]
        by_cases hgt : α < β
        · rw [dif_pos hgt, dif_pos hgt]
        · rw [dif_neg hgt, dif_neg hgt, dif_neg hlt]
          have heq : α = β := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
          rw [heq]
    have hL_diag : ∀ α ∈ A', L α α = kappa α := fun α hα => by
      dsimp only [L]
      rw [dif_pos (⟨hα, hα⟩ : α ∈ A' ∧ α ∈ A'), dif_neg (lt_irrefl α), dif_neg (lt_irrefl α)]
    -- Key upper bound: `∑_{α ∈ A'} ∑_{β ∈ A', β < α} L α β ≤ ∑_{β < α} κ(α) κ(β) + (M_c - 2*c₂/c)/2 * J`!
    -- Define `i_sel α β : ℕ` for the `E_3` pairs:
    let isE3 : ℝ → ℝ → Prop := fun α β =>
      α ∈ A' ∧ β ∈ A' ∧ β < α ∧ RatioRat α β ∧ 1 < bracket α β ∧
      bracket α β < min (α ^ 2) ((10 : ℝ) ^ β) ∧ 1 < LReal α β (bracket α β)
    have hi_ex : ∀ α β, isE3 α β →
        ∃ i : ℕ, 1 < LReal α β ((2 : ℝ) ^ i) ∧ bracket α β < 2 * (2 : ℝ) ^ i ∧
          L α β ≤ kappa α * kappa β *
            (C_typ * (Real.log (2 * (2 : ℝ) ^ i) / Real.log (2 * bracket α β) +
              Real.log (2 * β) / (α / β))) := fun α β h => by
      have hspec := (hpair_ord α h.1 β h.2.1 h.2.2.1).choose_spec
      have hL_eq : L α β = (hpair_ord α h.1 β h.2.1 h.2.2.1).choose := by
        dsimp only [L]
        rw [dif_pos (⟨h.1, h.2.1⟩ : α ∈ A' ∧ β ∈ A'), dif_pos h.2.2.1]
      rw [hL_eq]
      exact (hspec.2.2.2.2 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1).2 h.2.2.2.2.2.2
    let i_sel : ℝ → ℝ → ℕ := fun α β => if h : isE3 α β then (hi_ex α β h).choose else 0
    -- Pointwise upper bound on `L α β` for `β < α` in `A'`:
    have hL_pt : ∀ α ∈ A', ∀ β ∈ A', β < α →
        L α β ≤ kappa α * kappa β +
          K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) +
          (if RatioRat α β ∧ 1 < bracket α β ∧ bracket α β < min (α ^ 2) ((10 : ℝ) ^ β)
            then C_typ * (kappa α * kappa β) else 0) +
          (if isE3 α β
            then C_typ * (kappa α * kappa β) * (Real.log (2 * (2 : ℝ) ^ i_sel α β) / Real.log (2 * bracket α β))
            else 0) := fun α hα β hβ hβα => by
      have hα2 := hA'_ge2 α hα
      have hβ2 := hA'_ge2 β hβ
      have hκ_nn : 0 ≤ kappa α * kappa β := mul_nonneg (kappa_pos (by linarith)).le (kappa_pos (by linarith)).le
      have hdiag_nn : 0 ≤ K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) := by
        have : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
        positivity
      have hE2_nn : 0 ≤ (if RatioRat α β ∧ 1 < bracket α β ∧ bracket α β < min (α ^ 2) ((10 : ℝ) ^ β)
          then C_typ * (kappa α * kappa β) else 0) := by split_ifs <;> positivity
      have hE3_nn : 0 ≤ (if isE3 α β
          then C_typ * (kappa α * kappa β) * (Real.log (2 * (2 : ℝ) ^ i_sel α β) / Real.log (2 * bracket α β))
          else 0) := by
        split_ifs with h
        · have h1 : 0 ≤ Real.log (2 * (2 : ℝ) ^ i_sel α β) := Real.log_nonneg (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ i_sel α β := one_le_pow₀ (by norm_num); linarith)
          have h2 : 0 ≤ Real.log (2 * bracket α β) := Real.log_nonneg (by linarith [h.2.2.2.2.1])
          positivity
        · exact le_rfl
      have hL_eq : L α β = (hpair_ord α hα β hβ hβα).choose := by
        dsimp only [L]
        rw [dif_pos (⟨hα, hβ⟩ : α ∈ A' ∧ β ∈ A'), dif_pos hβα]
      have hspec := (hpair_ord α hα β hβ hβα).choose_spec
      by_cases hrat : RatioRat α β
      · by_cases hR1 : bracket α β ≤ 1
        · rw [hL_eq, hspec.2.2.1 hrat hR1]; linarith
        · push Not at hR1
          by_cases hRbig : min (α ^ 2) ((10 : ℝ) ^ β) ≤ bracket α β
          · have hbd := hspec.2.2.2.1 hrat hRbig
            rw [← hL_eq] at hbd
            have hK1 : C_lr ≤ K_ov := le_max_left _ _
            have hlog_nn : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
            have h1 : kappa α * kappa β * (1 + C_lr * (Real.log (2 * β) / (α / β) + 1 / β)) ≤
                kappa α * kappa β + K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) := by
              have hmul : C_lr * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) ≤
                  K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) :=
                mul_le_mul_of_nonneg_right hK1 (by positivity)
              linarith
            linarith
          · push Not at hRbig
            have hcond2 : RatioRat α β ∧ 1 < bracket α β ∧ bracket α β < min (α ^ 2) ((10 : ℝ) ^ β) :=
              ⟨hrat, hR1, hRbig⟩
            have hK2 : C_typ ≤ K_ov := le_max_right _ _
            have hlog_nn : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
            have hdiag_ge : C_typ * (kappa α * kappa β * (Real.log (2 * β) / (α / β))) ≤
                K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) := by
              calc C_typ * (kappa α * kappa β * (Real.log (2 * β) / (α / β)))
                  ≤ C_typ * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) := by
                    gcongr; linarith [show (0 : ℝ) ≤ 1 / β by positivity]
                _ ≤ K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) :=
                    mul_le_mul_of_nonneg_right hK2 (by positivity)
            by_cases hL1 : LReal α β (bracket α β) ≤ 1
            · have hbd := (hspec.2.2.2.2 hrat hR1 hRbig).1 hL1
              rw [← hL_eq] at hbd
              rw [if_pos hcond2]
              linarith
            · push Not at hL1
              have hcond3 : isE3 α β := ⟨hα, hβ, hβα, hrat, hR1, hRbig, hL1⟩
              have hbd := (hi_ex α β hcond3).choose_spec.2.2
              have hi_eq : i_sel α β = (hi_ex α β hcond3).choose := dif_pos hcond3
              rw [← hi_eq] at hbd
              rw [if_pos hcond3]
              linarith
      · rw [hL_eq, hspec.2.1 hrat]; linarith
    -- Helper: if `α, β ∈ A'`, `β < α`, `RatioRat α β`, and `bracket α β < min (α^2) (10^β)`,
    -- then `∃ j < J, α ∈ B_seq j ∧ β ∈ B_seq j`!
    have hsame_block : ∀ α ∈ A', ∀ β ∈ A', β < α → RatioRat α β →
        bracket α β < min (α ^ 2) ((10 : ℝ) ^ β) → ∃ j < J, α ∈ B_seq j ∧ β ∈ B_seq j := fun α hα β hβ hβα hrat hbr => by
      obtain ⟨i, hi, hαi⟩ := mem_biUnion.mp hα
      obtain ⟨j, hj, hβj⟩ := mem_biUnion.mp hβ
      have hiJ := mem_range.mp hi; have hjJ := mem_range.mp hj
      have hij : i = j := by
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · have h1 := hbr_seq j hjJ i hiJ hlt α hαi β hβj hrat
          have h2 : bracket α β < (10 : ℝ) ^ β := lt_of_lt_of_le hbr (min_le_right _ _)
          linarith
        · rfl
        · linarith [(hsub_seq i hiJ hαi).2.2, (hsub_seq j hjJ hβj).2.1, hord_seq i hiJ j hjJ hgt]
      subst hij; exact ⟨i, hiJ, hαi, hβj⟩
    -- Bound the 3 error sums `E₁, E₂, E₃`!
    have hE1_ub : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
          K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) ≤
        K_ov * K_diag * (2 * c₂ / c) * (J : ℝ) := by
      have hpull : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
            K_ov * (kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))) =
          K_ov * ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
            kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β)) := by
        rw [mul_sum]; exact sum_congr rfl fun α _ => (mul_sum _ _ _).symm
      rw [hpull]
      calc K_ov * ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
              kappa α * kappa β * (1 / β + Real.log (2 * β) / (α / β))
          ≤ K_ov * (K_diag * ∑ α ∈ A', kappa α) :=
            mul_le_mul_of_nonneg_left (h_diag A' hA'_ge2 hA'_sp) hKov_pos.le
        _ ≤ K_ov * (K_diag * ((2 * c₂ / c) * (J : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkappa_A'_hi hKdiag_pos.le) hKov_pos.le
        _ = K_ov * K_diag * (2 * c₂ / c) * (J : ℝ) := by ring
    have hE2_ub : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
          (if RatioRat α β ∧ 1 < bracket α β ∧ bracket α β < min (α ^ 2) ((10 : ℝ) ^ β)
            then C_typ * (kappa α * kappa β) else 0) ≤
        C_typ * (2 * c₂ / c) ^ 2 * (J : ℝ) := by
      set P2 : Finset (ℝ × ℝ) := (A' ×ˢ A').filter fun e =>
        e.2 < e.1 ∧ RatioRat e.1 e.2 ∧ 1 < bracket e.1 e.2 ∧ bracket e.1 e.2 < min (e.1 ^ 2) ((10 : ℝ) ^ e.2)
      have hlhs : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
            (if RatioRat α β ∧ 1 < bracket α β ∧ bracket α β < min (α ^ 2) ((10 : ℝ) ^ β)
              then C_typ * (kappa α * kappa β) else 0) =
          ∑ e ∈ P2, C_typ * (kappa e.1 * kappa e.2) := by
        rw [sum_filter, sum_product]
        refine sum_congr rfl fun α _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun β _ => ?_
        by_cases h1 : β < α <;> by_cases h2 : RatioRat α β ∧ 1 < bracket α β ∧ bracket α β < min (α ^ 2) ((10 : ℝ) ^ β) <;>
          simp [h1, h2]
      have hP2_sub : P2 ⊆ (Finset.range J).biUnion (fun j => B_seq j ×ˢ B_seq j) := fun e he => by
        have hmem := mem_filter.mp he
        have hp := mem_product.mp hmem.1
        obtain ⟨j, hj, h1, h2⟩ := hsame_block e.1 hp.1 e.2 hp.2 hmem.2.1 hmem.2.2.1 hmem.2.2.2.2
        exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_product.mpr ⟨h1, h2⟩⟩
      rw [hlhs]
      calc ∑ e ∈ P2, C_typ * (kappa e.1 * kappa e.2)
          ≤ ∑ e ∈ (Finset.range J).biUnion (fun j => B_seq j ×ˢ B_seq j), C_typ * (kappa e.1 * kappa e.2) :=
            sum_le_sum_of_subset_of_nonneg hP2_sub fun e he _ => by
              obtain ⟨j, hj, hmem⟩ := mem_biUnion.mp he
              have hp := mem_product.mp hmem
              have h1 := hA₂_ge2 e.1 (hsub_seq j (mem_range.mp hj) hp.1).1
              have h2 := hA₂_ge2 e.2 (hsub_seq j (mem_range.mp hj) hp.2).1
              exact mul_nonneg hCtyp_pos.le (mul_nonneg (kappa_pos (by linarith)).le (kappa_pos (by linarith)).le)
        _ ≤ ∑ j ∈ Finset.range J, ∑ e ∈ B_seq j ×ˢ B_seq j, C_typ * (kappa e.1 * kappa e.2) :=
            sum_biUnion_le_of_nonneg (Finset.range J) (fun j => B_seq j ×ˢ B_seq j)
              (fun e => C_typ * (kappa e.1 * kappa e.2)) fun e he => by
              obtain ⟨j, hj, hmem⟩ := mem_biUnion.mp he
              have hp := mem_product.mp hmem
              have h1 := hA₂_ge2 e.1 (hsub_seq j (mem_range.mp hj) hp.1).1
              have h2 := hA₂_ge2 e.2 (hsub_seq j (mem_range.mp hj) hp.2).1
              exact mul_nonneg hCtyp_pos.le (mul_nonneg (kappa_pos (by linarith)).le (kappa_pos (by linarith)).le)
        _ = ∑ j ∈ Finset.range J, C_typ * (∑ α ∈ B_seq j, kappa α) ^ 2 := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_product, sq, sum_mul, mul_sum]
            refine sum_congr rfl fun α _ => ?_
            rw [mul_sum, mul_sum]
        _ ≤ ∑ _j ∈ Finset.range J, C_typ * (2 * c₂ / c) ^ 2 := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ hCtyp_pos.le
            have hnn : 0 ≤ ∑ α ∈ B_seq j, kappa α := sum_nonneg fun α hα =>
              (kappa_pos (by linarith [hA₂_ge2 α (hsub_seq j (mem_range.mp hj) hα).1])).le
            exact pow_le_pow_left₀ hnn (hkappa_block j (mem_range.mp hj)).2 2
        _ = C_typ * (2 * c₂ / c) ^ 2 * (J : ℝ) := by
            rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    have hE3_ub : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
          (if isE3 α β
            then C_typ * (kappa α * kappa β) * (Real.log (2 * (2 : ℝ) ^ i_sel α β) / Real.log (2 * bracket α β))
            else 0) ≤
        24 * C_typ * (c₂ / c) ^ 2 * C_kp * (J : ℝ) := by
      set P3 : Finset (ℝ × ℝ) := (A' ×ˢ A').filter fun e => isE3 e.1 e.2
      have hlhs : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α),
            (if isE3 α β
              then C_typ * (kappa α * kappa β) * (Real.log (2 * (2 : ℝ) ^ i_sel α β) / Real.log (2 * bracket α β))
              else 0) =
          ∑ e ∈ P3, C_typ * (kappa e.1 * kappa e.2) *
            (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) := by
        rw [sum_filter, sum_product]
        refine sum_congr rfl fun α _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun β _ => ?_
        by_cases h1 : β < α <;> by_cases h2 : isE3 α β
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd h2.2.2.1 h1
        · simp [h1, h2]
      rw [hlhs]
      -- Partition `P3` by block `j < J`, then bound each block `P3_j` via `key_proposition` + `E3_dyadic_sum_le`!
      set P3_j : ℕ → Finset (ℝ × ℝ) := fun j => P3.filter fun e => e.1 ∈ B_seq j ∧ e.2 ∈ B_seq j
      have hP3_sub : P3 ⊆ (Finset.range J).biUnion P3_j := fun e he => by
        have h3 := (mem_filter.mp he).2
        obtain ⟨j, hj, h1, h2⟩ := hsame_block e.1 h3.1 e.2 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.2.1
        exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨he, h1, h2⟩⟩
      have hP3_nn : ∀ e ∈ P3, 0 ≤ C_typ * (kappa e.1 * kappa e.2) *
          (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) := fun e he => by
        have h3 := (mem_filter.mp he).2
        have h1 : 0 ≤ kappa e.1 := (kappa_pos (by linarith [hA'_ge2 e.1 h3.1])).le
        have h2 : 0 ≤ kappa e.2 := (kappa_pos (by linarith [hA'_ge2 e.2 h3.2.1])).le
        have h3a : 0 ≤ Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ i_sel e.1 e.2 := one_le_pow₀ (by norm_num); linarith)
        have h3b : 0 ≤ Real.log (2 * bracket e.1 e.2) := Real.log_nonneg (by linarith [h3.2.2.2.2.1])
        positivity
      have hblock_E3 : ∀ j < J,
          ∑ e ∈ P3_j j, C_typ * (kappa e.1 * kappa e.2) *
            (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) ≤
          24 * C_typ * (c₂ / c) ^ 2 * C_kp := fun j hj => by
        set I_max : ℕ := P3_j j |>.sup (fun e => i_sel e.1 e.2)
        have hxc3 := (hx_seq j hj).1
        have hx3 := (hx_seq j hj).2
        have hlogx_pos : 0 < Real.log (x_seq j) := Real.log_pos (by linarith)
        -- For every `e ∈ P3_j j`, there is a unique dyadic scale `r ≤ i_sel e.1 e.2` with `2^r < [e.1, e.2] ≤ 2^{r+1}`
        have hr_ex : ∀ e ∈ P3_j j,
            ∃ r ≤ i_sel e.1 e.2, (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r := fun e he => by
          have h3 := (mem_filter.mp (mem_filter.mp he).1).2
          have hi_sp : bracket e.1 e.2 < 2 * (2 : ℝ) ^ i_sel e.1 e.2 := by
            have := (hi_ex e.1 e.2 h3).choose_spec.2.1
            rwa [show i_sel e.1 e.2 = (hi_ex e.1 e.2 h3).choose from dif_pos h3]
          have hR1 : (2 : ℝ) ^ 0 < bracket e.1 e.2 := by simpa using h3.2.2.2.2.1
          -- Let `S = (range (i_sel + 1)).filter (fun r => 2^r < bracket)` — nonempty since `0 ∈ S`
          set S_r := (Finset.range (i_sel e.1 e.2 + 1)).filter (fun r => (2 : ℝ) ^ r < bracket e.1 e.2)
          have hS_ne : S_r.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _), hR1⟩⟩
          set r := S_r.max' hS_ne
          have hr_mem := mem_filter.mp (Finset.max'_mem S_r hS_ne)
          have hr_le : r ≤ i_sel e.1 e.2 := Nat.lt_succ_iff.mp (mem_range.mp hr_mem.1)
          refine ⟨r, hr_le, hr_mem.2, ?_⟩
          by_cases heq : r = i_sel e.1 e.2
          · rw [heq]; exact hi_sp.le
          · have hlt : r + 1 < i_sel e.1 e.2 + 1 := by omega
            by_contra hgt; push Not at hgt
            have hmem1 : r + 1 ∈ S_r := mem_filter.mpr ⟨mem_range.mpr hlt, by rw [pow_succ, mul_comm]; exact hgt⟩
            have hle1 := Finset.le_max' S_r (r + 1) hmem1
            omega
        let E_ir : ℕ → ℕ → Finset (ℝ × ℝ) := fun i r =>
          (B_seq j ×ˢ B_seq j).filter fun e =>
            RatioRat e.1 e.2 ∧ (realHeight (e.1 / e.2) : WithTop ℕ) ≤ ⌊(x_seq j) ^ 3⌋₊ ∧
            (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r ∧
            1 < LReal e.1 e.2 ((2 : ℝ) ^ i)
        -- Map each `e ∈ P3_j j` into `E_ir (i_sel e.1 e.2) r`:
        have hP3j_cover : P3_j j ⊆ (Finset.range (I_max + 1)).biUnion (fun i =>
            (Finset.range (i + 1)).biUnion (fun r =>
              (P3_j j).filter fun e => i_sel e.1 e.2 = i ∧ (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r)) := by
          intro e he
          obtain ⟨r, hr_le, hr1, hr2⟩ := hr_ex e he
          have hi_le : i_sel e.1 e.2 ≤ I_max := Finset.le_sup (f := fun e => i_sel e.1 e.2) he
          exact mem_biUnion.mpr ⟨i_sel e.1 e.2, mem_range.mpr (Nat.lt_succ_of_le hi_le),
            mem_biUnion.mpr ⟨r, mem_range.mpr (Nat.lt_succ_of_le hr_le),
              mem_filter.mpr ⟨he, rfl, hr1, hr2⟩⟩⟩
        have hterm_E3 : ∀ i ∈ Finset.range (I_max + 1), ∀ r ∈ Finset.range (i + 1),
            ∑ e ∈ (P3_j j).filter (fun e => i_sel e.1 e.2 = i ∧ (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r),
              C_typ * (kappa e.1 * kappa e.2) *
                (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) ≤
            C_typ * (c₂ / c) ^ 2 * C_kp *
              ((((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i))) := fun i hi r hr => by
          set F := (P3_j j).filter (fun e => i_sel e.1 e.2 = i ∧ (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r)
          have hF_sub : F ⊆ E_ir i r := fun e he => by
            obtain ⟨heP, hi_eq, hr1, hr2⟩ := mem_filter.mp he
            obtain ⟨he3, he1, he2⟩ := mem_filter.mp heP
            have h3 := (mem_filter.mp he3).2
            have hL2i : 1 < LReal e.1 e.2 ((2 : ℝ) ^ i) := by
              rw [← hi_eq]
              have := (hi_ex e.1 e.2 h3).choose_spec.1
              rwa [show i_sel e.1 e.2 = (hi_ex e.1 e.2 h3).choose from dif_pos h3]
            have hH_le : (realHeight (e.1 / e.2) : WithTop ℕ) ≤ ⌊(x_seq j) ^ 3⌋₊ := by
              have hrat : ∃ r : ℚ, (r : ℝ) = e.1 / e.2 := h3.2.2.2.1
              have hbr_def : bracket e.1 e.2 = (ratHeight hrat.choose : ℝ) / max e.1 e.2 := by
                simp only [bracket, dif_pos hrat]
              have hrh_def : realHeight (e.1 / e.2) = (ratHeight hrat.choose : WithTop ℕ) := by
                simp only [realHeight, dif_pos hrat]
              rw [hrh_def]
              norm_cast
              refine Nat.le_floor ?_
              have hmax_eq : max e.1 e.2 = e.1 := max_eq_left h3.2.2.1.le
              have he1_le : e.1 ≤ x_seq j := (hsub_seq j hj he1).2.2
              have he1_pos : 0 < e.1 := by linarith [hA'_ge2 e.1 h3.1]
              have hbr_lt : bracket e.1 e.2 < e.1 ^ 2 := lt_of_lt_of_le h3.2.2.2.2.2.1 (min_le_left _ _)
              rw [hbr_def, hmax_eq, div_lt_iff₀ he1_pos] at hbr_lt
              calc (ratHeight hrat.choose : ℝ) ≤ e.1 ^ 2 * e.1 := hbr_lt.le
                _ = e.1 ^ 3 := by ring
                _ ≤ (x_seq j) ^ 3 := pow_le_pow_left₀ he1_pos.le he1_le 3
            exact mem_filter.mpr ⟨mem_product.mpr ⟨he1, he2⟩, h3.2.2.2.1, hH_le, hr1, hr2, hL2i⟩
          have hkp_app := h_kp hx3 (y := (2 : ℝ) ^ r) (z := (2 : ℝ) ^ i)
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
            (B := B_seq j)
            (fun α hα => ⟨by linarith [hA₂_ge2 α (hsub_seq j hj hα).1], (hsub_seq j hj hα).2.2⟩)
            (fun α hα β hβ hne => h1sp α (hsub_seq j hj hα).1 β (hsub_seq j hj hβ).1 hne)
            (fun α hα β hβ hne => hnotN α (hsub_seq j hj hα).1 β (hsub_seq j hj hβ).1 hne)
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hF_le : ∑ e ∈ F, C_typ * (kappa e.1 * kappa e.2) *
                (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) ≤
              C_typ * (c₂ / (c * Real.log (x_seq j))) ^ 2 * (((i : ℝ) + 1) / ((r : ℝ) + 1)) *
                ∑ e ∈ E_ir i r, (1 / e.1) * (1 / e.2) := by
            calc ∑ e ∈ F, C_typ * (kappa e.1 * kappa e.2) *
                    (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2))
                ≤ ∑ e ∈ F, C_typ * (c₂ / (c * Real.log (x_seq j))) ^ 2 *
                    (((i : ℝ) + 1) / ((r : ℝ) + 1)) * ((1 / e.1) * (1 / e.2)) := by
                  refine sum_le_sum fun e he => ?_
                  obtain ⟨heP, hi_eq, hr1, _⟩ := mem_filter.mp he
                  obtain ⟨_, he1, he2⟩ := mem_filter.mp heP
                  have hκ_bd : ∀ α ∈ B_seq j, kappa α ≤ (c₂ / (c * Real.log (x_seq j))) * (1 / α) := fun α hα => by
                    have hm := hsub_seq j hj hα
                    have hα2 := hA₂_ge2 α hm.1
                    have hlog_lo : c * Real.log (x_seq j) ≤ Real.log α := by
                      rw [← Real.log_rpow (by linarith)]; exact Real.log_le_log (by linarith) hm.2.1
                    have h1 := (hM3 α hα2).2
                    have h2 : c₂ / Real.log α ≤ c₂ / (c * Real.log (x_seq j)) :=
                      div_le_div_of_nonneg_left hc₂_pos.le (by positivity) hlog_lo
                    calc kappa α = (1 / α) * ∏ p ∈ primesLE ⌊α⌋₊, (1 - (1 : ℝ) / p) := rfl
                      _ ≤ (1 / α) * (c₂ / (c * Real.log (x_seq j))) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
                      _ = (c₂ / (c * Real.log (x_seq j))) * (1 / α) := by ring
                  have hlog_ratio : Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2) ≤
                      ((i : ℝ) + 1) / ((r : ℝ) + 1) := by
                    rw [hi_eq, show (2 : ℝ) * (2 : ℝ) ^ i = (2 : ℝ) ^ (i + 1) by rw [pow_succ, mul_comm],
                        Real.log_pow]
                    have hden_lo : ((r + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * bracket e.1 e.2) := by
                      rw [← Real.log_pow]
                      exact Real.log_le_log (by positivity) (by rw [pow_succ, mul_comm]; linarith)
                    calc ((i + 1 : ℕ) : ℝ) * Real.log 2 / Real.log (2 * bracket e.1 e.2)
                        ≤ ((i + 1 : ℕ) : ℝ) * Real.log 2 / (((r + 1 : ℕ) : ℝ) * Real.log 2) :=
                          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
                      _ = ((i : ℝ) + 1) / ((r : ℝ) + 1) := by push_cast; field_simp
                  have hκ1 := hκ_bd e.1 he1
                  have hκ2 := hκ_bd e.2 he2
                  have he1_pos : 0 < e.1 := by linarith [hA₂_ge2 e.1 (hsub_seq j hj he1).1]
                  have he2_pos : 0 < e.2 := by linarith [hA₂_ge2 e.2 (hsub_seq j hj he2).1]
                  have hκ1_nn : 0 ≤ kappa e.1 := (kappa_pos (by linarith [hA₂_ge2 e.1 (hsub_seq j hj he1).1])).le
                  have hκ2_nn : 0 ≤ kappa e.2 := (kappa_pos (by linarith [hA₂_ge2 e.2 (hsub_seq j hj he2).1])).le
                  have hκ_prod : kappa e.1 * kappa e.2 ≤ (c₂ / (c * Real.log (x_seq j))) ^ 2 * ((1 / e.1) * (1 / e.2)) := by
                    calc kappa e.1 * kappa e.2
                        ≤ ((c₂ / (c * Real.log (x_seq j))) * (1 / e.1)) * ((c₂ / (c * Real.log (x_seq j))) * (1 / e.2)) :=
                          mul_le_mul hκ1 hκ2 hκ2_nn (by positivity)
                      _ = (c₂ / (c * Real.log (x_seq j))) ^ 2 * ((1 / e.1) * (1 / e.2)) := by ring
                  have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2) :=
                    div_nonneg (Real.log_nonneg (by have : (1 : ℝ) ≤ (2 : ℝ) ^ i_sel e.1 e.2 := one_le_pow₀ (by norm_num); linarith))
                      (Real.log_nonneg (by have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); linarith))
                  calc C_typ * (kappa e.1 * kappa e.2) *
                          (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2))
                      ≤ C_typ * ((c₂ / (c * Real.log (x_seq j))) ^ 2 * ((1 / e.1) * (1 / e.2))) *
                          (((i : ℝ) + 1) / ((r : ℝ) + 1)) := by gcongr
                    _ = C_typ * (c₂ / (c * Real.log (x_seq j))) ^ 2 *
                          (((i : ℝ) + 1) / ((r : ℝ) + 1)) * ((1 / e.1) * (1 / e.2)) := by ring
              _ = C_typ * (c₂ / (c * Real.log (x_seq j))) ^ 2 * (((i : ℝ) + 1) / ((r : ℝ) + 1)) *
                    ∑ e ∈ F, (1 / e.1) * (1 / e.2) := (mul_sum _ _ _).symm
              _ ≤ C_typ * (c₂ / (c * Real.log (x_seq j))) ^ 2 * (((i : ℝ) + 1) / ((r : ℝ) + 1)) *
                    ∑ e ∈ E_ir i r, (1 / e.1) * (1 / e.2) := by
                  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hF_sub fun e he _ => ?_) (by positivity)
                  have hp := mem_product.mp (mem_filter.mp he).1
                  have h1 := hA₂_ge2 e.1 (hsub_seq j hj hp.1).1
                  have h2 := hA₂_ge2 e.2 (hsub_seq j hj hp.2).1
                  positivity
          calc ∑ e ∈ F, C_typ * (kappa e.1 * kappa e.2) *
                  (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2))
              ≤ C_typ * (c₂ / (c * Real.log (x_seq j))) ^ 2 * (((i : ℝ) + 1) / ((r : ℝ) + 1)) *
                  (C_kp * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i)) * (Real.log (x_seq j)) ^ 2) :=
                hF_le.trans (mul_le_mul_of_nonneg_left hkp_app (by positivity))
            _ = C_typ * (c₂ / c) ^ 2 * C_kp *
                  ((((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i))) := by
                field_simp [hlogx_pos.ne', hc0.ne']
        calc ∑ e ∈ P3_j j, C_typ * (kappa e.1 * kappa e.2) *
                (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2))
            ≤ ∑ e ∈ (Finset.range (I_max + 1)).biUnion (fun i =>
                (Finset.range (i + 1)).biUnion (fun r =>
                  (P3_j j).filter fun e => i_sel e.1 e.2 = i ∧ (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r)),
                C_typ * (kappa e.1 * kappa e.2) *
                  (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) :=
              sum_le_sum_of_subset_of_nonneg hP3j_cover fun e he _ => by
                obtain ⟨i, _, he1⟩ := mem_biUnion.mp he
                obtain ⟨r, _, he2⟩ := mem_biUnion.mp he1
                exact hP3_nn e (mem_filter.mp (mem_filter.mp he2).1).1
          _ ≤ ∑ i ∈ Finset.range (I_max + 1), ∑ r ∈ Finset.range (i + 1),
                ∑ e ∈ (P3_j j).filter (fun e => i_sel e.1 e.2 = i ∧ (2 : ℝ) ^ r < bracket e.1 e.2 ∧ bracket e.1 e.2 ≤ 2 * (2 : ℝ) ^ r),
                  C_typ * (kappa e.1 * kappa e.2) *
                    (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) := by
              refine (sum_biUnion_le_of_nonneg (Finset.range (I_max + 1)) _ _ fun e he => by
                obtain ⟨i, _, he1⟩ := mem_biUnion.mp he
                obtain ⟨r, _, he2⟩ := mem_biUnion.mp he1
                exact hP3_nn e (mem_filter.mp (mem_filter.mp he2).1).1).trans ?_
              refine sum_le_sum fun i _ => sum_biUnion_le_of_nonneg (Finset.range (i + 1)) _ _ fun e he => by
                obtain ⟨r, _, he2⟩ := mem_biUnion.mp he
                exact hP3_nn e (mem_filter.mp (mem_filter.mp he2).1).1
          _ ≤ ∑ i ∈ Finset.range (I_max + 1), ∑ r ∈ Finset.range (i + 1),
                C_typ * (c₂ / c) ^ 2 * C_kp *
                  ((((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i))) :=
              sum_le_sum fun i hi => sum_le_sum fun r hr => hterm_E3 i hi r hr
          _ = C_typ * (c₂ / c) ^ 2 * C_kp *
                ∑ i ∈ Finset.range (I_max + 1), ∑ r ∈ Finset.range (i + 1),
                  (((i : ℝ) + 1) / ((r : ℝ) + 1)) * (2 : ℝ) ^ r * Real.exp (-((2 : ℝ) ^ i)) := by
              rw [mul_sum]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
          _ ≤ C_typ * (c₂ / c) ^ 2 * C_kp * 24 :=
              mul_le_mul_of_nonneg_left (E3_dyadic_sum_le I_max) (by positivity)
          _ = 24 * C_typ * (c₂ / c) ^ 2 * C_kp := by ring
      calc ∑ e ∈ P3, C_typ * (kappa e.1 * kappa e.2) *
              (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2))
          ≤ ∑ e ∈ (Finset.range J).biUnion P3_j, C_typ * (kappa e.1 * kappa e.2) *
              (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) :=
            sum_le_sum_of_subset_of_nonneg hP3_sub fun e he _ => by
              obtain ⟨j, _, hej⟩ := mem_biUnion.mp he; exact hP3_nn e (mem_filter.mp hej).1
        _ ≤ ∑ j ∈ Finset.range J, ∑ e ∈ P3_j j, C_typ * (kappa e.1 * kappa e.2) *
              (Real.log (2 * (2 : ℝ) ^ i_sel e.1 e.2) / Real.log (2 * bracket e.1 e.2)) :=
            sum_biUnion_le_of_nonneg (Finset.range J) P3_j _ fun e he => by
              obtain ⟨j, _, hej⟩ := mem_biUnion.mp he; exact hP3_nn e (mem_filter.mp hej).1
        _ ≤ ∑ _j ∈ Finset.range J, 24 * C_typ * (c₂ / c) ^ 2 * C_kp :=
            sum_le_sum fun j hj => hblock_E3 j (mem_range.mp hj)
        _ = 24 * C_typ * (c₂ / c) ^ 2 * C_kp * (J : ℝ) := by
            rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    -- Combine diagonal + off-diagonal: `∑_{α, β ∈ A'} L α β ≤ (∑_{α ∈ A'} kappa α)^2 + M_c * J`!
    have hL_tot : ∑ α ∈ A', ∑ β ∈ A', L α β ≤ (∑ α ∈ A', kappa α) ^ 2 + M_c * (J : ℝ) := by
      have hdecomp : ∑ α ∈ A', ∑ β ∈ A', L α β =
          (∑ α ∈ A', kappa α) + 2 * ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), L α β := by
        have hsplit_inner : ∀ α ∈ A', ∑ β ∈ A', L α β =
            L α α + (∑ β ∈ A'.filter (fun β => β < α), L α β) + (∑ β ∈ A'.filter (fun β => α < β), L α β) := fun α hα => by
          have h1 : A' = ({α} : Finset ℝ) ∪ (A'.filter (fun β => β < α) ∪ A'.filter (fun β => α < β)) := by
            ext β; simp only [mem_union, mem_singleton, mem_filter]
            constructor
            · intro hβ; rcases lt_trichotomy β α with hlt | rfl | hgt
              · exact Or.inr (Or.inl ⟨hβ, hlt⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hβ, hgt⟩)
            · rintro (rfl | ⟨hβ, _⟩ | ⟨hβ, _⟩) <;> assumption
          have hd1 : Disjoint ({α} : Finset ℝ) (A'.filter (fun β => β < α) ∪ A'.filter (fun β => α < β)) :=
            Finset.disjoint_left.mpr fun β h1 h2 => by
              rw [mem_singleton.mp h1, mem_union, mem_filter, mem_filter] at h2
              rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl α h
          have hd2 : Disjoint (A'.filter (fun β => β < α)) (A'.filter (fun β => α < β)) :=
            Finset.disjoint_left.mpr fun β h1 h2 =>
              lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
          conv_lhs => rw [h1]
          rw [sum_union hd1, sum_singleton, sum_union hd2, add_assoc]
        have hswap_gt : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => α < β), L α β =
            ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), L α β := by
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun α hα => sum_congr rfl fun β hβ => ?_
          split_ifs <;> [exact hL_symm β hβ α hα; rfl]
        calc ∑ α ∈ A', ∑ β ∈ A', L α β
            = ∑ α ∈ A', (L α α + (∑ β ∈ A'.filter (fun β => β < α), L α β) +
                (∑ β ∈ A'.filter (fun β => α < β), L α β)) := sum_congr rfl hsplit_inner
          _ = (∑ α ∈ A', L α α) + (∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), L α β) +
                (∑ α ∈ A', ∑ β ∈ A'.filter (fun β => α < β), L α β) := by
              rw [sum_add_distrib, sum_add_distrib]
          _ = (∑ α ∈ A', kappa α) + 2 * ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), L α β := by
              rw [sum_congr rfl hL_diag, hswap_gt]; ring
      have hκ_pair : 2 * ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), kappa α * kappa β ≤
          (∑ α ∈ A', kappa α) ^ 2 := by
        have hsq : (∑ α ∈ A', kappa α) ^ 2 =
            (∑ α ∈ A', kappa α ^ 2) + 2 * ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), kappa α * kappa β := by
          rw [sq, sum_mul]
          have h1 : ∀ α ∈ A', kappa α * ∑ β ∈ A', kappa β =
              kappa α ^ 2 + (∑ β ∈ A'.filter (fun β => β < α), kappa α * kappa β) +
              (∑ β ∈ A'.filter (fun β => α < β), kappa α * kappa β) := fun α hα => by
            rw [mul_sum]
            have hpart : A' = ({α} : Finset ℝ) ∪ (A'.filter (fun β => β < α) ∪ A'.filter (fun β => α < β)) := by
              ext β; simp only [mem_union, mem_singleton, mem_filter]
              constructor
              · intro hβ; rcases lt_trichotomy β α with hlt | rfl | hgt
                · exact Or.inr (Or.inl ⟨hβ, hlt⟩)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨hβ, hgt⟩)
              · rintro (rfl | ⟨hβ, _⟩ | ⟨hβ, _⟩) <;> assumption
            have hd1 : Disjoint ({α} : Finset ℝ) (A'.filter (fun β => β < α) ∪ A'.filter (fun β => α < β)) :=
              Finset.disjoint_left.mpr fun β h1 h2 => by
                rw [mem_singleton.mp h1, mem_union, mem_filter, mem_filter] at h2
                rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl α h
            have hd2 : Disjoint (A'.filter (fun β => β < α)) (A'.filter (fun β => α < β)) :=
              Finset.disjoint_left.mpr fun β h1 h2 =>
                lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
            conv_lhs => rw [hpart]
            rw [sum_union hd1, sum_singleton, sum_union hd2, sq, add_assoc]
          have hsw : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => α < β), kappa α * kappa β =
              ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), kappa α * kappa β := by
            simp only [sum_filter]; rw [sum_comm]
            refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
            split_ifs <;> [ring; rfl]
          rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, hsw]; ring
        have hdiag_nn : 0 ≤ ∑ α ∈ A', kappa α ^ 2 := sum_nonneg fun α _ => sq_nonneg _
        linarith
      have hoff : ∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), L α β ≤
          (∑ α ∈ A', ∑ β ∈ A'.filter (fun β => β < α), kappa α * kappa β) +
          K_ov * K_diag * (2 * c₂ / c) * (J : ℝ) +
          C_typ * (2 * c₂ / c) ^ 2 * (J : ℝ) +
          24 * C_typ * (c₂ / c) ^ 2 * C_kp * (J : ℝ) := by
        have hsum_pt := sum_le_sum fun α hα => sum_le_sum fun β hβ =>
          hL_pt α hα β (mem_filter.mp hβ).1 (mem_filter.mp hβ).2
        simp only [sum_add_distrib] at hsum_pt
        linarith [hsum_pt, hE1_ub, hE2_ub, hE3_ub]
      rw [hdecomp]
      simp only [M_c]
      linarith [hkappa_A'_hi, hκ_pair, hoff]
    -- Apply `paley_zygmund` as `T → ∞` to get `PT T (⋃ α ∈ A', MSet α) ≥ 1 - ε/2` for large `T`!
    set S1 : ℝ := ∑ α ∈ A', kappa α
    set S2 : ℝ := ∑ α ∈ A', ∑ β ∈ A', L α β
    have hS1_pos : 0 < S1 := lt_of_lt_of_le (by positivity) hkappa_A'_lo
    have hS2_pos : 0 < S2 := by
      -- Since `∑_{α ∈ A'} PT T (NSet α) → S1`, by Cauchy-Schwarz / `S2 ≥ S1^2`!
      -- Even simpler: `PT T (⋃ NSet α) ≤ 1`, and we can check directly `0 < S2` from `S2 ≥ S1^2` via `paley_zygmund`?
      -- Actually `L α β ≥ 0` since `PT T (NSet α ∩ NSet β) ≥ 0` and `L α α = kappa α > 0`!
      have hL_nn : ∀ α ∈ A', ∀ β ∈ A', 0 ≤ L α β := fun α hα β hβ =>
        ge_of_tendsto (hL_tend α hα β hβ) (eventually_atTop.mpr ⟨1, fun T hT => PT_nonneg (by linarith) _⟩)
      have hdiag_le : S1 ≤ S2 := by
        refine sum_le_sum fun α hα => ?_
        rw [← hL_diag α hα]
        exact Finset.single_le_sum (fun β hβ => hL_nn α hα β hβ) hα
      linarith
    have hratio_gt : 1 - ε / 2 < S1 ^ 2 / S2 := by
      have hMc_lt : M_c * (J : ℝ) < (ε / 4) * S1 ^ 2 := by
        have h1 : 4 * M_c < (J : ℝ) * ((c₁ * c) ^ 2 * ε) := (div_lt_iff₀ (by positivity)).mp hJ_large
        have h2 : M_c * (J : ℝ) < (ε / 4) * ((c₁ * c) * (J : ℝ)) ^ 2 := by
          have hJ_posR : (0 : ℝ) < J := by exact_mod_cast hJ_pos
          have hmul := mul_lt_mul_of_pos_right h1 hJ_posR
          linarith
        have h3 : ((c₁ * c) * (J : ℝ)) ^ 2 ≤ S1 ^ 2 := pow_le_pow_left₀ (by positivity) hkappa_A'_lo 2
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ε / 4 by positivity)
        linarith
      have hS2_lt : S2 < (1 + ε / 4) * S1 ^ 2 := by linarith [hL_tot]
      rw [lt_div_iff₀ hS2_pos]
      have hprod : (1 - ε / 2) * (1 + ε / 4) < 1 := by nlinarith
      by_cases hε2 : ε / 2 < 1
      · calc (1 - ε / 2) * S2 < (1 - ε / 2) * ((1 + ε / 4) * S1 ^ 2) :=
              mul_lt_mul_of_pos_left hS2_lt (by linarith)
          _ = ((1 - ε / 2) * (1 + ε / 4)) * S1 ^ 2 := by ring
          _ < 1 * S1 ^ 2 := mul_lt_mul_of_pos_right hprod (sq_pos_of_pos hS1_pos)
          _ = S1 ^ 2 := one_mul _
      · push Not at hε2
        have h1 : (1 - ε / 2) * S2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS2_pos.le
        linarith [sq_pos_of_pos hS1_pos]
    have hnum_tend : Tendsto (fun T : ℝ => (∑ α ∈ A', PT T (NSet α)) ^ 2) atTop (nhds (S1 ^ 2)) :=
      (tendsto_finsetSum A' fun α hα => PT_NSet_tendsto (by linarith [hA'_ge2 α hα])).pow 2
    have hden_tend : Tendsto (fun T : ℝ => ∑ α ∈ A', ∑ β ∈ A', PT T (NSet α ∩ NSet β)) atTop (nhds S2) :=
      tendsto_finsetSum A' fun α hα => tendsto_finsetSum A' fun β hβ => hL_tend α hα β hβ
    have hquot_tend : Tendsto (fun T : ℝ =>
        (∑ α ∈ A', PT T (NSet α)) ^ 2 / (∑ α ∈ A', ∑ β ∈ A', PT T (NSet α ∩ NSet β)))
        atTop (nhds (S1 ^ 2 / S2)) := hnum_tend.div hden_tend hS2_pos.ne'
    have hev_gt : ∀ᶠ T in atTop,
        1 - ε / 2 < (∑ α ∈ A', PT T (NSet α)) ^ 2 / (∑ α ∈ A', ∑ β ∈ A', PT T (NSet α ∩ NSet β)) :=
      hquot_tend.eventually (Ioi_mem_nhds hratio_gt)
    have hev_den : ∀ᶠ T in atTop, 0 < ∑ α ∈ A', ∑ β ∈ A', PT T (NSet α ∩ NSet β) :=
      hden_tend.eventually (Ioi_mem_nhds hS2_pos)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev_gt.and hev_den)
    set T₁ : ℝ := max (max T₀ 2) (2 * ((A'.card : ℝ) + 2) / ε + 1)
    refine ⟨T₁, fun T hT => ?_⟩
    have hT2 : 2 ≤ T := (le_max_right T₀ 2).trans ((le_max_left _ _).trans hT)
    have hTT₀ : T₀ ≤ T := (le_max_left T₀ 2).trans ((le_max_left _ _).trans hT)
    have hT_big : 2 * ((A'.card : ℝ) + 2) / ε < T := by
      have := (le_max_right (max T₀ 2) _).trans hT; linarith
    obtain ⟨hPZ_gt, hden_pos⟩ := hT₀ T hTT₀
    have hPZ : 1 - ε / 2 ≤ PT T (⋃ α ∈ (A' : Set ℝ), MSet α) := by
      have h1 := paley_zygmund A' NSet (fun α _ => NSet_measurableSet α) (by linarith) hden_pos
      have hsub_M : (⋃ α ∈ A', NSet α) ⊆ ⋃ α ∈ (A' : Set ℝ), MSet α := fun t ht => by
        simp only [Set.mem_iUnion, mem_coe] at ht ⊢
        obtain ⟨α, hα, htα⟩ := ht
        exact ⟨α, hα, NSet_subset_MSet α htα⟩
      exact hPZ_gt.le.trans (h1.trans (PT_mono (by linarith) hsub_M))
    have hcard := card_le_of_PT_union_MSet hA₂_ge2 hA₂_sep hA'_sub hT2 hPZ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith))]
    rw [div_lt_iff₀ (by linarith)]
    have h2 : (A'.card : ℝ) + 2 < (ε / 2) * T := by
      have := (div_lt_iff₀ hε).mp hT_big; linarith
    linarith
  -- Contradiction via discrete Abel summation!
  exact hnot_tend_orig (tendsto_log_sum_of_tendsto_density h1sp hdens_zero)

/-! ### Part 5: Main Theorems (`erdos_143_log_sum` & `erdos_143.parts.i`) -/

/-- **Theorem 1 of Koukoulopoulos–Lamzouri–Lichtman (2025)**:
For every well-separated set `A ⊆ (1, ∞)`,
`∑_{α ∈ A ∩ [1, x]} 1 / α = o(log x)` as `x → ∞`. -/
theorem erdos_143_log_sum (A : Set ℝ) (hA : WellSeparatedSet A) :
    Tendsto (fun x : ℝ => (∑' α : ↑(A ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x)
      atTop (nhds 0) := by
  have hgt1 : A ⊆ Set.Ioi (1 : ℝ) := hA.1
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y| := hA.2.2.2
  have h1sp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ |x - y| := fun x hx y hy hne => by
    simpa using hsep x hx y hy hne 1 le_rfl
  set A₂ : Set ℝ := A ∩ Set.Ici 2
  have hA₂_ge2 : ∀ x ∈ A₂, 2 ≤ x := fun _ hx => hx.2
  have hA₂_sep : ∀ x ∈ A₂, ∀ y ∈ A₂, x ≠ y → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * x - y| :=
    fun x hx y hy hne k hk => hsep x hx.1 y hy.1 hne k hk
  have hmain := log_sum_tendsto_zero_ge_two hA₂_ge2 hA₂_sep
  -- `A \ A₂ ⊆ (1, 2)` has at most 1 element by 1-spacing, so the difference is `≤ 1 / log x → 0`!
  have hdiff_le : ∀ x : ℝ, 2 ≤ x →
      0 ≤ (∑' α : ↑(A ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x -
          (∑' α : ↑(A₂ ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x ∧
      (∑' α : ↑(A ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x -
          (∑' α : ↑(A₂ ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x ≤ 1 / Real.log x := fun x hx => by
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hfinA := one_spaced_inter_Icc_finite h1sp x
    have hfinA₂ : (A₂ ∩ Set.Icc (1 : ℝ) x).Finite := hfinA.subset (fun α hα => ⟨hα.1.1, hα.2⟩)
    rw [tsum_inv_eq_finset_sum hfinA, tsum_inv_eq_finset_sum hfinA₂]
    have hsub : hfinA₂.toFinset ⊆ hfinA.toFinset := fun α hα => by
      rw [hfinA₂.mem_toFinset] at hα
      exact hfinA.mem_toFinset.mpr ⟨hα.1.1, hα.2⟩
    have hsum_sdiff : ∑ α ∈ hfinA.toFinset, (1 : ℝ) / α -
        ∑ α ∈ hfinA₂.toFinset, (1 : ℝ) / α =
        ∑ α ∈ hfinA.toFinset \ hfinA₂.toFinset, (1 : ℝ) / α := by
      have := Finset.sum_sdiff hsub (f := fun α : ℝ => (1 : ℝ) / α)
      linarith
    set D : Finset ℝ := hfinA.toFinset \ hfinA₂.toFinset
    have hD_card : D.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      have ha1 := hfinA.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
      have ha2 := (Finset.mem_sdiff.mp ha).2
      have hb1 := hfinA.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1
      have hb2 := (Finset.mem_sdiff.mp hb).2
      have ha_lt2 : a < 2 := by
        by_contra hge; push Not at hge
        exact ha2 (hfinA₂.mem_toFinset.mpr ⟨⟨ha1.1, hge⟩, ha1.2⟩)
      have hb_lt2 : b < 2 := by
        by_contra hge; push Not at hge
        exact hb2 (hfinA₂.mem_toFinset.mpr ⟨⟨hb1.1, hge⟩, hb1.2⟩)
      have ha_gt1 : 1 < a := hgt1 ha1.1
      have hb_gt1 : 1 < b := hgt1 hb1.1
      have hsp := h1sp a ha1.1 b hb1.1 hne
      have hlt : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hD_nn : 0 ≤ ∑ α ∈ D, (1 : ℝ) / α := sum_nonneg fun α hα => by
      have := (hfinA.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1).2.1; positivity
    have hD_le1 : ∑ α ∈ D, (1 : ℝ) / α ≤ 1 := by
      calc ∑ α ∈ D, (1 : ℝ) / α
          ≤ ∑ _α ∈ D, (1 : ℝ) := sum_le_sum fun α hα => by
            have := (hfinA.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1).2.1
            exact div_le_one_of_le₀ this (by linarith)
        _ = (D.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 1 := by exact_mod_cast hD_card
    rw [← sub_div, hsum_sdiff]
    exact ⟨div_nonneg hD_nn hlog_pos.le, div_le_div_of_nonneg_right hD_le1 hlog_pos.le⟩
  have hinv_log : Tendsto (fun x : ℝ => (1 : ℝ) / Real.log x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hdiff_tend : Tendsto (fun x : ℝ =>
      (∑' α : ↑(A ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x -
      (∑' α : ↑(A₂ ∩ Set.Icc (1 : ℝ) x), (1 : ℝ) / (α : ℝ)) / Real.log x) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_log
      (eventually_atTop.mpr ⟨2, fun x hx => (hdiff_le x hx).1⟩)
      (eventually_atTop.mpr ⟨2, fun x hx => (hdiff_le x hx).2⟩)
  simpa using hmain.add hdiff_tend

/-- **Erdős Problem #143, Part (i)** (verbatim statement from `FormalConjectures/ErdosProblems/143.lean`):
Every well-separated set `A ⊆ (1, ∞)` satisfies `liminf (|A ∩ [1, x]| / x) = 0`. -/
theorem erdos_143.parts.i : ∀ (A : Set ℝ), WellSeparatedSet A →
    liminf (fun x => (A ∩ (Set.Icc 1 x)).ncard / x) atTop = 0 := fun A hA =>
  liminf_density_eq_zero_of_log_sum hA.1
    (fun x hx y hy hne => by simpa using hA.2.2.2 x hx y hy hne 1 le_rfl)
    (erdos_143_log_sum A hA)

end Erdos143
