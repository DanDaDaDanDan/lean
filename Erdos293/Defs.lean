import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Finset Nat

namespace Erdos293

/-!
# Erdős Problem #293: Definitions, Classical Upper Bound, Monotonicity, and Takenouchi's Theorem

This file defines:
- `OccursAsDenom k m`: `m` occurs as a denominator in a `k`-term distinct unit fraction
  representation of `1`.
- `v k`: the least integer `m ≥ 2` not occurring in any `k`-term distinct unit fraction
  representation of `1`.

And proves:
- `multiset_denom_le_bound`: every denominator in a `k`-term representation of `a / b`
  is at most `(k * b) ^ (2 ^ (k - 1))` (Lemma `folk1` in Bloom–van Doorn).
- `erdos_293_upper`: `∃ C > 0, ∀ᶠ k in atTop, Real.log (Real.log (v k)) ≤ C * k`.
- `occursAsDenom_succ` / `occursAsDenom_mono`: `D_k ⊆ D_{k+1}` for all `k ≥ 2`
  (Lemma 2.1 of van Doorn–Tang).
- `takenouchi`: any representation of `a / b ∈ (0, 1)` as a sum of `k` (not necessarily distinct)
  unit fractions can be converted into a sum of `k` distinct unit fractions.
-/

/-- `OccursAsDenom k m` holds if `m` appears as a denominator in some representation of `1` as
a sum of `k` distinct unit fractions. -/
def OccursAsDenom (k m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ (∀ n ∈ S, 0 < n) ∧ (∑ n ∈ S, (1 : ℚ) / n = 1) ∧ m ∈ S

/-- `v k` is the least integer `m ≥ 2` that does not occur as a denominator in any representation
of `1` as a sum of `k` distinct unit fractions. -/
noncomputable def v (k : ℕ) : ℕ :=
  sInf { m : ℕ | 2 ≤ m ∧ ¬ OccursAsDenom k m }

/-! ### Classical Doubly-Exponential Bound on Denominators (`folk1`) -/

private lemma sum_two_pow_range (i : ℕ) :
    ∑ j ∈ range i, 2 ^ j = 2 ^ i - 1 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

private lemma list_map_sum_eq_sum_range (L : List ℕ) (f : ℕ → ℚ) :
    (L.map f).sum = ∑ j ∈ range L.length, if h : j < L.length then f L[j] else 0 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    rw [add_comm, ih]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' : j < tl.length := mem_range.mp hj
    have hj1 : j + 1 < tl.length + 1 := by omega
    simp [hj', hj1]

/-- If `L` is a nondecreasing list of `k ≥ 1` positive integers whose reciprocals sum to `a / b`
(`a, b > 0`), then every element `L[i]` satisfies `L[i] ≤ (k * b) ^ (2 ^ i)`. -/
private lemma sorted_list_denom_le {L : List ℕ} {a b : ℕ}
    (hb : 0 < b)
    (hpos : ∀ x ∈ L, 0 < x)
    (hsorted : L.Pairwise (· ≤ ·))
    (hsum : (L.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b)
    (i : ℕ) (hi : i < L.length) :
    L[i] ≤ (L.length * b) ^ (2 ^ i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hL_le : ∀ j (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
      intro j hj hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted i j hi hj hlt
    have hsum_range :
        (∑ j ∈ range L.length, if h : j < L.length then (1 : ℚ) / L[j] else 0) =
          (a : ℚ) / b := by
      rw [← hsum, list_map_sum_eq_sum_range]
    have hsplit :
        (a : ℚ) / b - (∑ j ∈ range i, if h : j < L.length then (1 : ℚ) / L[j] else 0) =
          ∑ j ∈ Ico i L.length, if h : j < L.length then (1 : ℚ) / L[j] else 0 := by
      rw [← hsum_range]
      have hsub := sum_range_add_sum_Ico (f := fun j => if h : j < L.length then (1 : ℚ) / L[j] else 0)
        (le_of_lt hi)
      linarith
    have hLi_pos : (0 : ℚ) < L[i] := by exact_mod_cast hpos L[i] (List.getElem_mem hi)
    have hsuffix_le :
        (∑ j ∈ Ico i L.length, if h : j < L.length then (1 : ℚ) / L[j] else 0) ≤
          (L.length : ℚ) / L[i] := by
      calc ∑ j ∈ Ico i L.length, (if h : j < L.length then (1 : ℚ) / L[j] else 0)
          ≤ ∑ _j ∈ Ico i L.length, (1 : ℚ) / L[i] := by
            refine sum_le_sum fun j hj => ?_
            have hj1 : i ≤ j := (mem_Ico.mp hj).1
            have hj2 : j < L.length := (mem_Ico.mp hj).2
            simp only [hj2, ↓reduceDIte]
            have hle : (L[i] : ℚ) ≤ L[j] := by exact_mod_cast hL_le j hj2 hj1
            exact one_div_le_one_div_of_le hLi_pos hle
        _ = ((Ico i L.length).card : ℚ) * ((1 : ℚ) / L[i]) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (L.length : ℚ) * ((1 : ℚ) / L[i]) := by
            gcongr
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le L.length i
        _ = (L.length : ℚ) / L[i] := by ring
    have hsuffix_pos :
        0 < ∑ j ∈ Ico i L.length, if h : j < L.length then (1 : ℚ) / L[j] else 0 := by
      refine sum_pos' (fun j hj => ?_) ⟨i, mem_Ico.mpr ⟨le_rfl, hi⟩, ?_⟩
      · have hj2 : j < L.length := (mem_Ico.mp hj).2
        simp only [hj2, ↓reduceDIte]
        have : (0 : ℚ) < L[j] := by exact_mod_cast hpos L[j] (List.getElem_mem hj2)
        positivity
      · simp only [hi, ↓reduceDIte]
        positivity
    set P : ℕ := b * ∏ j ∈ range i, (if h : j < L.length then L[j] else 1) with hP_def
    have hP_pos : 0 < P := by
      refine Nat.mul_pos hb (prod_pos fun j hj => ?_)
      have hj' : j < L.length := lt_trans (mem_range.mp hj) hi
      simp only [hj', ↓reduceDIte]
      exact hpos L[j] (List.getElem_mem hj')
    have hP_mul_int : ∃ z : ℤ, (z : ℚ) =
        ((a : ℚ) / b - ∑ j ∈ range i, if h : j < L.length then (1 : ℚ) / L[j] else 0) * P := by
      have hterm1 : ∃ z₁ : ℤ, (z₁ : ℚ) = ((a : ℚ) / b) * P := by
        refine ⟨(a * ∏ j ∈ range i, (if h : j < L.length then L[j] else 1) : ℕ), ?_⟩
        rw [hP_def]
        have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
        push_cast
        field_simp [hb']
      have hterm2 : ∀ j ∈ range i, ∃ z : ℤ,
          (z : ℚ) = (if h : j < L.length then (1 : ℚ) / L[j] else 0) * P := by
        intro j hj
        have hj' : j < L.length := lt_trans (mem_range.mp hj) hi
        simp only [hj', ↓reduceDIte]
        have hdvd : L[j] ∣ P := by
          rw [hP_def]
          refine dvd_mul_of_dvd_right ?_ b
          have := dvd_prod_of_mem (fun k => if h : k < L.length then L[k] else 1) hj
          simpa [hj'] using this
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(q : ℤ), ?_⟩
        have hLj_ne : (L[j] : ℚ) ≠ 0 := by exact_mod_cast (hpos L[j] (List.getElem_mem hj')).ne'
        rw [hq]
        push_cast
        field_simp [hLj_ne]
      choose f hf using hterm2
      obtain ⟨z₁, hz₁⟩ := hterm1
      refine ⟨z₁ - ∑ j ∈ range i, if hj : j ∈ range i then f j hj else 0, ?_⟩
      rw [sub_mul, sum_mul]
      push_cast
      rw [hz₁]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      simp [hj, hf j hj]
    obtain ⟨z, hz⟩ := hP_mul_int
    have hz_pos : (0 : ℚ) < (z : ℚ) := by
      rw [hz, hsplit]
      exact mul_pos hsuffix_pos (by exact_mod_cast hP_pos)
    have hz_ge_one : (1 : ℤ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hz_pos
      omega
    have h1_le : (1 : ℚ) ≤ (L.length : ℚ) / L[i] * P := by
      calc (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz_ge_one
        _ = ((a : ℚ) / b - ∑ j ∈ range i, if h : j < L.length then (1 : ℚ) / L[j] else 0) * P := hz
        _ = (∑ j ∈ Ico i L.length, if h : j < L.length then (1 : ℚ) / L[j] else 0) * P := by rw [hsplit]
        _ ≤ ((L.length : ℚ) / L[i]) * P := by gcongr
    have hLi_le_nat : L[i] ≤ L.length * P := by
      have h1' : (L[i] : ℚ) ≤ (L.length : ℚ) * P := by
        have h2 := mul_le_mul_of_nonneg_right h1_le hLi_pos.le
        have hLi_ne : (L[i] : ℚ) ≠ 0 := hLi_pos.ne'
        calc (L[i] : ℚ) = 1 * L[i] := (one_mul _).symm
          _ ≤ ((L.length : ℚ) / L[i] * P) * L[i] := h2
          _ = (L.length : ℚ) * P := by field_simp [hLi_ne]
      exact_mod_cast h1'
    have hprod_le : (∏ j ∈ range i, (if h : j < L.length then L[j] else 1)) ≤
        (L.length * b) ^ (2 ^ i - 1) := by
      calc (∏ j ∈ range i, (if h : j < L.length then L[j] else 1))
          ≤ ∏ j ∈ range i, (L.length * b) ^ (2 ^ j) := by
            refine prod_le_prod' fun j hj => ?_
            have hji : j < i := mem_range.mp hj
            have hjL : j < L.length := lt_trans hji hi
            simp only [hjL, ↓reduceDIte]
            exact ih j hji hjL
        _ = (L.length * b) ^ (∑ j ∈ range i, 2 ^ j) := by rw [prod_pow_eq_pow_sum]
        _ = (L.length * b) ^ (2 ^ i - 1) := by rw [sum_two_pow_range]
    calc L[i] ≤ L.length * P := hLi_le_nat
      _ = (L.length * b) * (∏ j ∈ range i, (if h : j < L.length then L[j] else 1)) := by
          rw [hP_def]; ring
      _ ≤ (L.length * b) * (L.length * b) ^ (2 ^ i - 1) := Nat.mul_le_mul_left _ hprod_le
      _ = (L.length * b) ^ (1 + (2 ^ i - 1)) := by rw [pow_add, pow_one]
      _ = (L.length * b) ^ (2 ^ i) := by
          have h2i : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
          congr 1; omega

/-- Every denominator in a `k`-term multiset unit fraction representation of `a / b` (`b > 0`)
is at most `(k * b) ^ (2 ^ (k - 1))`. -/
theorem multiset_denom_le_bound {M : Multiset ℕ} {a b : ℕ}
    (hb : 0 < b)
    (hpos : ∀ x ∈ M, 0 < x)
    (hsum : (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b)
    {x : ℕ} (hx : x ∈ M) :
    x ≤ (M.card * b) ^ (2 ^ (M.card - 1)) := by
  let L : List ℕ := M.sort (· ≤ ·)
  have hL_coe : (L : Multiset ℕ) = M := Multiset.sort_eq M (· ≤ ·)
  have hL_len : L.length = M.card := by
    rw [← Multiset.coe_card, hL_coe]
  have hL_pos : ∀ y ∈ L, 0 < y := fun y hy => hpos y (by rwa [← hL_coe, Multiset.mem_coe])
  have hL_sorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort M (· ≤ ·)
  have hL_sum : (L.map (fun y : ℕ => (1 : ℚ) / y)).sum = (a : ℚ) / b := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hL_coe]
    exact hsum
  have hxL : x ∈ L := by rwa [← Multiset.mem_coe, hL_coe]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
  have hbound := sorted_list_denom_le hb hL_pos hL_sorted hL_sum i hi
  rw [hL_len] at hbound
  have hcard_pos : 1 ≤ M.card := by
    rw [← hL_len]; omega
  have hbase : 1 ≤ M.card * b := Nat.mul_pos hcard_pos hb
  have hexp : 2 ^ i ≤ 2 ^ (M.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hbound.trans (Nat.pow_le_pow_right hbase hexp)

/-- Lemma `folk1` (Bloom–van Doorn): every denominator in a `k`-term representation of `1`
is at most `k ^ (2 ^ (k - 1))`. -/
theorem finset_denom_le_bound {S : Finset ℕ} {x : ℕ}
    (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1)
    (hx : x ∈ S) :
    x ≤ S.card ^ (2 ^ (S.card - 1)) := by
  have hsum' : (S.val.map (fun n : ℕ => (1 : ℚ) / n)).sum = (1 : ℚ) / (1 : ℕ) := by
    rw [← Finset.sum_eq_multiset_sum]
    simpa using hsum
  have h := multiset_denom_le_bound (M := S.val) (a := 1) (b := 1) (by norm_num) hpos hsum' hx
  simpa using h

/-- Explicit upper bound on `v k` for all `k ≥ 1`. -/
theorem v_le_bound {k : ℕ} (hk : 1 ≤ k) : v k ≤ k ^ (2 ^ (k - 1)) + 1 := by
  have hnot : ¬ OccursAsDenom k (k ^ (2 ^ (k - 1)) + 1) := by
    rintro ⟨S, hcard, hpos, hsum, hmem⟩
    have hle := finset_denom_le_bound hpos hsum hmem
    rw [hcard] at hle
    omega
  have hge2 : 2 ≤ k ^ (2 ^ (k - 1)) + 1 := by
    have : 1 ≤ k ^ (2 ^ (k - 1)) := Nat.one_le_pow _ _ hk
    omega
  exact Nat.sInf_le ⟨hge2, hnot⟩

/-- `2 ≤ v k` for every `k : ℕ`. -/
theorem two_le_v (k : ℕ) : 2 ≤ v k := by
  have hne : { m : ℕ | 2 ≤ m ∧ ¬ OccursAsDenom k m }.Nonempty := by
    rcases eq_or_ne k 0 with rfl | hk
    · refine ⟨2, le_rfl, ?_⟩
      rintro ⟨S, hcard, _, hsum, _⟩
      rw [Finset.card_eq_zero.mp hcard] at hsum
      norm_num at hsum
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      refine ⟨k ^ (2 ^ (k - 1)) + 1, ?_, ?_⟩
      · have : 1 ≤ k ^ (2 ^ (k - 1)) := Nat.one_le_pow _ _ hk1
        omega
      · rintro ⟨S, hcard, hpos, hsum, hmem⟩
        have hle := finset_denom_le_bound hpos hsum hmem
        rw [hcard] at hle
        omega
  exact (Nat.sInf_mem hne).1

/-- Upper bound for Erdős Problem #293: `log (log (v k)) ≤ 2 * k` for all `k ≥ 3`. -/
theorem erdos_293_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in Filter.atTop, Real.log (Real.log (v k : ℝ)) ≤ C * (k : ℝ) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨3, fun k hk => ?_⟩
  have hv_le : (v k : ℝ) ≤ (k : ℝ) ^ (2 ^ (k - 1)) + 1 := by
    exact_mod_cast v_le_bound (by omega)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hv_pos : (0 : ℝ) < (v k : ℝ) := by
    have := two_le_v k; exact_mod_cast (by omega : 0 < v k)
  have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (2 ^ (k - 1)) := one_le_pow₀ (by linarith)
  have hv_le2 : (v k : ℝ) ≤ 2 * (k : ℝ) ^ (2 ^ (k - 1)) := by linarith
  have hlog1 : Real.log (v k : ℝ) ≤ (2 ^ k : ℝ) * (k : ℝ) := by
    calc Real.log (v k : ℝ)
        ≤ Real.log (2 * (k : ℝ) ^ (2 ^ (k - 1))) := Real.log_le_log hv_pos hv_le2
      _ = Real.log 2 + (2 ^ (k - 1) : ℕ) * Real.log k := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 1 + (2 ^ (k - 1) : ℝ) * k := by
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
          have hlogk : Real.log k ≤ k := by
            have := Real.log_le_sub_one_of_pos hk_pos; linarith
          push_cast
          gcongr
      _ ≤ (2 ^ (k - 1) : ℝ) * k + (2 ^ (k - 1) : ℝ) * k := by
          have h1 : (1 : ℝ) ≤ (2 ^ (k - 1) : ℝ) * k := by
            have : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
            nlinarith
          linarith
      _ = (2 ^ k : ℝ) * k := by
          have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          rw [h2k]; ring
  have hlogv_pos : 0 < Real.log (v k : ℝ) := by
    apply Real.log_pos
    have := two_le_v k
    exact_mod_cast (by omega : 1 < v k)
  calc Real.log (Real.log (v k : ℝ))
      ≤ Real.log ((2 ^ k : ℝ) * k) := Real.log_le_log hlogv_pos hlog1
    _ = (k : ℝ) * Real.log 2 + Real.log k := by
        rw [Real.log_mul (by positivity) hk_pos.ne', Real.log_pow]
    _ ≤ (k : ℝ) * 1 + k := by
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hlogk : Real.log k ≤ k := by
          have := Real.log_le_sub_one_of_pos hk_pos; linarith
        gcongr
    _ = 2 * k := by ring

/-! ### Monotonicity of Denominator Occurrence (`D_k ⊆ D_{k+1}` for `k ≥ 2`) -/

private lemma sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle : (S.sort (· ≤ ·))[i] ≤ (S.sort (· ≤ ·))[j] :=
    List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) i j hi hj hij
  have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] :=
    List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·)) i j hi hj hij
  omega

/-- Replacing `x = a * b ∈ S` by `x + a` and `b * (x + a)` preserves the reciprocal sum
and increases cardinality by `1` provided the two new denominators are distinct and not in `S`. -/
private lemma replace_unit_frac {S : Finset ℕ} {x a b : ℕ}
    (hx : x ∈ S) (hpos : ∀ n ∈ S, 0 < n) (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1)
    (hxab : x = a * b) (ha : 0 < a) (hb : 0 < b)
    (h1 : x + a ∉ S) (h2 : b * (x + a) ∉ S) (hne : x + a ≠ b * (x + a)) :
    let S' := insert (b * (x + a)) (insert (x + a) (S.erase x))
    S'.card = S.card + 1 ∧ (∀ n ∈ S', 0 < n) ∧ ∑ n ∈ S', (1 : ℚ) / n = 1 := by
  intro S'
  have h1e : x + a ∉ S.erase x := fun h => h1 (mem_of_mem_erase h)
  have h2e : b * (x + a) ∉ insert (x + a) (S.erase x) := by
    rw [mem_insert]
    push Not
    exact ⟨hne.symm, fun h => h2 (mem_of_mem_erase h)⟩
  have hcard : S'.card = S.card + 1 := by
    rw [card_insert_of_notMem h2e, card_insert_of_notMem h1e, card_erase_of_mem hx]
    have : 1 ≤ S.card := card_pos.mpr ⟨x, hx⟩
    omega
  have hpos' : ∀ n ∈ S', 0 < n := by
    intro n hn
    simp only [S', mem_insert, mem_erase] at hn
    rcases hn with rfl | rfl | ⟨_, hnS⟩
    · exact Nat.mul_pos hb (by omega)
    · omega
    · exact hpos n hnS
  have hsum' : ∑ n ∈ S', (1 : ℚ) / n = 1 := by
    rw [sum_insert h2e, sum_insert h1e]
    have hsplit : ∑ n ∈ S, (1 : ℚ) / n = (1 : ℚ) / x + ∑ n ∈ S.erase x, (1 : ℚ) / n :=
      (add_sum_erase S (fun n => (1 : ℚ) / n) hx).symm
    have hfrac : (1 : ℚ) / (b * (x + a) : ℕ) + (1 : ℚ) / (x + a : ℕ) = (1 : ℚ) / x := by
      rw [hxab]
      have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
      have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      have hba : (b : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [ha', hb', hba]
      ring
    linarith
  exact ⟨hcard, hpos', hsum'⟩

private lemma not_two_unit_fracs_eq_one {a b : ℕ} (ha : 0 < a) (hlt : a < b)
    (hsum : (1 : ℚ) / a + (1 : ℚ) / b = 1) : False := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb_pos : (0 : ℚ) < (1 : ℚ) / b := by
      have : 0 < b := by omega
      positivity
    have h1 : (1 : ℚ) / (1 : ℕ) = 1 := by norm_num
    linarith
  · have ha2 : 2 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    have h1 : (1 : ℚ) / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha2)
    have h2 : (1 : ℚ) / b ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb3)
    linarith

private lemma not_occursAsDenom_two (m : ℕ) : ¬ OccursAsDenom 2 m := by
  rintro ⟨S, hcard, hpos, hsum, _⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
  have hsum' : (1 : ℚ) / a + (1 : ℚ) / b = 1 := by
    simpa [sum_pair hab] using hsum
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact not_two_unit_fracs_eq_one ha hlt hsum'
  · exact not_two_unit_fracs_eq_one hb hgt (by linarith)

private lemma rep_three_eq {S : Finset ℕ} (hcard : S.card = 3)
    (hpos : ∀ n ∈ S, 0 < n) (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1) :
    S = {2, 3, 6} := by
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = 3 := by rw [length_sort, hcard]
  have hL_strict : L.Pairwise (· < ·) := sort_pairwise_lt S
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => mem_sort (· ≤ ·)
  rcases hL_eq : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all only [List.length_nil,
    List.length_cons, Nat.reduceEqDiff, OfNat.zero_ne_ofNat]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hL_strict
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hL_strict
    have hS_eq : S = {a, b, c} := by
      ext x
      rw [← hL_mem]
      simp
    rw [hS_eq] at hpos hsum
    have ha : 0 < a := hpos a (by simp)
    have hsum' : (1 : ℚ) / a + (1 : ℚ) / b + (1 : ℚ) / c = 1 := by
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at hsum
      linarith
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1
      have h1 : (1 : ℚ) / (1 : ℕ) = 1 := by norm_num
      have hb_pos : (0 : ℚ) < (1 : ℚ) / b := by
        have : 0 < b := by omega
        positivity
      have hc_pos : (0 : ℚ) < (1 : ℚ) / c := by
        have : 0 < c := by omega
        positivity
      linarith
    have ha_le2 : a ≤ 2 := by
      by_contra hgt
      have ha3 : 3 ≤ a := by omega
      have hb4 : 4 ≤ b := by omega
      have hc5 : 5 ≤ c := by omega
      have h1 : (1 : ℚ) / a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha3)
      have h2 : (1 : ℚ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
      have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
      linarith
    have ha2 : a = 2 := by omega
    subst ha2
    have h1_2 : (1 : ℚ) / (2 : ℕ) = 1 / 2 := by norm_num
    have hb_ge3 : 3 ≤ b := by omega
    have hb_le3 : b ≤ 3 := by
      by_contra hgt
      have hb4 : 4 ≤ b := by omega
      have hc5 : 5 ≤ c := by omega
      have h2 : (1 : ℚ) / b ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
      have h3 : (1 : ℚ) / c ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
      linarith
    have hb3 : b = 3 := by omega
    subst hb3
    have h1_3 : (1 : ℚ) / (3 : ℕ) = 1 / 3 := by norm_num
    have hc6 : c = 6 := by
      have h1c : (1 : ℚ) / c = 1 / 6 := by linarith
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      field_simp [hc0] at h1c
      exact_mod_cast h1c.symm
    subst hc6
    exact hS_eq

/-- If `p` is prime and `p ∈ S` where `∑_{n ∈ S} 1 / n = 1`, then some OTHER element `n ∈ S \ {p}`
must be divisible by `p`. -/
private lemma prime_dvd_other_denom {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpS : p ∈ S) (hpos : ∀ n ∈ S, 0 < n) (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1) :
    ∃ n ∈ S.erase p, p ∣ n := by
  by_contra hno
  push Not at hno
  set Q : ℕ := ∏ n ∈ S.erase p, n
  have hsplit : (1 : ℚ) / p + ∑ n ∈ S.erase p, (1 : ℚ) / n = 1 := by
    rw [add_sum_erase S (fun n => (1 : ℚ) / n) hpS, hsum]
  have hsum_int : ∃ z : ℤ, (z : ℚ) = ∑ n ∈ S.erase p, (1 : ℚ) / n * Q := by
    have hterm : ∀ n ∈ S.erase p, ∃ q : ℕ, (q : ℚ) = (1 : ℚ) / n * Q := by
      intro n hn
      have hdvd : n ∣ Q := dvd_prod_of_mem id hn
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (hpos n (mem_of_mem_erase hn)).ne'
      rw [hq]; push_cast; field_simp [hn0]
    choose f hf using hterm
    refine ⟨(∑ n ∈ S.erase p, if hn : n ∈ S.erase p then f n hn else 0 : ℕ), ?_⟩
    push_cast
    refine sum_congr rfl fun n hn => ?_
    simp [hn, hf n hn]
  obtain ⟨z, hz⟩ := hsum_int
  have hQp : ((Q : ℤ) - z : ℚ) * p = (Q : ℚ) := by
    have hmul : ((1 : ℚ) / p + ∑ n ∈ S.erase p, (1 : ℚ) / n) * Q = Q := by rw [hsplit, one_mul]
    rw [add_mul, sum_mul, ← hz] at hmul
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    have : (1 : ℚ) / p * Q = (Q : ℚ) - z := by linarith
    calc ((Q : ℚ) - z) * p = (1 : ℚ) / p * Q * p := by rw [this]
      _ = Q := by field_simp [hp0]
  have hp_dvd_Q : p ∣ Q := by
    have hZ : ((Q : ℤ) - z) * (p : ℤ) = (Q : ℤ) := by exact_mod_cast hQp
    have hZ' : (p : ℤ) ∣ (Q : ℤ) := ⟨(Q : ℤ) - z, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hZ'
  have hprime_prod : ∀ T : Finset ℕ, p ∣ ∏ n ∈ T, n → ∃ n ∈ T, p ∣ n := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro h; simp at h; have := hp.ne_one; omega
    | @insert a s has ih =>
      rw [prod_insert has]
      intro h
      rcases hp.dvd_mul.mp h with ha | hs
      · exact ⟨a, mem_insert_self a s, ha⟩
      · obtain ⟨n, hn, hpn⟩ := ih hs
        exact ⟨n, mem_insert_of_mem hn, hpn⟩
  obtain ⟨n, hn, hpn⟩ := hprime_prod (S.erase p) hp_dvd_Q
  exact hno n hn hpn

/-- Lemma 2.1 of van Doorn–Tang: for all `k ≥ 2`, `D_k ⊆ D_{k+1}`. -/
theorem occursAsDenom_succ {k m : ℕ} (hk : 2 ≤ k) (h : OccursAsDenom k m) :
    OccursAsDenom (k + 1) m := by
  by_cases hk2 : k = 2
  · subst hk2; exact absurd h (not_occursAsDenom_two m)
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨S, hcard, hpos, hsum, hm⟩ := h
    have hS := rep_three_eq hcard hpos hsum
    subst hS
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · refine ⟨{2, 3, 7, 42}, by decide, by decide, by norm_num, by decide⟩
    · refine ⟨{2, 3, 7, 42}, by decide, by decide, by norm_num, by decide⟩
    · refine ⟨{2, 4, 6, 12}, by decide, by decide, by norm_num, by decide⟩
  have hk4 : 4 ≤ k := by omega
  obtain ⟨S, hcard, hpos, hsum, hm⟩ := h
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = k := by rw [length_sort, hcard]
  have hL_strict : L.Pairwise (· < ·) := sort_pairwise_lt S
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => mem_sort (· ≤ ·)
  have hget_lt : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    List.pairwise_iff_getElem.mp hL_strict
  have hget_mem : ∀ i (hi : i < L.length), L[i] ∈ S := fun i hi =>
    (hL_mem _).mp (List.getElem_mem hi)
  set x0 := L[k - 1]'(by omega)
  set x1 := L[k - 2]'(by omega)
  set x2 := L[k - 3]'(by omega)
  have hx0_mem : x0 ∈ S := hget_mem (k - 1) (by omega)
  have hx1_mem : x1 ∈ S := hget_mem (k - 2) (by omega)
  have hx2_mem : x2 ∈ S := hget_mem (k - 3) (by omega)
  have hx2_lt_x1 : x2 < x1 := hget_lt (k - 3) (k - 2) (by omega) (by omega) (by omega)
  have hx1_lt_x0 : x1 < x0 := hget_lt (k - 2) (k - 1) (by omega) (by omega) (by omega)
  have hx0_max : ∀ n ∈ S, n ≤ x0 := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem n).mpr hn)
    rcases (show i = k - 1 ∨ i < k - 1 by omega) with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hget_lt i (k - 1) hi (by omega) hlt)
  have hL0_ge2 : 2 ≤ L[0]'(by omega) := by
    have h0pos : 0 < L[0]'(by omega) := hpos _ (hget_mem 0 (by omega))
    by_contra hlt
    have hL0_eq1 : L[0]'(by omega) = 1 := by omega
    have h1mem : 1 ∈ S := by rw [← hL0_eq1]; exact hget_mem 0 (by omega)
    have hother : x0 ∈ S.erase 1 := mem_erase.mpr ⟨by
      have := hget_lt 0 (k - 1) (by omega) (by omega) (by omega); omega, hx0_mem⟩
    have hsplit : ∑ n ∈ S, (1 : ℚ) / n = (1 : ℚ) / (1 : ℕ) + ∑ n ∈ S.erase 1, (1 : ℚ) / n :=
      (add_sum_erase S (fun n => (1 : ℚ) / n) h1mem).symm
    have h1q : (1 : ℚ) / (1 : ℕ) = 1 := by norm_num
    have hrem_pos : 0 < ∑ n ∈ S.erase 1, (1 : ℚ) / n :=
      sum_pos' (fun n hn => by have := hpos n (mem_of_mem_erase hn); positivity)
        ⟨x0, hother, by have := hpos x0 hx0_mem; positivity⟩
    linarith
  have hx2_ge3 : 3 ≤ x2 := by
    have := hget_lt 0 (k - 3) (by omega) (by omega) (by omega)
    omega
  have not_mem_of_gt_x0 : ∀ y, x0 < y → y ∉ S := fun y hy hyS => by
    have := hx0_max y hyS; omega
  have not_mem_between_x1_x0 : ∀ y, x1 < y → y < x0 → y ∉ S := by
    intro y hy1 hy0 hyS
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem y).mpr hyS)
    have hi1 : k - 2 < i := by
      by_contra hle
      rcases (show i = k - 2 ∨ i < k - 2 by omega) with rfl | hlt
      · omega
      · have := hget_lt i (k - 2) hi (by omega) hlt; omega
    have hi0 : i < k - 1 := by
      by_contra hge
      have : i = k - 1 := by omega
      subst this; omega
    omega
  have not_mem_between_x2_x1 : ∀ y, x2 < y → y < x1 → y ∉ S := by
    intro y hy2 hy1 hyS
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem y).mpr hyS)
    have hi2 : k - 3 < i := by
      by_contra hle
      rcases (show i = k - 3 ∨ i < k - 3 by omega) with rfl | hlt
      · omega
      · have := hget_lt i (k - 3) hi (by omega) hlt; omega
    have hi1 : i < k - 2 := by
      by_contra hge
      rcases (show i = k - 2 ∨ k - 2 < i by omega) with rfl | hlt
      · omega
      · have := hget_lt (k - 2) i (by omega) hi hlt; omega
    omega
  -- Case 1: m ≠ x0. Replace x0 by x0 + 1 and x0 * (x0 + 1).
  by_cases hmx0 : m ≠ x0
  · have hrep := replace_unit_frac hx0_mem hpos hsum
      (a := 1) (b := x0) (by ring) (by norm_num) (by omega)
      (not_mem_of_gt_x0 (x0 + 1) (by omega))
      (not_mem_of_gt_x0 (x0 * (x0 + 1)) (by nlinarith))
      (by nlinarith)
    refine ⟨_, by rw [hrep.1, hcard], hrep.2.1, hrep.2.2, ?_⟩
    simp [hmx0, hm]
  push Not at hmx0
  -- Case 2: m = x0 and x0 ∉ {x1 + 1, x1 * (x1 + 1)}.
  by_cases hx0_special : x0 ≠ x1 + 1 ∧ x0 ≠ x1 * (x1 + 1)
  · have h1_not : x1 + 1 ∉ S := by
      rcases lt_or_gt_of_ne hx0_special.1.symm with hlt | hgt
      · exact not_mem_between_x1_x0 (x1 + 1) (by omega) hlt
      · exact not_mem_of_gt_x0 (x1 + 1) hgt
    have h2_not : x1 * (x1 + 1) ∉ S := by
      rcases lt_or_gt_of_ne hx0_special.2.symm with hlt | hgt
      · exact not_mem_between_x1_x0 (x1 * (x1 + 1)) (by nlinarith) hlt
      · exact not_mem_of_gt_x0 (x1 * (x1 + 1)) hgt
    have hrep := replace_unit_frac hx1_mem hpos hsum
      (a := 1) (b := x1) (by ring) (by norm_num) (by omega)
      h1_not h2_not (by nlinarith)
    refine ⟨_, by rw [hrep.1, hcard], hrep.2.1, hrep.2.2, ?_⟩
    simp [hmx0, hx0_mem, show x0 ≠ x1 by omega]
  have hx0_or : x0 = x1 + 1 ∨ x0 = x1 * (x1 + 1) := by tauto
  by_cases hx1_prime : x1.Prime
  · -- Case 3b: x1 is prime. First rule out x0 = x1 + 1.
    have hx0_eq : x0 = x1 * (x1 + 1) := by
      rcases hx0_or with hbad | hgood
      · exfalso
        obtain ⟨n, hn, hdvd⟩ := prime_dvd_other_denom hx1_prime hx1_mem hpos hsum
        have hnS : n ∈ S := mem_of_mem_erase hn
        have hn_ne : n ≠ x1 := (mem_erase.mp hn).1
        have hn_pos : 0 < n := hpos n hnS
        have hn_le : n ≤ x1 + 1 := hbad ▸ hx0_max n hnS
        have hle1 : x1 ≤ n := Nat.le_of_dvd hn_pos hdvd
        have hneq : n = x1 + 1 := by omega
        rw [hneq] at hdvd
        have h1 : x1 ∣ 1 := (Nat.dvd_add_right (dvd_refl x1)).mp hdvd
        have : x1 ≤ 1 := Nat.le_of_dvd (by norm_num) h1
        omega
      · exact hgood
    -- Subcase 3b(i): x1 ≠ x2 + 1.
    by_cases hx1_eq : x1 ≠ x2 + 1
    · have h1_not : x2 + 1 ∉ S := not_mem_between_x2_x1 (x2 + 1) (by omega) (by omega)
      have h2_not : x2 * (x2 + 1) ∉ S := by
        have hlt_x0 : x2 * (x2 + 1) < x0 := by rw [hx0_eq]; nlinarith
        have hne_x1 : x2 * (x2 + 1) ≠ x1 := by
          intro heq
          have h2dvd : x2 ∣ x1 := ⟨x2 + 1, heq.symm⟩
          rcases hx1_prime.eq_one_or_self_of_dvd x2 h2dvd with h | h <;> omega
        rcases lt_or_gt_of_ne hne_x1 with hlt | hgt
        · exact not_mem_between_x2_x1 (x2 * (x2 + 1)) (by nlinarith) hlt
        · exact not_mem_between_x1_x0 (x2 * (x2 + 1)) hgt hlt_x0
      have hrep := replace_unit_frac hx2_mem hpos hsum
        (a := 1) (b := x2) (by ring) (by norm_num) (by omega)
        h1_not h2_not (by nlinarith)
      refine ⟨_, by rw [hrep.1, hcard], hrep.2.1, hrep.2.2, ?_⟩
      simp [hmx0, hx0_mem, show x0 ≠ x2 by omega]
    · -- Subcase 3b(ii): x1 = x2 + 1, so x2 is even ≥ 4.
      push Not at hx1_eq
      have hx1_odd : Odd x1 := hx1_prime.odd_of_ne_two (by omega)
      have hx2_even : Even x2 := by
        obtain ⟨t, ht⟩ := hx1_odd
        exact ⟨t, by omega⟩
      obtain ⟨b, hb⟩ := hx2_even
      have hb_ge2 : 2 ≤ b := by omega
      have h1_not : x2 + 2 ∉ S :=
        not_mem_between_x1_x0 (x2 + 2) (by omega) (by rw [hx0_eq]; nlinarith)
      have h2_not : b * (x2 + 2) ∉ S :=
        not_mem_between_x1_x0 (b * (x2 + 2)) (by nlinarith) (by rw [hx0_eq]; nlinarith)
      have hrep := replace_unit_frac hx2_mem hpos hsum
        (a := 2) (b := b) (by omega) (by norm_num) (by omega)
        h1_not h2_not (by nlinarith)
      refine ⟨_, by rw [hrep.1, hcard], hrep.2.1, hrep.2.2, ?_⟩
      simp [hmx0, hx0_mem, show x0 ≠ x2 by omega]
  · -- Case 3a: x1 is composite (and x1 ≥ 4).
    have hx1_ne1 : x1 ≠ 1 := by omega
    let a := x1.minFac
    have ha_prime : a.Prime := Nat.minFac_prime hx1_ne1
    obtain ⟨b, hb⟩ := Nat.minFac_dvd x1
    have ha_gt1 : 1 < a := ha_prime.one_lt
    have hb_gt1 : 1 < b := by
      by_contra hle
      have hb1 : b = 1 := by
        have : b ≠ 0 := by rintro rfl; simp at hb; omega
        omega
      rw [hb1, mul_one] at hb
      exact hx1_prime (hb ▸ ha_prime)
    have h1_gt : x1 + 1 < x1 + a := by omega
    have h1_lt : x1 + a < b * (x1 + a) := by nlinarith
    have h2_lt : b * (x1 + a) < x1 * (x1 + 1) := by
      have : b * (x1 + a) = x1 * (b + 1) := by rw [hb]; ring
      rw [this]
      have : b < x1 := by nlinarith
      nlinarith
    have hnot_mem : ∀ y, x1 + 1 < y → y < x1 * (x1 + 1) → y ∉ S := by
      intro y hy1 hy2
      rcases hx0_or with hx0_1 | hx0_2
      · exact not_mem_of_gt_x0 y (by omega)
      · exact not_mem_between_x1_x0 y (by omega) (by omega)
    have hrep := replace_unit_frac hx1_mem hpos hsum
      (a := a) (b := b) hb (by omega) (by omega)
      (hnot_mem (x1 + a) h1_gt (lt_trans h1_lt h2_lt))
      (hnot_mem (b * (x1 + a)) (lt_trans h1_gt h1_lt) h2_lt)
      (Nat.ne_of_lt h1_lt)
    refine ⟨_, by rw [hrep.1, hcard], hrep.2.1, hrep.2.2, ?_⟩
    simp [hmx0, hx0_mem, show x0 ≠ x1 by omega]

theorem occursAsDenom_mono {k₁ k₂ m : ℕ} (h1 : 2 ≤ k₁) (hle : k₁ ≤ k₂)
    (h : OccursAsDenom k₁ m) : OccursAsDenom k₂ m := by
  induction hle with
  | refl => exact h
  | @step k' hle' ih => exact occursAsDenom_succ (le_trans h1 hle') ih

/-! ### Takenouchi's Theorem (Distinct Denominators from Multiset Representations) -/

private lemma multiset_sum_le_card_mul (N : Multiset ℕ) (B : ℕ) (h : ∀ x ∈ N, x ≤ B) :
    N.sum ≤ N.card * B := by
  induction N using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha : a ≤ B := h a (Multiset.mem_cons_self a s)
    have hs : s.sum ≤ s.card * B := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    nlinarith

/-- One reduction step of Takenouchi's theorem: if `M` has a repeated element `x ≥ 3`,
replace two copies of `x` with two positive integers having the same reciprocal sum
and strictly larger sum of denominators. -/
private lemma takenouchi_step {M : Multiset ℕ} {q : ℚ}
    (hq : q < 1)
    (hpos : ∀ x ∈ M, 0 < x)
    (hsum : (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = q)
    (hnd : ¬ M.Nodup) :
    ∃ M' : Multiset ℕ, M'.card = M.card ∧ (∀ x ∈ M', 0 < x) ∧
      (M'.map (fun x : ℕ => (1 : ℚ) / x)).sum = q ∧ M.sum < M'.sum := by
  rw [Multiset.nodup_iff_count_le_one] at hnd
  push Not at hnd
  obtain ⟨x, hx_cnt⟩ := hnd
  have hx_mem : x ∈ M := Multiset.count_pos.mp (by omega)
  have hx_pos : 0 < x := hpos x hx_mem
  have hsub : (x ::ₘ x ::ₘ 0 : Multiset ℕ) ≤ M := by
    rw [Multiset.le_iff_count]
    intro y
    by_cases hy : y = x
    · subst hy; simp; omega
    · simp [hy]
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hsub
  have hR_pos : ∀ y ∈ R, 0 < y := fun y hy => hpos y (by rw [hR]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hsum_R : (1 : ℚ) / x + (1 : ℚ) / x + (R.map (fun y : ℕ => (1 : ℚ) / y)).sum = q := by
    rw [← hsum, hR, Multiset.map_add, Multiset.sum_add]
    simp [add_assoc]
  have hR_sum_nonneg : 0 ≤ (R.map (fun y : ℕ => (1 : ℚ) / y)).sum := by
    apply Multiset.sum_nonneg
    intro z hz
    rw [Multiset.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have := hR_pos y hy; positivity
  have hx_ge3 : 3 ≤ x := by
    by_contra hlt
    have hx_le2 : x ≤ 2 := by omega
    have h1 : (1 : ℚ) / 2 ≤ (1 : ℚ) / x := one_div_le_one_div_of_le (by exact_mod_cast hx_pos) (by exact_mod_cast hx_le2)
    linarith
  have hMsum : M.sum = x + x + R.sum := by
    rw [hR]; simp [add_assoc]
  rcases Nat.even_or_odd x with ⟨y, hy⟩ | ⟨y, hy⟩
  · -- x = y + y with y ≥ 2
    have hy2 : 2 ≤ y := by omega
    refine ⟨(y + 1) ::ₘ (y * (y + 1)) ::ₘ R, ?_, ?_, ?_, ?_⟩
    · rw [hR]; simp
    · intro z hz
      simp only [Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | hzR
      · omega
      · nlinarith
      · exact hR_pos z hzR
    · rw [← hsum_R]
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hfrac : (1 : ℚ) / (y + 1 : ℕ) + (1 : ℚ) / (y * (y + 1) : ℕ) = (1 : ℚ) / x + (1 : ℚ) / x := by
        rw [hy]
        have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
        have hy1 : (y : ℚ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hy0, hy1]
      linarith
    · rw [hMsum]
      simp only [Multiset.sum_cons]
      nlinarith
  · -- x = 2 * y + 1 with y ≥ 1
    have hy1 : 1 ≤ y := by omega
    refine ⟨(y + 1) ::ₘ ((y + 1) * (2 * y + 1)) ::ₘ R, ?_, ?_, ?_, ?_⟩
    · rw [hR]; simp
    · intro z hz
      simp only [Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | hzR
      · omega
      · nlinarith
      · exact hR_pos z hzR
    · rw [← hsum_R]
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hfrac : (1 : ℚ) / (y + 1 : ℕ) + (1 : ℚ) / ((y + 1) * (2 * y + 1) : ℕ) =
          (1 : ℚ) / x + (1 : ℚ) / x := by
        rw [hy]
        have h1 : (y : ℚ) + 1 ≠ 0 := by positivity
        have h2 : 2 * (y : ℚ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [h1, h2]
        ring
      linarith
    · rw [hMsum]
      simp only [Multiset.sum_cons]
      nlinarith

/-- Takenouchi's theorem (for `a / b ∈ (0, 1)`): any representation of `a / b` as a sum of `k`
unit fractions (with multiplicity) can be converted into a representation as a sum of `k`
distinct unit fractions. -/
theorem takenouchi {a b : ℕ} (ha : 0 < a) (hab : a < b) (M : Multiset ℕ)
    (hpos : ∀ x ∈ M, 0 < x)
    (hsum : (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b) :
    ∃ S : Finset ℕ, S.card = M.card ∧ (∀ x ∈ S, 0 < x) ∧
      ∑ x ∈ S, (1 : ℚ) / x = (a : ℚ) / b := by
  have hb : 0 < b := lt_trans ha hab
  have hq : (a : ℚ) / b < 1 := by
    rw [div_lt_one (by exact_mod_cast hb)]
    exact_mod_cast hab
  let Bmax : ℕ := M.card * (M.card * b) ^ (2 ^ (M.card - 1))
  have hbound : ∀ N : Multiset ℕ, N.card = M.card → (∀ x ∈ N, 0 < x) →
      (N.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b → N.sum ≤ Bmax := by
    intro N hcard hNpos hNsum
    have hle : ∀ x ∈ N, x ≤ (M.card * b) ^ (2 ^ (M.card - 1)) := by
      intro x hx
      have := multiset_denom_le_bound hb hNpos hNsum hx
      rwa [hcard] at this
    have h1 := multiset_sum_le_card_mul N ((M.card * b) ^ (2 ^ (M.card - 1))) hle
    rwa [hcard] at h1
  suffices ∀ d : ℕ, ∀ N : Multiset ℕ, N.card = M.card → (∀ x ∈ N, 0 < x) →
      (N.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b → Bmax - N.sum ≤ d →
      ∃ S : Finset ℕ, S.card = M.card ∧ (∀ x ∈ S, 0 < x) ∧
        ∑ x ∈ S, (1 : ℚ) / x = (a : ℚ) / b by
    exact this (Bmax - M.sum) M rfl hpos hsum le_rfl
  intro d
  induction d with
  | zero =>
    intro N hcard hNpos hNsum hd
    by_cases hnd : N.Nodup
    · refine ⟨⟨N, hnd⟩, hcard, hNpos, ?_⟩
      rw [Finset.sum_eq_multiset_sum]
      exact hNsum
    · obtain ⟨N', hN'card, hN'pos, hN'sum, hlt⟩ := takenouchi_step hq hNpos hNsum hnd
      have hN'le := hbound N' (hN'card.trans hcard) hN'pos hN'sum
      omega
  | succ d ih =>
    intro N hcard hNpos hNsum hd
    by_cases hnd : N.Nodup
    · refine ⟨⟨N, hnd⟩, hcard, hNpos, ?_⟩
      rw [Finset.sum_eq_multiset_sum]
      exact hNsum
    · obtain ⟨N', hN'card, hN'pos, hN'sum, hlt⟩ := takenouchi_step hq hNpos hNsum hnd
      have hNle := hbound N hcard hNpos hNsum
      exact ih N' (hN'card.trans hcard) hN'pos hN'sum (by omega)

end Erdos293
