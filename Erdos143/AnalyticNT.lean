import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elementary Analytic Number Theory for Erdős Problem #143

Mertens' first, second, and third estimates (up to `O(1)` / constant factors),
prime-divisor reciprocal bounds, and Halberstam–Richert bounds for bounded
nonnegative multiplicative functions (`lem:mult-fnc-bound` of KLL25).
-/

namespace Erdos143

open Finset Nat Real Filter MeasureTheory
open scoped Chebyshev

/-! ### Part 1: Elementary Inequalities and Prime-Power Sums -/

lemma sum_inv_sq_Icc_two_le (N : ℕ) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  rcases lt_or_ge N 2 with hN | hN
  · rw [Icc_eq_empty_of_lt hN, sum_empty]; norm_num
  · have htel : ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
        ∑ n ∈ Icc 2 N, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < n := by linarith
      rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one,
          show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsum : ∀ M : ℕ, 2 ≤ M →
        ∑ n ∈ Icc 2 M, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 - 1 / (M : ℝ) := by
      intro M hM
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      induction k with
      | zero => norm_num
      | succ k ihk =>
        rw [show k + 1 + 2 = (k + 2) + 1 by omega,
            sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1), ihk (by omega)]
        push_cast; ring
    have := hsum N hN
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma sum_prime_inv_sq_le (N : ℕ) :
    ∑ p ∈ primesLE N, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  have hsub : primesLE N ⊆ Icc 2 N := fun p hp => by
    rw [mem_primesLE] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_inv_sq_Icc_two_le N)

/-- Telescoping bound `∑_{n=2}^N 1 / (n * √n) ≤ 2`. -/
lemma sum_inv_mul_sqrt_Icc_two_le (N : ℕ) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤ 2 := by
  rcases lt_or_ge N 2 with hN | hN
  · rw [Icc_eq_empty_of_lt hN, sum_empty]; norm_num
  · have htel : ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤
        ∑ n ∈ Icc 2 N, (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt n) := by
      refine sum_le_sum fun n hn => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have h1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have h2 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
      have hle : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
      have hsq1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) = (n : ℝ) - 1 :=
        Real.mul_self_sqrt (by linarith)
      have hsq2 : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      have hdiff : (Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) = 1 := by
        nlinarith
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      -- Need: 1 * (√(n-1) * √n) ≤ (2 * √n - 2 * √(n-1)) * (n * √n)
      -- Multiply both sides by (√n + √(n-1)) > 0:
      have hsum_pos : 0 < Real.sqrt n + Real.sqrt ((n : ℝ) - 1) := by linarith
      suffices h : 1 * (Real.sqrt ((n : ℝ) - 1) * Real.sqrt n) * (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) ≤
          (2 * Real.sqrt n - Real.sqrt ((n : ℝ) - 1) * 2) * ((n : ℝ) * Real.sqrt n) *
            (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) from le_of_mul_le_mul_right h hsum_pos
      have hrhs : (2 * Real.sqrt n - Real.sqrt ((n : ℝ) - 1) * 2) * ((n : ℝ) * Real.sqrt n) *
          (Real.sqrt n + Real.sqrt ((n : ℝ) - 1)) = 2 * (n : ℝ) * Real.sqrt n := by
        calc (2 * Real.sqrt n - Real.sqrt ((n : ℝ) - 1) * 2) * ((n : ℝ) * Real.sqrt n) *
              (Real.sqrt n + Real.sqrt ((n : ℝ) - 1))
            = 2 * ((Real.sqrt n - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt n + Real.sqrt ((n : ℝ) - 1))) *
              ((n : ℝ) * Real.sqrt n) := by ring
          _ = 2 * 1 * ((n : ℝ) * Real.sqrt n) := by rw [hdiff]
          _ = 2 * (n : ℝ) * Real.sqrt n := by ring
      rw [hrhs]
      nlinarith [mul_le_mul_of_nonneg_right hle h2.le]
    have hsum : ∀ M : ℕ, 2 ≤ M →
        ∑ n ∈ Icc 2 M, (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt n) = 2 - 2 / Real.sqrt M := by
      intro M hM
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      induction k with
      | zero => simp; norm_num
      | succ k ihk =>
        rw [show k + 1 + 2 = (k + 2) + 1 by omega,
            sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1), ihk (by omega)]
        have : (((k + 2 + 1 : ℕ) : ℝ) - 1) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [this]; ring
    have := hsum N hN
    have hpos : 0 ≤ 2 / Real.sqrt N := by positivity
    linarith

lemma sum_prime_log_div_p_mul_pred_le (N : ℕ) :
    ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : primesLE N ⊆ Icc 2 N := fun p hp => by
    rw [mem_primesLE] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  calc ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ primesLE N, 4 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt p)) := by
        refine sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
        have hsqrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
        have hlogp : Real.log p ≤ 2 * Real.sqrt p := by
          have h1 : Real.log (Real.sqrt p) ≤ Real.sqrt p - 1 := Real.log_le_sub_one_of_pos hsqrt
          rw [Real.log_sqrt (by linarith)] at h1
          linarith
        have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (by linarith)
        have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
        have h1 : Real.log p * ((p : ℝ) * Real.sqrt p) ≤ (2 * Real.sqrt p) * ((p : ℝ) * Real.sqrt p) :=
          mul_le_mul_of_nonneg_right hlogp (by positivity)
        have h2 : (2 * Real.sqrt p) * ((p : ℝ) * Real.sqrt p) = 2 * (p : ℝ) * (p : ℝ) := by nlinarith
        nlinarith
    _ = 4 * ∑ p ∈ primesLE N, (1 : ℝ) / ((p : ℝ) * Real.sqrt p) := (mul_sum _ _ _).symm
    _ ≤ 4 * ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 4 * 2 := by gcongr; exact sum_inv_mul_sqrt_Icc_two_le N
    _ = 8 := by norm_num

/-- For `x ∈ [0, 1/2]`, `-x - 2 * x^2 ≤ log(1 - x) ≤ -x`. -/
lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have h1 : 0 < 1 - x := by linarith
  constructor
  · have h2 : Real.log (1 - x) = -Real.log (1 + x / (1 - x)) := by
      rw [← Real.log_inv]; congr 1; field_simp; ring
    rw [h2]
    have h3 : Real.log (1 + x / (1 - x)) ≤ x / (1 - x) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
      rw [div_le_iff₀ h1]; nlinarith
    linarith
  · exact (Real.log_le_sub_one_of_pos h1).trans_eq (by ring)

/-- For `x ≥ 0`, `x / (1 + x) ≤ log (1 + x) ≤ x`. -/
lemma log_one_add_bounds {x : ℝ} (hx0 : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have h1 : 0 < 1 + x := by linarith
  constructor
  · have h2 : Real.log (1 + x) = -Real.log (1 - x / (1 + x)) := by
      rw [← Real.log_inv]; congr 1; field_simp; ring
    rw [h2]
    have h3 : Real.log (1 - x / (1 + x)) ≤ -(x / (1 + x)) :=
      (Real.log_le_sub_one_of_pos (by
        have : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
        rw [this]; positivity)).trans_eq (by ring)
    linarith
  · exact (Real.log_le_sub_one_of_pos h1).trans_eq (by ring)

/-- `∑_{k=2}^M (1/p)^k ≤ 1 / (p * (p - 1))` for `p ≥ 2`. -/
lemma sum_geom_ge_two_le {p : ℝ} (hp : 2 ≤ p) (M : ℕ) :
    ∑ k ∈ Icc 2 M, ((1 : ℝ) / p) ^ k ≤ 1 / (p * (p - 1)) := by
  rcases lt_or_ge M 2 with hM | hM
  · rw [Icc_eq_empty_of_lt hM, sum_empty]
    have : 0 < p - 1 := by linarith
    positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
    have hshift : ∑ k ∈ Icc 2 (m + 2), ((1 : ℝ) / p) ^ k =
        ((1 : ℝ) / p) ^ 2 * ∑ j ∈ range (m + 1), ((1 : ℝ) / p) ^ j := by
      rw [mul_sum]
      refine sum_nbij (· - 2)
        (fun k hk => by rw [mem_Icc] at hk; rw [mem_range]; omega)
        (fun a ha b hb h => by rw [mem_coe, mem_Icc] at ha hb; dsimp at h; omega)
        (fun j hj => by
          rw [mem_coe, mem_range] at hj
          exact ⟨j + 2, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩)
        (fun k hk => by rw [mem_Icc] at hk; rw [← pow_add, show 2 + (k - 2) = k by omega])
    have hp1 : 0 < p - 1 := by linarith
    have hlt1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    rw [hshift, geom_sum_eq hlt1.ne]
    have hpos1 : (0 : ℝ) < 1 - (1 : ℝ) / p := by linarith
    have hnum : 1 - ((1 : ℝ) / p) ^ (m + 1) ≤ 1 := by
      have : 0 ≤ ((1 : ℝ) / p) ^ (m + 1) := by positivity
      linarith
    calc ((1 : ℝ) / p) ^ 2 * ((((1 : ℝ) / p) ^ (m + 1) - 1) / ((1 : ℝ) / p - 1))
        = ((1 : ℝ) / p) ^ 2 * ((1 - ((1 : ℝ) / p) ^ (m + 1)) / (1 - (1 : ℝ) / p)) := by
          congr 1; rw [← neg_div_neg_eq]; ring
      _ ≤ ((1 : ℝ) / p) ^ 2 * (1 / (1 - (1 : ℝ) / p)) := by gcongr
      _ = 1 / (p * (p - 1)) := by field_simp

/-- `log(n!)` satisfies `n * log n - n ≤ log(n!) ≤ n * log n` for `n ≥ 1`. -/
lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) ∧
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hlog : Real.log (n ! : ℝ) = ∑ k ∈ Icc 1 n, Real.log k := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp
      · rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
            ih (by omega), sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), add_comm]
  rw [hlog]
  constructor
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ∫ t in (k : ℝ)..(k + 1 : ℝ), Real.log t ≤ Real.log (k + 1 : ℕ) := by
      intro k hk
      calc ∫ t in (k : ℝ)..(k + 1 : ℝ), Real.log t
          ≤ ∫ _ in (k : ℝ)..(k + 1 : ℝ), Real.log (k + 1 : ℕ) := by
            refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const ?_
            · exact ContinuousOn.intervalIntegrable (fun t ht => by
                rw [Set.uIcc_of_le (by linarith)] at ht
                exact (Real.continuousAt_log (by
                  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                  linarith [ht.1])).continuousWithinAt)
            · intro t ht
              have : (1 : ℝ) ≤ k := by exact_mod_cast hk
              exact Real.log_le_log (by linarith [ht.1]) (by push_cast; linarith [ht.2])
        _ = Real.log (k + 1 : ℕ) := by simp
    have hint : ∫ t in (1 : ℝ)..(n : ℝ), Real.log t = (n : ℝ) * Real.log n - n + 1 := by
      have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (n : ℝ),
          HasDerivAt (fun x => x * Real.log x - x) (Real.log t) t := by
        intro t ht
        rw [Set.uIcc_of_le (by exact_mod_cast hn)] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
        have h2 : HasDerivAt (fun x : ℝ => x * Real.log x - x) (1 * Real.log t + t * t⁻¹ - 1) t :=
          h1.sub (hasDerivAt_id t)
        convert h2 using 1
        rw [one_mul, mul_inv_cancel₀ ht0, add_sub_cancel_right]
      have hcont : IntervalIntegrable Real.log volume (1 : ℝ) (n : ℝ) :=
        ContinuousOn.intervalIntegrable fun t ht => by
          rw [Set.uIcc_of_le (by exact_mod_cast hn)] at ht
          exact (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
      simp
    have hsum_int : ∀ m : ℕ,
        ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t ≤ ∑ k ∈ Icc 1 (m + 1), Real.log k := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        have hint1 : IntervalIntegrable Real.log volume (1 : ℝ) (m + 1 : ℕ) :=
          ContinuousOn.intervalIntegrable fun t ht => by
            rw [Set.uIcc_of_le h1] at ht
            exact (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
        have hint2 : IntervalIntegrable Real.log volume (m + 1 : ℕ) (((m + 1 : ℕ) : ℝ) + 1) :=
          ContinuousOn.intervalIntegrable fun t ht => by
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
        rw [show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
        have hs := hstep (m + 1) (by omega)
        linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := hsum_int m
    linarith
  · calc ∑ k ∈ Icc 1 n, Real.log k
        ≤ ∑ _k ∈ Icc 1 n, Real.log n := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_Icc] at hk
          have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          exact Real.log_le_log hkpos (by exact_mod_cast hk.2)
      _ = (n : ℝ) * Real.log n := by simp

/-- Legendre's formula in logarithmic form. -/
lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n ! : ℝ) =
      ∑ p ∈ primesLE n, (∑ k ∈ Icc 1 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ)) * Real.log p := by
  have hfac_ne : (n ! : ℕ) ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n ! : ℝ) = ∏ p ∈ (n !).primeFactors, ((p : ℝ) ^ (n !).factorization p) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hfac_ne).symm
  rw [hprod, Real.log_prod (fun p hp => by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    exact pow_ne_zero _ hp'.ne')]
  simp_rw [Real.log_pow]
  have hpf : (n !).primeFactors = primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, mem_primesLE]
    refine ⟨fun ⟨hp, hdvd, _⟩ => ⟨?_, hp⟩, fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle, hfac_ne⟩⟩
    exact hp.dvd_factorial.mp hdvd
  rw [hpf]
  refine sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (mem_primesLE.mp hp).2
  have hleg : (n !).factorization p = ∑ k ∈ Icc 1 (Nat.log p n), n / p ^ k := by
    have : Fact p.Prime := ⟨hpp⟩
    rw [Nat.factorization_def _ hpp, padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
    rw [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  rw [hleg, Nat.cast_sum]

/-! ### Part 2: Mertens' First, Second, and Third Theorems -/

/-- Mertens' first theorem: `|∑_{p ≤ x} (log p) / p - log x| ≤ 12` for all `x ≥ 2`. -/
theorem mertens_log_div_p :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C := by
  refine ⟨12, by norm_num, fun x hx => ?_⟩
  set n : ℕ := ⌊x⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor hx
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  have hnx1 : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnx2 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogx_diff : 0 ≤ Real.log x - Real.log n ∧ Real.log x - Real.log n ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hnpos hnx1)
    · rw [← Real.log_div (by linarith) hnpos.ne']
      calc Real.log (x / n) ≤ x / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 1 / n := by rw [div_sub_one hnpos.ne']; gcongr; linarith
        _ ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn1
  have hleg := log_factorial_eq_sum_primesLE n
  have hsplit : Real.log (n ! : ℝ) =
      ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * Real.log p +
      ∑ p ∈ primesLE n, (∑ k ∈ Icc 2 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ)) * Real.log p := by
    rw [hleg, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (mem_primesLE.mp hp).2
    have hle : p ≤ n := (mem_primesLE.mp hp).1
    have hlog_ge : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hle)
    rw [← add_mul]
    congr 1
    rw [← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega : 1 < Nat.log p n + 1)]
    simp [Ico_add_one_right_eq_Icc]
  have hk2_nonneg : 0 ≤ ∑ p ∈ primesLE n,
      (∑ k ∈ Icc 2 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ)) * Real.log p :=
    sum_nonneg fun p hp => mul_nonneg (sum_nonneg fun _ _ => by positivity)
      (Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le))
  have hk2_le : ∑ p ∈ primesLE n,
      (∑ k ∈ Icc 2 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ)) * Real.log p ≤ 8 * (n : ℝ) := by
    have hinner : ∀ p ∈ primesLE n,
        ∑ k ∈ Icc 2 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      have hpp : p.Prime := (mem_primesLE.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      calc ∑ k ∈ Icc 2 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ)
          ≤ ∑ k ∈ Icc 2 (Nat.log p n), (n : ℝ) / (p : ℝ) ^ k := by
            refine sum_le_sum fun k _ => ?_
            exact_mod_cast Nat.cast_div_le (m := n) (n := p ^ k)
        _ = (n : ℝ) * ∑ k ∈ Icc 2 (Nat.log p n), ((1 : ℝ) / p) ^ k := by
            rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [one_div_pow]; ring
        _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            gcongr; exact sum_geom_ge_two_le hp2 _
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    calc ∑ p ∈ primesLE n, (∑ k ∈ Icc 2 (Nat.log p n), ((n / p ^ k : ℕ) : ℝ)) * Real.log p
        ≤ ∑ p ∈ primesLE n, ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hinner p hp)
            (Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le))
      _ = (n : ℝ) * ∑ p ∈ primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      _ ≤ (n : ℝ) * 8 := by gcongr; exact sum_prime_log_div_p_mul_pred_le n
      _ = 8 * (n : ℝ) := mul_comm _ _
  have hfloor_diff :
      0 ≤ (n : ℝ) * (∑ p ∈ primesLE n, Real.log p / p) -
          ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ∧
      (n : ℝ) * (∑ p ∈ primesLE n, Real.log p / p) -
          ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log 4 * n := by
    rw [mul_sum, ← sum_sub_distrib]
    constructor
    · refine sum_nonneg fun p hp => ?_
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primesLE.mp hp).2.pos
      have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le)
      have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := by exact_mod_cast Nat.cast_div_le
      nlinarith [show (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p by ring]
    · calc ∑ p ∈ primesLE n, ((n : ℝ) * (Real.log p / p) - ((n / p : ℕ) : ℝ) * Real.log p)
          ≤ ∑ p ∈ primesLE n, Real.log p := by
            refine sum_le_sum fun p hp => ?_
            have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primesLE.mp hp).2.pos
            have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (mem_primesLE.mp hp).2.one_le)
            have hrem : (n : ℝ) / p - ((n / p : ℕ) : ℝ) ≤ 1 := by
              have hmod : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
              have hlt : n % p < p := Nat.mod_lt n (mem_primesLE.mp hp).2.pos
              have hcast : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + (n % p : ℕ) := by exact_mod_cast hmod
              have hlt' : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hlt
              rw [sub_le_iff_le_add, div_le_iff₀ hp0]
              nlinarith
            nlinarith [show (n : ℝ) * (Real.log p / p) - ((n / p : ℕ) : ℝ) * Real.log p =
              ((n : ℝ) / p - ((n / p : ℕ) : ℝ)) * Real.log p by ring]
        _ = θ n := (Chebyshev.theta_eq_sum_primesLE_log n).symm
        _ ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hfac := log_factorial_bounds hn1
  have hlog4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_lt_d9]
  have h1 : (n : ℝ) * (∑ p ∈ primesLE n, Real.log p / p - Real.log n) ≤ 2 * n := by
    nlinarith [hfac.2, hsplit, hk2_nonneg, hfloor_diff.2, hlog4]
  have h2 : -(9 * (n : ℝ)) ≤ (n : ℝ) * (∑ p ∈ primesLE n, Real.log p / p - Real.log n) := by
    nlinarith [hfac.1, hsplit, hk2_le, hfloor_diff.1]
  have h3 : ∑ p ∈ primesLE n, Real.log p / p - Real.log n ≤ 2 := by nlinarith
  have h4 : -9 ≤ ∑ p ∈ primesLE n, Real.log p / p - Real.log n := by nlinarith
  rw [abs_le]
  constructor <;> linarith [hlogx_diff.1, hlogx_diff.2]

/-- Mertens' second theorem: `|∑_{p ≤ x} 1/p - log(log x)| ≤ C` for all `x ≥ 2`. -/
theorem mertens_sum_inv_p :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C₀, hC₀pos, hM1⟩ := mertens_log_div_p
  refine ⟨2 * C₀ / Real.log 2 + |Real.log (Real.log 2)| + 2, by positivity, fun x hx => ?_⟩
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log n / n else 0
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hCsum : ∀ y : ℝ, 0 ≤ y → ∑ k ∈ Icc 0 ⌊y⌋₊, c k = ∑ p ∈ primesLE ⌊y⌋₊, Real.log p / p := by
    intro y _
    simp only [c, ← sum_filter]
    congr 1; ext p; simp [mem_primesLE]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t := fun t ht => by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
    exact (differentiableAt_const 1).div (Real.differentiableAt_log ht0) hlt0
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv f t = -(1 / (t * (Real.log t) ^ 2)) := fun t ht => by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
    have h : HasDerivAt f (-(1 / (t * (Real.log t) ^ 2))) t := by
      have h1 : HasDerivAt (fun s : ℝ => (Real.log s)⁻¹) (-(t⁻¹ / (Real.log t) ^ 2)) t :=
        ((Real.hasDerivAt_log ht0).inv hlt0).congr_deriv (by rw [neg_div])
      convert h1 using 1
      · ext s; simp [f]
      · field_simp
    exact h.deriv
  have hint_deriv : IntegrableOn (deriv f) (Set.Icc 2 x) volume := by
    have hcont : ContinuousOn (fun t : ℝ => -(1 / (t * (Real.log t) ^ 2))) (Set.Icc 2 x) := fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      exact ((continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero ht0 (pow_ne_zero 2 hlt0))).neg).continuousWithinAt
    exact (hcont.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (a := (2 : ℝ)) (b := x) (by norm_num) hx hdiff hint_deriv
  have hlhs : ∑ k ∈ Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊, f k * c k =
      ∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p - 1 / 2 := by
    have h2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [h2]
    have h1 : ∑ k ∈ Ioc 2 ⌊x⌋₊, f k * c k = ∑ p ∈ (Ioc 2 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hp
      · have hlog0 : Real.log k ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hp.one_lt))
        simp only [f, c, hp, ↓reduceIte]; field_simp
      · simp [c, hp]
    rw [h1]
    have hset : primesLE ⌊x⌋₊ = insert 2 ((Ioc 2 ⌊x⌋₊).filter Nat.Prime) := by
      ext p; simp only [mem_primesLE, mem_insert, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hle, hp⟩
        rcases eq_or_lt_of_le hp.two_le with rfl | hgt
        · left; rfl
        · right; exact ⟨⟨hgt, hle⟩, hp⟩
      · rintro (rfl | ⟨⟨_, hle⟩, hp⟩)
        · exact ⟨Nat.le_floor hx, Nat.prime_two⟩
        · exact ⟨hle, hp⟩
    rw [hset, sum_insert (by simp)]
    norm_num
  let S : ℝ → ℝ := fun t => ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  have hS_err : ∀ t, 2 ≤ t → |S t - Real.log t| ≤ C₀ := fun t ht => by
    change |∑ k ∈ Icc 0 ⌊t⌋₊, c k - Real.log t| ≤ C₀
    rw [hCsum t (by linarith)]; exact hM1 t ht
  have hint_main : ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv_ll : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun s => Real.log (Real.log s)) (1 / (t * Real.log t)) t := fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      exact ((Real.hasDerivAt_log hlt0).comp t (Real.hasDerivAt_log ht0)).congr_deriv
        (by rw [one_div, mul_inv, mul_comm])
    have hcont_ll : IntervalIntegrable (fun t => 1 / (t * Real.log t)) volume 2 x :=
      ContinuousOn.intervalIntegrable fun t ht => by
        rw [Set.uIcc_of_le hx] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
        exact (continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
          (mul_ne_zero ht0 hlt0)).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ll hcont_ll
  have hint_err : ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * (Real.log t) ^ 2)) =
      1 / Real.log 2 - 1 / Real.log x := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv_inv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun s : ℝ => -(1 / Real.log s)) (1 / (t * (Real.log t) ^ 2)) t := fun t ht => by
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      have h1 : HasDerivAt (fun s : ℝ => (Real.log s)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
        (Real.hasDerivAt_log ht0).inv hlt0
      have h2 : HasDerivAt (fun s : ℝ => -(Real.log s)⁻¹) (-(-t⁻¹ / (Real.log t) ^ 2)) t := h1.neg
      have hfn : (fun s : ℝ => -(1 / Real.log s)) = (fun s : ℝ => -(Real.log s)⁻¹) := by
        funext s; simp
      rw [hfn]
      convert h2 using 1
      field_simp
    have hcont_inv : IntervalIntegrable (fun t => 1 / (t * (Real.log t) ^ 2)) volume 2 x :=
      ContinuousOn.intervalIntegrable fun t ht => by
        rw [Set.uIcc_of_le hx] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
        exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
          (mul_ne_zero ht0 (pow_ne_zero 2 hlt0))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hcont_inv]
    ring
  have hint_S_int : IntegrableOn (fun t => deriv f t * S t) (Set.Ioc 2 x) volume :=
    (integrableOn_mul_sum_Icc c (by norm_num : (0 : ℝ) ≤ 2) hint_deriv).mono_set Set.Ioc_subset_Icc_self
  have hint_1_int : IntegrableOn (fun t => 1 / (t * Real.log t)) (Set.Ioc 2 x) volume := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.Icc 2 x) := fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      exact (continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
        (mul_ne_zero ht0 hlt0)).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_2_int : IntegrableOn (fun t => C₀ * (1 / (t * (Real.log t) ^ 2))) (Set.Ioc 2 x) volume := by
    have hcont : ContinuousOn (fun t : ℝ => C₀ * (1 / (t * (Real.log t) ^ 2))) (Set.Icc 2 x) := fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      exact (continuousAt_const.mul (continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero ht0 (pow_ne_zero 2 hlt0)))).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_diff_bound :
      |(-∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t) - (Real.log (Real.log x) - Real.log (Real.log 2))| ≤
      C₀ / Real.log 2 := by
    have hneg_int : IntegrableOn (fun t => -(deriv f t * S t)) (Set.Ioc 2 x) volume := hint_S_int.neg
    rw [← hint_main, ← integral_neg, ← integral_sub hneg_int hint_1_int]
    calc |∫ t in Set.Ioc (2 : ℝ) x, (-(deriv f t * S t) - 1 / (t * Real.log t))|
        ≤ ∫ t in Set.Ioc (2 : ℝ) x, |-(deriv f t * S t) - 1 / (t * Real.log t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (2 : ℝ) x, C₀ * (1 / (t * (Real.log t) ^ 2)) := by
          refine setIntegral_mono_on (hneg_int.sub hint_1_int).abs hint_2_int measurableSet_Ioc ?_
          intro t ht
          have ht2 : 2 ≤ t := le_of_lt ht.1
          have htx : t ≤ x := ht.2
          have hlt : 0 < Real.log t := Real.log_pos (by linarith)
          rw [hderiv t ⟨ht2, htx⟩]
          have heq : -(-(1 / (t * (Real.log t) ^ 2)) * S t) - 1 / (t * Real.log t) =
              (S t - Real.log t) * (1 / (t * (Real.log t) ^ 2)) := by
            field_simp
          have hden : 0 ≤ 1 / (t * (Real.log t) ^ 2) := by positivity
          rw [heq, abs_mul, abs_of_nonneg hden]
          exact mul_le_mul_of_nonneg_right (hS_err t ht2) hden
      _ = C₀ * (1 / Real.log 2 - 1 / Real.log x) := by rw [integral_const_mul, hint_err]
      _ ≤ C₀ / Real.log 2 := by
          have : 0 < Real.log x := Real.log_pos (by linarith)
          have : 0 ≤ C₀ * (1 / Real.log x) := by positivity
          linarith [show C₀ * (1 / Real.log 2) = C₀ / Real.log 2 by ring]
  have hS2 : S 2 = Real.log 2 / 2 := by
    change ∑ k ∈ Icc 0 ⌊(2 : ℝ)⌋₊, c k = Real.log 2 / 2
    rw [hCsum 2 (by norm_num)]
    have : primesLE ⌊(2 : ℝ)⌋₊ = {2} := by
      ext p; simp only [mem_primesLE, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; have : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
        have := h2.two_le; omega
      · rintro rfl; exact ⟨by norm_num, Nat.prime_two⟩
    rw [this, sum_singleton]; norm_num
  have hfx_le : |f x * S x - 1| ≤ C₀ / Real.log 2 := by
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have : f x * S x - 1 = (S x - Real.log x) / Real.log x := by simp only [f]; field_simp
    rw [this, abs_div, abs_of_pos hlx]
    exact (div_le_div_of_nonneg_right (hS_err x hx) hlx.le).trans
      (div_le_div_of_nonneg_left hC₀pos.le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx))
  have hf2 : f 2 * S 2 = 1 / 2 := by
    simp only [f, hS2]
    have : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  have habel' : ∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p - 1 / 2 =
      f x * S x - f 2 * S 2 - ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t := by
    rw [← hlhs]; exact habel
  have htotal : ∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x) =
      (f x * S x - 1) +
      ((-∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t) - (Real.log (Real.log x) - Real.log (Real.log 2))) +
      (1 - Real.log (Real.log 2)) := by
    linarith [habel', hf2]
  rw [htotal]
  have htri : |(f x * S x - 1) + ((-∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t) -
          (Real.log (Real.log x) - Real.log (Real.log 2))) + (1 - Real.log (Real.log 2))| ≤
      |f x * S x - 1| +
      |(-∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t) - (Real.log (Real.log x) - Real.log (Real.log 2))| +
      |1 - Real.log (Real.log 2)| := by
    have h1 := abs_add_le ((f x * S x - 1) + ((-∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t) -
          (Real.log (Real.log x) - Real.log (Real.log 2)))) (1 - Real.log (Real.log 2))
    have h2 := abs_add_le (f x * S x - 1) ((-∫ t in Set.Ioc (2 : ℝ) x, deriv f t * S t) -
          (Real.log (Real.log x) - Real.log (Real.log 2)))
    linarith
  have h1 := abs_sub (1 : ℝ) (Real.log (Real.log 2))
  rw [abs_one] at h1
  have h2C : C₀ / Real.log 2 + C₀ / Real.log 2 = 2 * C₀ / Real.log 2 := by ring
  linarith

/-- Mertens' third theorem: `∏_{p ≤ x} (1 - 1/p) ≍ 1 / log x` for `x ≥ 2`. -/
theorem mertens_prod_one_sub_inv_p :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, 2 ≤ x →
      c₁ / Real.log x ≤ ∏ p ∈ primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p) ∧
      ∏ p ∈ primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p) ≤ c₂ / Real.log x := by
  obtain ⟨C, hCpos, hM2⟩ := mertens_sum_inv_p
  refine ⟨Real.exp (-(C + 2)), Real.exp C, Real.exp_pos _, Real.exp_pos _, fun x hx => ?_⟩
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod_pos : 0 < ∏ p ∈ primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p) :=
    prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
      have : (1 : ℝ) / p ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
  have hlog_eq : Real.log (∏ p ∈ primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p)) =
      ∑ p ∈ primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / p) :=
    Real.log_prod fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
      have : (1 : ℝ) / p ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
  have hM := abs_le.mp (hM2 x hx)
  have hsq := sum_prime_inv_sq_le ⌊x⌋₊
  have hsum_lo : -(∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) - 2 ≤
      ∑ p ∈ primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / p) := by
    calc -(∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) - 2
        ≤ -(∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) - 2 * ∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          linarith
      _ = ∑ p ∈ primesLE ⌊x⌋₊, (-(1 / (p : ℝ)) - 2 * ((1 : ℝ) / p) ^ 2) := by
          rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / p) := by
          refine sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
          exact (log_one_sub_bounds (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)).1
  have hsum_hi : ∑ p ∈ primesLE ⌊x⌋₊, Real.log (1 - (1 : ℝ) / p) ≤
      -(∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    exact (log_one_sub_bounds (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)).2
  constructor
  · rw [← Real.exp_log hprod_pos, hlog_eq]
    have hexp_eq : Real.exp (-(C + 2)) / Real.log x = Real.exp (-(C + 2) - Real.log (Real.log x)) := by
      rw [Real.exp_sub, Real.exp_log hlx]
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by linarith [hM.2])
  · rw [← Real.exp_log hprod_pos, hlog_eq]
    have hexp_eq : Real.exp C / Real.log x = Real.exp (C - Real.log (Real.log x)) := by
      rw [Real.exp_sub, Real.exp_log hlx]
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by linarith [hM.1])

/-! ### Part 3: Prime-Divisor Reciprocal Bounds -/

lemma two_pow_card_primeFactors_le {q : ℕ} (hq : 1 ≤ q) :
    2 ^ q.primeFactors.card ≤ q := by
  have hprod : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
  have hle : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq hprod
  calc 2 ^ q.primeFactors.card
      = ∏ _p ∈ q.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p :=
        prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ q := hle

lemma sum_inv_p_primeFactors_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 3 ≤ x) (hqx : (q : ℝ) ≤ x) :
    ∑ p ∈ q.primeFactors, (1 : ℝ) / p ≤
      ∑ p ∈ primesLE ⌊Real.log x + 2⌋₊, (1 : ℝ) / p + 2 := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsplit : ∑ p ∈ q.primeFactors, (1 : ℝ) / p =
      ∑ p ∈ q.primeFactors.filter (fun p : ℕ => p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p +
      ∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p := by
    rw [sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h1 : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p ≤
      ∑ p ∈ primesLE ⌊Real.log x + 2⌋₊, (1 : ℝ) / p := by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
    rw [mem_filter] at hp
    exact mem_primesLE.mpr ⟨hp.2, (Nat.mem_primeFactors.mp hp.1).1⟩
  have h2 : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p ≤ 2 := by
    have hcard : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log x := by
      have hpow : ((2 : ℝ) ^ q.primeFactors.card) ≤ x := by
        calc ((2 : ℝ) ^ q.primeFactors.card) = ((2 ^ q.primeFactors.card : ℕ) : ℝ) := by norm_cast
          _ ≤ (q : ℝ) := by exact_mod_cast two_pow_card_primeFactors_le hq
          _ ≤ x := hqx
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcf : ((q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊)).card : ℝ) ≤
        (q.primeFactors.card : ℝ) := by exact_mod_cast card_filter_le _ _
    calc ∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p
        ≤ ∑ _p ∈ q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / (Real.log x + 2) := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          have hgt : Real.log x + 2 < (p : ℝ) :=
            (Nat.lt_floor_add_one (Real.log x + 2)).trans_le (by exact_mod_cast Nat.lt_of_not_le hp.2)
          exact one_div_le_one_div_of_le (by linarith) hgt.le
      _ = ((q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊)).card : ℝ) / (Real.log x + 2) := by
          simp [div_eq_mul_inv]
      _ ≤ (q.primeFactors.card : ℝ) / (Real.log x + 2) := div_le_div_of_nonneg_right hcf (by linarith)
      _ ≤ (Real.log x / Real.log 2) / (Real.log x + 2) := by
          gcongr; rwa [le_div_iff₀ (by linarith)]
      _ ≤ 2 := by
          rw [div_le_iff₀ (by linarith), div_le_iff₀ (by linarith)]
          nlinarith
  linarith

lemma sum_inv_p_primeFactors_gt_le {q : ℕ} (hq : 1 ≤ q) {x Z : ℝ} (hx : 3 ≤ x)
    (hqx : (q : ℝ) ≤ x) :
    ∑ p ∈ q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p ≤
      ∑ p ∈ (primesLE ⌊Real.log x + 2⌋₊).filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p + 2 := by
  have hsplit : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p =
      ∑ p ∈ (q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))).filter (fun p : ℕ => p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p +
      ∑ p ∈ (q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))).filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p := by
    rw [sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h1 : ∑ p ∈ (q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))).filter (fun p : ℕ => p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p ≤
      ∑ p ∈ (primesLE ⌊Real.log x + 2⌋₊).filter (fun p : ℕ => Z < (p : ℝ)), (1 : ℝ) / p := by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
    simp only [mem_filter, mem_primesLE] at hp ⊢
    exact ⟨⟨hp.2, (Nat.mem_primeFactors.mp hp.1.1).1⟩, hp.1.2⟩
  have h2 : ∑ p ∈ (q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))).filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p ≤ 2 := by
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hcard : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log x := by
      have hpow : ((2 : ℝ) ^ q.primeFactors.card) ≤ x := by
        calc ((2 : ℝ) ^ q.primeFactors.card) = ((2 ^ q.primeFactors.card : ℕ) : ℝ) := by norm_cast
          _ ≤ (q : ℝ) := by exact_mod_cast two_pow_card_primeFactors_le hq
          _ ≤ x := hqx
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsub : (q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))).filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊) ⊆
        q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊) := by
      intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩
    have hcf : ((q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊)).card : ℝ) ≤
        (q.primeFactors.card : ℝ) := by exact_mod_cast card_filter_le _ _
    calc ∑ p ∈ (q.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))).filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p
        ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / p :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ _p ∈ q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊), (1 : ℝ) / (Real.log x + 2) := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          have hgt : Real.log x + 2 < (p : ℝ) :=
            (Nat.lt_floor_add_one (Real.log x + 2)).trans_le (by exact_mod_cast Nat.lt_of_not_le hp.2)
          exact one_div_le_one_div_of_le (by linarith) hgt.le
      _ = ((q.primeFactors.filter (fun p : ℕ => ¬ p ≤ ⌊Real.log x + 2⌋₊)).card : ℝ) / (Real.log x + 2) := by
          simp [div_eq_mul_inv]
      _ ≤ (q.primeFactors.card : ℝ) / (Real.log x + 2) := div_le_div_of_nonneg_right hcf (by linarith)
      _ ≤ (Real.log x / Real.log 2) / (Real.log x + 2) := by gcongr; rwa [le_div_iff₀ (by linarith)]
      _ ≤ 2 := by
          rw [div_le_iff₀ (by linarith), div_le_iff₀ (by linarith)]
          nlinarith
  linarith

/-! ### Part 4: Multiplicative Function Bounds (`lem:mult-fnc-bound`) -/

/-- A nonnegative multiplicative function whose values on prime powers are uniformly bounded by `B`. -/
structure IsBoundedMult (f : ℕ → ℝ) (B : ℝ) : Prop where
  map_zero : f 0 = 0
  map_one : f 1 = 1
  map_mul_coprime : ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b
  nonneg : ∀ n : ℕ, 0 ≤ f n
  prime_pow_le : ∀ p a : ℕ, p.Prime → 1 ≤ a → f (p ^ a) ≤ B

lemma IsBoundedMult.eq_prod_primeFactors {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B)
    {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [hf.map_one]
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      set k := n.factorization p
      set m := n / p ^ k
      have hkpos : 1 ≤ k := (hp.dvd_iff_one_le_factorization hn).mp hpdvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_ne : m ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn hmul.symm
      have hp_not_dvd_m : ¬ p ∣ m := by
        intro hpm
        have : p ^ (k + 1) ∣ n := by rw [← hmul, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
        have hle := (hp.pow_dvd_iff_le_factorization hn).mp this
        omega
      have hcop : (p ^ k).Coprime m := Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m)
      have hm_lt : m < n := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt (Nat.pos_of_ne_zero hm_ne)
          _ = n := hmul
      rw [← hmul, hf.map_mul_coprime _ _ hcop, ih m hm_lt hm_ne]
      have hpf : (p ^ k * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm_ne,
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := fun h => hp_not_dvd_m (Nat.mem_primeFactors.mp h).2.1
      rw [hpf, prod_insert hp_not_mem]
      congr 1
      · congr 1; rw [hmul]
      · refine prod_congr rfl fun q hq => ?_
        have hqne : q ≠ p := fun h => hp_not_mem (h ▸ hq)
        rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm_ne, Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
            Finsupp.single_eq_of_ne hqne, smul_zero, zero_add]

/-- Upper bound for `∑_{n ≤ x} f(n)/n`: `≤ exp(2 B) * exp(∑_{p ≤ x} f(p)/p)`. -/
theorem mult_sum_div_le {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B) (hB : 0 ≤ B)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, f n / n ≤ Real.exp (2 * B) * Real.exp (∑ p ∈ primesLE ⌊x⌋₊, f p / p) := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hfactor : ∑ n ∈ Icc 1 N, f n / n ≤
      ∏ p ∈ primesLE N, (1 + ∑ a ∈ Icc 1 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a)) := by
    let g : ℕ → ℕ → ℝ := fun p a => if a = 0 then 1 else f (p ^ a) / ((p : ℝ) ^ a)
    have hprod_eq : ∏ p ∈ primesLE N, (1 + ∑ a ∈ Icc 1 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a)) =
        ∏ p ∈ primesLE N, ∑ a ∈ range (Nat.log p N + 1), g p a := by
      refine prod_congr rfl fun p _ => ?_
      rw [sum_range_succ']
      simp only [g, ↓reduceIte, Nat.succ_ne_zero, add_comm]
      congr 1
      refine sum_nbij (· - 1)
        (fun a ha => by rw [mem_Icc] at ha; rw [mem_range]; omega)
        (fun a ha b hb h => by rw [mem_coe, mem_Icc] at ha hb; dsimp at h; omega)
        (fun b hb => by
          rw [mem_coe, mem_range] at hb
          exact ⟨b + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp⟩)
        (fun a ha => by rw [mem_Icc] at ha; rw [show a - 1 + 1 = a by omega])
    rw [hprod_eq, Finset.prod_sum]
    let facVec : ℕ → (p : ℕ) → p ∈ primesLE N → ℕ := fun n p _ => n.factorization p
    have hfv_mem : ∀ n ∈ Icc 1 N, facVec n ∈ (primesLE N).pi (fun p => range (Nat.log p N + 1)) := by
      intro n hn
      rw [Finset.mem_pi]
      intro p hp
      rw [mem_Icc] at hn
      rw [mem_range]
      have hpp := (mem_primesLE.mp hp).2
      have hpow : p ^ n.factorization p ≤ N :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)).trans hn.2
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hpp.one_lt hpow)
    have hfv_inj : Set.InjOn facVec ↑(Icc 1 N) := by
      intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      refine Nat.eq_of_factorization_eq ha0 hb0 fun p => ?_
      by_cases hp : p.Prime
      · by_cases hle : p ≤ N
        · have hpm : p ∈ primesLE N := mem_primesLE.mpr ⟨hle, hp⟩
          exact congrFun (congrFun hab p) hpm
        · have ha_nd : ¬ p ∣ a := fun hd => hle ((Nat.le_of_dvd (by omega) hd).trans ha.2)
          have hb_nd : ¬ p ∣ b := fun hd => hle ((Nat.le_of_dvd (by omega) hd).trans hb.2)
          rw [Nat.factorization_eq_zero_of_not_dvd ha_nd, Nat.factorization_eq_zero_of_not_dvd hb_nd]
      · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]
    have hterm : ∀ n ∈ Icc 1 N,
        f n / n = ∏ p ∈ (primesLE N).attach, g p.1 (facVec n p.1 p.2) := by
      intro n hn
      rw [mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      rw [hf.eq_prod_primeFactors hn0]
      have hnd : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
        exact_mod_cast (Nat.prod_factorization_pow_eq_self hn0).symm
      rw [hnd, ← prod_div_distrib]
      have hsub : n.primeFactors ⊆ primesLE N := fun p hp =>
        mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1).trans hn.2,
          (Nat.mem_primeFactors.mp hp).1⟩
      symm
      calc ∏ p ∈ (primesLE N).attach, g p.1 (facVec n p.1 p.2)
          = ∏ p ∈ primesLE N, g p (n.factorization p) := prod_attach (primesLE N) (fun p => g p (n.factorization p))
        _ = ∏ p ∈ n.primeFactors, g p (n.factorization p) := by
            symm
            refine prod_subset hsub fun p _ hp_not => ?_
            have h0 : n.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp_not)
            simp [g, h0]
        _ = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
            refine prod_congr rfl fun p hp => ?_
            have hne : n.factorization p ≠ 0 :=
              Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
            simp [g, hne]
    calc ∑ n ∈ Icc 1 N, f n / n
        = ∑ n ∈ Icc 1 N, ∏ p ∈ (primesLE N).attach, g p.1 (facVec n p.1 p.2) :=
          sum_congr rfl fun n hn => hterm n hn
      _ = ∑ y ∈ (Icc 1 N).image facVec, ∏ p ∈ (primesLE N).attach, g p.1 (y p.1 p.2) :=
          (sum_image (f := fun y => ∏ p ∈ (primesLE N).attach, g p.1 (y p.1 p.2)) hfv_inj).symm
      _ ≤ ∑ y ∈ (primesLE N).pi (fun p => range (Nat.log p N + 1)),
            ∏ p ∈ (primesLE N).attach, g p.1 (y p.1 p.2) := by
          refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => prod_nonneg fun p _ => ?_)
          · obtain ⟨n, hn, rfl⟩ := mem_image.mp hy; exact hfv_mem n hn
          · dsimp [g]; split_ifs
            · norm_num
            · exact div_nonneg (hf.nonneg _) (by positivity)
  calc ∑ n ∈ Icc 1 N, f n / n
      ≤ ∏ p ∈ primesLE N, (1 + ∑ a ∈ Icc 1 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a)) := hfactor
    _ ≤ ∏ p ∈ primesLE N, Real.exp (f p / p + 2 * B / ((p : ℝ) ^ 2)) := by
        refine prod_le_prod (fun p _ => by
          have : 0 ≤ ∑ a ∈ Icc 1 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a) :=
            sum_nonneg fun _ _ => div_nonneg (hf.nonneg _) (by positivity)
          linarith) (fun p hp => ?_)
        have hpp : p.Prime := (mem_primesLE.mp hp).2
        have hple : p ≤ N := (mem_primesLE.mp hp).1
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hlog1 : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hple)
        have hsum_le : ∑ a ∈ Icc 1 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a) ≤
            f p / p + 2 * B / ((p : ℝ) ^ 2) := by
          rw [← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega : 1 < Nat.log p N + 1)]
          simp only [pow_one, Ico_add_one_right_eq_Icc]
          gcongr
          calc ∑ a ∈ Icc 2 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a)
              ≤ ∑ a ∈ Icc 2 (Nat.log p N), B * ((1 : ℝ) / p) ^ a := by
                refine sum_le_sum fun a ha => ?_
                rw [one_div_pow, mul_one_div]
                exact div_le_div_of_nonneg_right (hf.prime_pow_le p a hpp (by
                  have := (mem_Icc.mp ha).1; omega)) (by positivity)
            _ = B * ∑ a ∈ Icc 2 (Nat.log p N), ((1 : ℝ) / p) ^ a := (mul_sum _ _ _).symm
            _ ≤ B * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_left (sum_geom_ge_two_le hp2 _) hB
            _ ≤ 2 * B / ((p : ℝ) ^ 2) := by
                have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                have hsq : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
                have := mul_le_mul_of_nonneg_left hsq hB
                linarith
        calc 1 + ∑ a ∈ Icc 1 (Nat.log p N), f (p ^ a) / ((p : ℝ) ^ a)
            ≤ (f p / p + 2 * B / ((p : ℝ) ^ 2)) + 1 := by linarith
          _ ≤ Real.exp (f p / p + 2 * B / ((p : ℝ) ^ 2)) := Real.add_one_le_exp _
    _ = Real.exp (∑ p ∈ primesLE N, (f p / p + 2 * B / ((p : ℝ) ^ 2))) := (Real.exp_sum _ _).symm
    _ = Real.exp (∑ p ∈ primesLE N, 2 * B / ((p : ℝ) ^ 2)) *
        Real.exp (∑ p ∈ primesLE N, f p / p) := by
        rw [sum_add_distrib, Real.exp_add, mul_comm]
    _ ≤ Real.exp (2 * B) * Real.exp (∑ p ∈ primesLE N, f p / p) := by
        gcongr
        calc ∑ p ∈ primesLE N, 2 * B / ((p : ℝ) ^ 2)
            = 2 * B * ∑ p ∈ primesLE N, (1 : ℝ) / ((p : ℝ) ^ 2) := by
              rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
          _ ≤ 2 * B * 1 := by gcongr; exact sum_prime_inv_sq_le N
          _ = 2 * B := mul_one _

/-- Halberstam–Richert upper bound (`lem:mult-fnc-bound`, part 1). -/
theorem mult_sum_le {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B) (hB : 1 ≤ B)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, f n ≤
      (2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B) *
        (x / Real.log x) * Real.exp (∑ p ∈ primesLE ⌊x⌋₊, f p / p) := by
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_sum : ∑ n ∈ Icc 1 N, f n * Real.log n ≤
      B * (Real.log 4 + 4) * x * ∑ m ∈ Icc 1 N, f m / m := by
    have hlog_eq : ∀ n ∈ Icc 1 N,
        f n * Real.log n =
          ∑ p ∈ n.primeFactors,
            f (p ^ n.factorization p) * (n.factorization p * Real.log p) * f (n / p ^ n.factorization p) := by
      intro n hn
      have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
      have hlogn : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
        have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
          exact_mod_cast (Nat.prod_factorization_pow_eq_self hn0).symm
        rw [hprod, Real.log_prod (fun p hp => by
          have hp' : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
          exact pow_ne_zero _ hp'.ne')]
        simp_rw [Real.log_pow]
      rw [hlogn, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have hpp := (Nat.mem_primeFactors.mp hp).1
      set k := n.factorization p
      set m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hp_not_dvd : ¬ p ∣ m := by
        intro hpm
        have : p ^ (k + 1) ∣ n := by rw [← hmul, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
        have := (hpp.pow_dvd_iff_le_factorization hn0).mp this
        omega
      have hcop : (p ^ k).Coprime m := Nat.Coprime.pow_left k (hpp.coprime_iff_not_dvd.mpr hp_not_dvd)
      have hfn : f n = f (p ^ k) * f m := by rw [← hmul, hf.map_mul_coprime _ _ hcop]
      rw [hfn]; ring
    rw [sum_congr rfl hlog_eq]
    have hreidx : ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors,
          f (p ^ n.factorization p) * (n.factorization p * Real.log p) * f (n / p ^ n.factorization p) ≤
        ∑ m ∈ Icc 1 N, f m * ∑ q ∈ Icc 1 (N / m),
          (if IsPrimePow q then B * Real.log q else 0) := by
      rw [sum_sigma']
      let F : (Σ _ : ℕ, ℕ) → ℝ := fun t => f t.1 * (if IsPrimePow t.2 then B * Real.log (t.2 : ℝ) else 0)
      let ι : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun s => ⟨s.1 / s.2 ^ s.1.factorization s.2, s.2 ^ s.1.factorization s.2⟩
      have hsub : ∀ s ∈ (Icc 1 N).sigma (fun n => n.primeFactors),
          f (s.2 ^ s.1.factorization s.2) * (s.1.factorization s.2 * Real.log s.2) *
            f (s.1 / s.2 ^ s.1.factorization s.2) ≤ F (ι s) := by
        intro ⟨n, p⟩ hs
        simp only [mem_sigma, mem_Icc, Nat.mem_primeFactors] at hs
        have hpp := hs.2.1
        have hk1 : 1 ≤ n.factorization p :=
          (hpp.dvd_iff_one_le_factorization hs.2.2.2).mp hs.2.2.1
        have hqpp : IsPrimePow (p ^ n.factorization p) := hpp.isPrimePow.pow (by omega)
        dsimp only [F, ι]
        rw [if_pos hqpp, Nat.cast_pow, Real.log_pow]
        have hle := hf.prime_pow_le p (n.factorization p) hpp hk1
        have hnonneg1 : 0 ≤ (n.factorization p : ℝ) * Real.log p :=
          mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpp.one_le))
        have hnonneg2 : 0 ≤ f (n / p ^ n.factorization p) := hf.nonneg _
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hnonneg1) hnonneg2
        linarith
      refine (sum_le_sum hsub).trans ?_
      have hι_mem : ∀ s ∈ (Icc 1 N).sigma (fun n => n.primeFactors),
          ι s ∈ (Icc 1 N).sigma (fun m => Icc 1 (N / m)) := by
        intro ⟨n, p⟩ hs
        simp only [mem_sigma, mem_Icc, Nat.mem_primeFactors, ι] at hs ⊢
        have hpp := hs.2.1
        have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
        have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n := Nat.mul_div_cancel' hdvd
        have hmpos : 1 ≤ n / p ^ n.factorization p := by
          by_contra h0; push Not at h0
          have hzero : n / p ^ n.factorization p = 0 := Nat.lt_one_iff.mp h0
          rw [hzero, mul_zero] at hmul; omega
        have hqpos : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpp.pos
        refine ⟨⟨hmpos, Nat.div_le_self n _ |>.trans hs.1.2⟩, hqpos, ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega), hmul]; exact hs.1.2
      have hι_inj : Set.InjOn ι ↑((Icc 1 N).sigma (fun n => n.primeFactors)) := by
        intro ⟨n₁, p₁⟩ h₁ ⟨n₂, p₂⟩ h₂ heq
        simp only [mem_coe, mem_sigma, mem_Icc, Nat.mem_primeFactors] at h₁ h₂
        simp only [ι, Sigma.mk.inj_iff, heq_eq_eq] at heq
        have hn_eq : n₁ = n₂ := by
          have hm1 : p₁ ^ n₁.factorization p₁ * (n₁ / p₁ ^ n₁.factorization p₁) = n₁ :=
            Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ p₁)
          have hm2 : p₂ ^ n₂.factorization p₂ * (n₂ / p₂ ^ n₂.factorization p₂) = n₂ :=
            Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ p₂)
          rw [← hm1, ← hm2, heq.1, heq.2]
        subst hn_eq
        have hk1 : 1 ≤ n₁.factorization p₁ := (h₁.2.1.dvd_iff_one_le_factorization h₁.2.2.2).mp h₁.2.2.1
        have hp_dvd : p₁ ∣ p₂ ^ n₁.factorization p₂ := by
          rw [← heq.2]; exact dvd_pow_self p₁ (by omega)
        have hp_eq : p₁ = p₂ :=
          (Nat.prime_dvd_prime_iff_eq h₁.2.1 h₂.2.1).mp (h₁.2.1.dvd_of_dvd_pow hp_dvd)
        subst hp_eq; rfl
      calc ∑ s ∈ (Icc 1 N).sigma (fun n => n.primeFactors), F (ι s)
          = ∑ t ∈ ((Icc 1 N).sigma (fun n => n.primeFactors)).image ι, F t :=
            (sum_image (f := F) hι_inj).symm
        _ ≤ ∑ t ∈ (Icc 1 N).sigma (fun m => Icc 1 (N / m)), F t := by
            refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => ?_)
            · obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact hι_mem s hs
            · refine mul_nonneg (hf.nonneg _) ?_
              split_ifs
              · exact mul_nonneg (by linarith) (Real.log_natCast_nonneg _)
              · rfl
        _ = ∑ m ∈ Icc 1 N, ∑ q ∈ Icc 1 (N / m),
              f m * (if IsPrimePow q then B * Real.log q else 0) := by rw [sum_sigma']
        _ = ∑ m ∈ Icc 1 N, f m * ∑ q ∈ Icc 1 (N / m),
              (if IsPrimePow q then B * Real.log q else 0) := by
            refine sum_congr rfl fun m _ => (mul_sum _ _ _).symm
    refine hreidx.trans ?_
    have hpp_sum : ∀ M : ℕ, ∑ q ∈ Icc 1 M, (if IsPrimePow q then Real.log q else 0) ≤
        (Real.log 4 + 4) * (M : ℝ) := by
      intro M
      rcases eq_or_ne M 0 with rfl | hM0
      · simp
      rcases eq_or_ne M 1 with rfl | hM1
      · simp; positivity
      have hM2 : 2 ≤ M := by omega
      have hMpos : (0 : ℝ) < M := by positivity
      have hsplit_q : ∑ q ∈ Icc 1 M, (if IsPrimePow q then Real.log q else 0) =
          ∑ q ∈ (Icc 1 M).filter Nat.Prime, Real.log q +
          ∑ q ∈ (Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime), Real.log q := by
        rw [← sum_filter]
        have hdisj : Disjoint ((Icc 1 M).filter Nat.Prime)
            ((Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime)) := by
          rw [Finset.disjoint_filter]; intro q _ hp ⟨_, hnp⟩; exact hnp hp
        rw [← sum_union hdisj]
        congr 1; ext q
        simp only [mem_filter, mem_union]
        constructor
        · intro ⟨hq, hpp⟩
          by_cases hp : q.Prime
          · exact Or.inl ⟨hq, hp⟩
          · exact Or.inr ⟨hq, hpp, hp⟩
        · rintro (⟨hq, hp⟩ | ⟨hq, hpp, _⟩)
          · exact ⟨hq, hp.isPrimePow⟩
          · exact ⟨hq, hpp⟩
      rw [hsplit_q]
      have hprimes_le : ∑ q ∈ (Icc 1 M).filter Nat.Prime, Real.log q ≤ Real.log 4 * (M : ℝ) := by
        have heq : (Icc 1 M).filter Nat.Prime = primesLE M := by
          ext p; simp only [mem_filter, mem_Icc, mem_primesLE]
          exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨hp.one_le, hle⟩, hp⟩⟩
        rw [heq, ← Chebyshev.theta_eq_sum_primesLE_log]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
      have hproper_le : ∑ q ∈ (Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime), Real.log q ≤
          4 * (M : ℝ) := by
        have hcard_le : ((Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime)).card ≤
            Nat.sqrt M * Nat.log 2 M := by
          let S := (Icc 1 (Nat.sqrt M)) ×ˢ (Icc 2 (Nat.log 2 M))
          have hsub : (Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime) ⊆
              S.image (fun pa => pa.1 ^ pa.2) := by
            intro q hq
            simp only [mem_filter, mem_Icc] at hq
            obtain ⟨p, a, hp_prime, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq.2.1
            have ha2 : 2 ≤ a := by
              by_contra hlt
              have ha1 : a = 1 := by omega
              rw [ha1, pow_one] at hq
              exact hq.2.2 hp_prime
            have hp_sq : p ^ 2 ≤ M := (Nat.pow_le_pow_right hp_prime.pos ha2).trans hq.1.2
            have hp_le : p ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
            have ha_le : a ≤ Nat.log 2 M :=
              Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp_prime.two_le a).trans hq.1.2)
            exact mem_image.mpr ⟨(p, a), mem_product.mpr ⟨mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩,
              mem_Icc.mpr ⟨ha2, ha_le⟩⟩, rfl⟩
          calc ((Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime)).card
              ≤ (S.image (fun pa => pa.1 ^ pa.2)).card := card_le_card hsub
            _ ≤ S.card := card_image_le
            _ = Nat.sqrt M * (Nat.log 2 M - 1) := by simp [S]
            _ ≤ Nat.sqrt M * Nat.log 2 M := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hlogM_le : Real.log M ≤ (4 / Real.exp 1) * (M : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 : Real.log ((M : ℝ) ^ ((1 : ℝ) / 4) / Real.exp 1) ≤
              (M : ℝ) ^ ((1 : ℝ) / 4) / Real.exp 1 - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
              Real.log_rpow hMpos] at h1
          have h2 : Real.log M ≤ 4 * ((M : ℝ) ^ ((1 : ℝ) / 4) / Real.exp 1) := by linarith
          linarith [show 4 * ((M : ℝ) ^ ((1 : ℝ) / 4) / Real.exp 1) =
            (4 / Real.exp 1) * (M : ℝ) ^ ((1 : ℝ) / 4) by ring]
        have hlog2_lo : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hexp1_lo : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hnatlog : ((Nat.log 2 M : ℕ) : ℝ) ≤ Real.log M / Real.log 2 := by
          rw [le_div_iff₀ (by linarith)]
          have hpow : ((2 : ℝ) ^ Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hM0
          have := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at this
        have hsqrtM : ((Nat.sqrt M : ℕ) : ℝ) ≤ Real.sqrt M := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast Nat.sqrt_le M
        have hsq_rpow : ((M : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, Real.sqrt_eq_rpow]; norm_num
        calc ∑ q ∈ (Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime), Real.log q
            ≤ ∑ _q ∈ (Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime), Real.log M :=
              sum_le_sum fun q hq => Real.log_le_log (by
                have : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1; positivity)
                (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2)
          _ = (((Icc 1 M).filter (fun q : ℕ => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) * Real.log M := by simp
          _ ≤ ((Nat.sqrt M * Nat.log 2 M : ℕ) : ℝ) * Real.log M := by gcongr
          _ = ((Nat.sqrt M : ℕ) : ℝ) * ((Nat.log 2 M : ℕ) : ℝ) * Real.log M := by push_cast; ring
          _ ≤ Real.sqrt M * (Real.log M / Real.log 2) * Real.log M := by gcongr
          _ = Real.sqrt M * ((Real.log M) ^ 2 / Real.log 2) := by ring
          _ ≤ Real.sqrt M * (((4 / Real.exp 1) * (M : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / 0.69) := by gcongr
          _ = ((4 / Real.exp 1) ^ 2 / 0.69) * (Real.sqrt M * ((M : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) := by ring
          _ = ((4 / Real.exp 1) ^ 2 / 0.69) * (M : ℝ) := by
              rw [hsq_rpow, Real.mul_self_sqrt hMpos.le]
          _ ≤ 4 * (M : ℝ) := by
              gcongr
              have h4e : 4 / Real.exp 1 ≤ 4 / 2.71 := by gcongr
              have h4e_nn : 0 ≤ 4 / Real.exp 1 := by positivity
              have hsq4 : (4 / Real.exp 1) ^ 2 ≤ (4 / 2.71) ^ 2 := by nlinarith
              have hdiv4 : (4 / Real.exp 1) ^ 2 / 0.69 ≤ (4 / (2.71 : ℝ)) ^ 2 / 0.69 :=
                div_le_div_of_nonneg_right hsq4 (by norm_num)
              linarith [show (4 / (2.71 : ℝ)) ^ 2 / 0.69 ≤ 4 by norm_num]
      linarith
    calc ∑ m ∈ Icc 1 N, f m * ∑ q ∈ Icc 1 (N / m), (if IsPrimePow q then B * Real.log q else 0)
        = ∑ m ∈ Icc 1 N, f m * (B * ∑ q ∈ Icc 1 (N / m), (if IsPrimePow q then Real.log q else 0)) := by
          refine sum_congr rfl fun m _ => ?_
          congr 1; rw [mul_sum]; refine sum_congr rfl fun q _ => by split_ifs <;> ring
      _ ≤ ∑ m ∈ Icc 1 N, f m * (B * ((Real.log 4 + 4) * ((N / m : ℕ) : ℝ))) := by
          refine sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpp_sum (N / m)) (by linarith)) (hf.nonneg m)
      _ ≤ ∑ m ∈ Icc 1 N, f m * (B * ((Real.log 4 + 4) * (x / m))) := by
          refine sum_le_sum fun m hm => ?_
          have hmpos : (0 : ℝ) < m := by have := (mem_Icc.mp hm).1; positivity
          have hdiv : ((N / m : ℕ) : ℝ) ≤ x / m :=
            (show ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m by exact_mod_cast Nat.cast_div_le).trans
              (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hmpos.le)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by linarith))
            (hf.nonneg m)
      _ = B * (Real.log 4 + 4) * x * ∑ m ∈ Icc 1 N, f m / m := by
          rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
  have hsplit_n : ∑ n ∈ Icc 1 N, f n =
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), f n +
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), f n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), f n ≤
      (2 * x / Real.log x) * ∑ m ∈ Icc 1 N, f m / m := by
    have hsqrt_le : Real.sqrt x ≤ 2 * x / Real.log x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))).trans (by linarith)
      rw [Real.log_sqrt (by linarith)] at h1
      rw [le_div_iff₀ hlx]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg x]
    calc ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), f n
        ≤ ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), Real.sqrt x * (f n / n) := by
          refine sum_le_sum fun n hn => ?_
          rw [mem_filter, mem_Icc] at hn
          have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have : f n = (n : ℝ) * (f n / n) := by field_simp
          conv_lhs => rw [this]
          exact mul_le_mul_of_nonneg_right hn.2 (div_nonneg (hf.nonneg n) hnpos.le)
      _ = Real.sqrt x * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt x), f n / n :=
          (mul_sum _ _ _).symm
      _ ≤ (2 * x / Real.log x) * ∑ m ∈ Icc 1 N, f m / m := by
          refine mul_le_mul hsqrt_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => div_nonneg (hf.nonneg _) (by positivity))
            (sum_nonneg fun _ _ => div_nonneg (hf.nonneg _) (by positivity)) (by positivity)
  have hlarge : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), f n ≤
      (2 * B * (Real.log 4 + 4) * x / Real.log x) * ∑ m ∈ Icc 1 N, f m / m := by
    have h1 : (Real.log x / 2) * ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), f n ≤
        ∑ n ∈ Icc 1 N, f n * Real.log n := by
      rw [mul_sum]
      calc ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), (Real.log x / 2) * f n
          ≤ ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), f n * Real.log n := by
            refine sum_le_sum fun n hn => ?_
            rw [mem_filter] at hn
            have hgt : Real.sqrt x < (n : ℝ) := not_le.mp hn.2
            have hlog_ge : Real.log x / 2 ≤ Real.log n := by
              rw [← Real.log_sqrt (by linarith)]
              exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hgt.le
            nlinarith [hf.nonneg n]
        _ ≤ ∑ n ∈ Icc 1 N, f n * Real.log n :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ =>
              mul_nonneg (hf.nonneg n) (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hn).1))
    have h2 := h1.trans hlog_sum
    have h3 : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), f n ≤
        (2 / Real.log x) * (B * (Real.log 4 + 4) * x * ∑ m ∈ Icc 1 N, f m / m) := by
      have hlx2 : 0 < Real.log x / 2 := by linarith
      rw [show (2 / Real.log x) * (B * (Real.log 4 + 4) * x * ∑ m ∈ Icc 1 N, f m / m) =
        (B * (Real.log 4 + 4) * x * ∑ m ∈ Icc 1 N, f m / m) / (Real.log x / 2) by field_simp]
      rwa [le_div_iff₀' hlx2]
    calc ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt x), f n
        ≤ (2 / Real.log x) * (B * (Real.log 4 + 4) * x * ∑ m ∈ Icc 1 N, f m / m) := h3
      _ = (2 * B * (Real.log 4 + 4) * x / Real.log x) * ∑ m ∈ Icc 1 N, f m / m := by ring
  have hdiv_bound := mult_sum_div_le hf (by linarith) hx
  calc ∑ n ∈ Icc 1 N, f n
      ≤ ((2 * B * (Real.log 4 + 4) + 2) * (x / Real.log x)) * ∑ m ∈ Icc 1 N, f m / m := by
        rw [hsplit_n]; linarith [show (2 * x / Real.log x) * ∑ m ∈ Icc 1 N, f m / m +
          (2 * B * (Real.log 4 + 4) * x / Real.log x) * ∑ m ∈ Icc 1 N, f m / m =
          ((2 * B * (Real.log 4 + 4) + 2) * (x / Real.log x)) * ∑ m ∈ Icc 1 N, f m / m by ring]
    _ ≤ ((2 * B * (Real.log 4 + 4) + 2) * (x / Real.log x)) *
          (Real.exp (2 * B) * Real.exp (∑ p ∈ primesLE N, f p / p)) :=
        mul_le_mul_of_nonneg_left hdiv_bound (by positivity)
    _ = (2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B) *
          (x / Real.log x) * Real.exp (∑ p ∈ primesLE N, f p / p) := by ring

/-- Variant of `mult_sum_le` using `exp(∑_{p ≤ x} (f(p) - 1)/p)` via Mertens' second theorem. -/
theorem mult_sum_le_exp_sub (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > 0, ∀ f : ℕ → ℝ, IsBoundedMult f B → ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, f n ≤
        C * x * Real.exp (∑ p ∈ primesLE ⌊x⌋₊, (f p - 1) / p) := by
  obtain ⟨C₂, hC₂pos, hM2⟩ := mertens_sum_inv_p
  refine ⟨(2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B + C₂), by positivity, fun f hf x hx => ?_⟩
  have h1 := mult_sum_le hf hB hx
  have hM := (abs_le.mp (hM2 x hx)).2
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsum_eq : ∑ p ∈ primesLE ⌊x⌋₊, f p / p =
      ∑ p ∈ primesLE ⌊x⌋₊, (f p - 1) / p + ∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => by ring
  have hexp_bound : Real.exp (∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) / Real.log x ≤ Real.exp C₂ := by
    rw [div_le_iff₀ hlx, ← Real.exp_log hlx, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, f n
      ≤ (2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B) *
          (x / Real.log x) * Real.exp (∑ p ∈ primesLE ⌊x⌋₊, f p / p) := h1
    _ = (2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B) * x *
          (Real.exp (∑ p ∈ primesLE ⌊x⌋₊, (1 : ℝ) / p) / Real.log x) *
          Real.exp (∑ p ∈ primesLE ⌊x⌋₊, (f p - 1) / p) := by
        rw [hsum_eq, Real.exp_add]; ring
    _ ≤ (2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B) * x * Real.exp C₂ *
          Real.exp (∑ p ∈ primesLE ⌊x⌋₊, (f p - 1) / p) := by gcongr
    _ = (2 * B * (Real.log 4 + 4) + 2) * Real.exp (2 * B + C₂) * x *
          Real.exp (∑ p ∈ primesLE ⌊x⌋₊, (f p - 1) / p) := by
        rw [Real.exp_add]; ring

/-- Lower bound for square-free harmonic sums (`lem:mult-fnc-bound`, part 2, needed for Behrend). -/
theorem mult_sum_div_sqfree_ge (B : ℝ) (hB : 1 ≤ B) :
    ∃ c > 0, ∀ f : ℕ → ℝ, IsBoundedMult f B → ∀ y : ℝ, 2 ≤ y →
      c * Real.exp (∑ p ∈ primesLE ⌊y⌋₊, f p / p) ≤
        ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / m := by
  obtain ⟨C₁, hC₁pos, hM1⟩ := mertens_log_div_p
  obtain ⟨C₂, hC₂pos, hM2⟩ := mertens_sum_inv_p
  set K : ℝ := 12 * B * (C₁ + 2) + 4
  have hKpos : 4 ≤ K := by nlinarith
  set c_small : ℝ := Real.exp (-(B * (Real.log (Real.log (2 ^ K)) + C₂)))
  set c_large : ℝ := (1 / 2) * Real.exp (-(B * (Real.log K + 2 * C₂) + B ^ 2))
  refine ⟨min c_small c_large, lt_min (Real.exp_pos _) (by positivity), fun f hf y hy => ?_⟩
  have hone_mem : 1 ∈ (Icc 1 ⌊y⌋₊).filter Squarefree := by
    rw [mem_filter, mem_Icc]
    exact ⟨⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, squarefree_one⟩
  have hge_one : (1 : ℝ) ≤ ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / m := by
    calc (1 : ℝ) = f 1 / (1 : ℕ) := by simp [hf.map_one]
      _ ≤ ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / (m : ℝ) :=
          single_le_sum (f := fun m : ℕ => f m / (m : ℝ))
            (fun m _ => div_nonneg (hf.nonneg m) (Nat.cast_nonneg m)) hone_mem
  by_cases hyK : y < (2 : ℝ) ^ K
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans ?_
    refine le_trans ?_ hge_one
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have hsum_le : ∑ p ∈ primesLE ⌊y⌋₊, f p / p ≤ B * ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hpp := (mem_primesLE.mp hp).2
      have hfp := hf.prime_pow_le p 1 hpp le_rfl
      rw [pow_one] at hfp
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hfp (Nat.cast_nonneg p)
    have hM := (abs_le.mp (hM2 y hy)).2
    have hll : Real.log (Real.log y) ≤ Real.log (Real.log ((2 : ℝ) ^ K)) :=
      Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hyK.le)
    nlinarith
  · push Not at hyK
    set y₀ : ℝ := y ^ (1 / K)
    have hy₀_ge2 : 2 ≤ y₀ := by
      have h2K : (2 : ℝ) = ((2 : ℝ) ^ K) ^ (1 / K) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith), Real.rpow_one]
      rw [h2K]
      exact Real.rpow_le_rpow (by positivity) hyK (by positivity)
    have hy₀_le_y : y₀ ≤ y := by
      calc y ^ (1 / K) ≤ y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_one (by linarith)]; linarith)
        _ = y := Real.rpow_one y
    set P : Finset ℕ := primesLE ⌊y₀⌋₊
    let prodS : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
    have hprod_id : ∀ α : ℝ,
        ∑ S ∈ P.powerset, f (prodS S) / ((prodS S : ℝ) ^ (1 - α)) =
        ∏ p ∈ P, (1 + f p / ((p : ℝ) ^ (1 - α))) := by
      intro α
      rw [prod_one_add]
      refine sum_congr rfl fun S hS => ?_
      have hSsub : S ⊆ P := mem_powerset.mp hS
      have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (mem_primesLE.mp (hSsub hp)).2
      have hfS : f (prodS S) = ∏ p ∈ S, f p := by
        induction S using Finset.induction with
        | empty => simp [prodS, hf.map_one]
        | insert p s hp ih =>
          have hp_pr : p.Prime := hSprime p (mem_insert_self p s)
          have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hSprime q (mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ s, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr (fun heq => hp (heq ▸ hq))
          have hs_sub : s ⊆ P := subset_trans (subset_insert p s) hSsub
          rw [show prodS (insert p s) = p * prodS s by simp [prodS, prod_insert hp],
              hf.map_mul_coprime _ _ hcop, prod_insert hp, ih (mem_powerset.mpr hs_sub) hs_sub hs_pr]
      have hpowS : ((prodS S : ℝ) ^ (1 - α)) = ∏ p ∈ S, ((p : ℝ) ^ (1 - α)) := by
        simp only [prodS, Nat.cast_prod]
        exact (Real.finsetProd_rpow S (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) (1 - α)).symm
      rw [hfS, hpowS, prod_div_distrib]
    have hprod_0 := hprod_id 0
    simp only [sub_zero, Real.rpow_one] at hprod_0
    have hsplit_P : ∏ p ∈ P, (1 + f p / p) =
        ∑ S ∈ P.powerset.filter (fun S => prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ) +
        ∑ S ∈ P.powerset.filter (fun S => ¬ prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ) := by
      rw [← hprod_0, sum_filter_add_sum_filter_not]
    have hfirst_le : ∑ S ∈ P.powerset.filter (fun S => prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ) ≤
        ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / m := by
      have hinj : Set.InjOn prodS ↑(P.powerset.filter (fun S => prodS S ≤ ⌊y⌋₊)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        simp only [mem_coe, mem_filter, mem_powerset] at hS₁ hS₂
        have hpf : ∀ S ⊆ P, (prodS S).primeFactors = S := fun S hS => by
          induction S using Finset.induction with
          | empty => simp [prodS]
          | insert p s hp ih =>
            have hp_pr := (mem_primesLE.mp (hS (mem_insert_self p s))).2
            have hs_pos : prodS s ≠ 0 := (prod_pos fun q hq =>
              (mem_primesLE.mp (hS (mem_insert_of_mem hq))).2.pos).ne'
            rw [show prodS (insert p s) = p * prodS s by simp [prodS, prod_insert hp],
                Nat.primeFactors_mul hp_pr.ne_zero hs_pos, hp_pr.primeFactors,
                ih (subset_trans (subset_insert p s) hS)]
            simp
        rw [← hpf S₁ hS₁.1, ← hpf S₂ hS₂.1, heq]
      have hsq : ∀ S ⊆ P, Squarefree (prodS S) := fun S hS => by
        induction S using Finset.induction with
        | empty => simp [prodS]
        | insert p s hp ih =>
          have hp_pr := (mem_primesLE.mp (hS (mem_insert_self p s))).2
          have hcop : p.Coprime (prodS s) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp_pr (mem_primesLE.mp (hS (mem_insert_of_mem hq))).2).mpr
                (fun h => hp (h ▸ hq))
          rw [show prodS (insert p s) = p * prodS s by simp [prodS, prod_insert hp]]
          exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, ih (subset_trans (subset_insert p s) hS)⟩
      calc ∑ S ∈ P.powerset.filter (fun S => prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ)
          = ∑ m ∈ (P.powerset.filter (fun S => prodS S ≤ ⌊y⌋₊)).image prodS, f m / (m : ℝ) :=
            (sum_image (f := fun m : ℕ => f m / (m : ℝ)) hinj).symm
        _ ≤ ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / (m : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
              (fun m _ _ => div_nonneg (hf.nonneg m) (Nat.cast_nonneg m))
            obtain ⟨S, hS, rfl⟩ := mem_image.mp hm
            simp only [mem_filter, mem_powerset, mem_Icc] at hS ⊢
            exact ⟨⟨prod_pos fun p hp => (mem_primesLE.mp (hS.1 hp)).2.pos, hS.2⟩, hsq S hS.1⟩
    set α : ℝ := 1 / Real.log y₀
    have hly₀ : 0 < Real.log y₀ := Real.log_pos (by linarith)
    have hαpos : 0 < α := by positivity
    have htail_le : ∑ S ∈ P.powerset.filter (fun S => ¬ prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ) ≤
        (1 / 2) * ∏ p ∈ P, (1 + f p / p) := by
      have h1 : ∑ S ∈ P.powerset.filter (fun S => ¬ prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ) ≤
          y ^ (-α) * ∑ S ∈ P.powerset, f (prodS S) / ((prodS S : ℝ) ^ (1 - α)) := by
        rw [mul_sum]
        refine (sum_le_sum fun S hS => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
            mul_nonneg (by positivity) (div_nonneg (hf.nonneg _) (by positivity)))
        rw [mem_filter] at hS
        have hgt : y < (prodS S : ℝ) :=
          (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast Nat.lt_of_not_le hS.2)
        have hposS : (0 : ℝ) < prodS S := by linarith
        have hpow : (1 : ℝ) ≤ ((prodS S : ℝ) / y) ^ α :=
          Real.one_le_rpow (by rw [one_le_div (by linarith)]; exact hgt.le) hαpos.le
        have hrw : y ^ (-α) * (f (prodS S) / (prodS S : ℝ) ^ (1 - α)) =
            (((prodS S : ℝ) / y) ^ α) * (f (prodS S) / (prodS S : ℝ)) := by
          rw [Real.div_rpow hposS.le (by linarith), Real.rpow_neg (by linarith),
              Real.rpow_sub hposS, Real.rpow_one]
          field_simp
        rw [hrw]
        exact le_mul_of_one_le_left (div_nonneg (hf.nonneg _) hposS.le) hpow
      rw [hprod_id α] at h1
      have hratio : ∏ p ∈ P, (1 + f p / ((p : ℝ) ^ (1 - α))) ≤
          Real.exp (6 * B * (C₁ + 1)) * ∏ p ∈ P, (1 + f p / p) := by
        have hterm_le : ∀ p ∈ P,
            1 + f p / ((p : ℝ) ^ (1 - α)) ≤
              Real.exp (3 * B * α * (Real.log p / p)) * (1 + f p / p) := by
          intro p hp
          have hpp := (mem_primesLE.mp hp).2
          have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          have hple : (p : ℝ) ≤ y₀ := (Nat.cast_le.mpr (mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))
          have hαlp : α * Real.log p ≤ 1 := by
            simp only [α, one_div]
            rw [inv_mul_le_iff₀ hly₀, mul_one]
            exact Real.log_le_log hppos hple
          have hpα : (p : ℝ) ^ α - 1 ≤ 3 * (α * Real.log p) := by
            rw [Real.rpow_def_of_pos hppos, mul_comm (Real.log p) α]
            set t : ℝ := α * Real.log p
            have ht0 : 0 ≤ t := mul_nonneg hαpos.le (Real.log_natCast_nonneg p)
            have ht1 : t ≤ 1 := hαlp
            have hconv : Real.exp t ≤ (1 - t) * Real.exp 0 + t * Real.exp 1 := by
              have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
                (show 0 ≤ 1 - t by linarith) ht0 (by ring)
              simpa [smul_eq_mul] using h
            rw [Real.exp_zero, mul_one] at hconv
            have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
            nlinarith
          have hdiff : 1 + f p / ((p : ℝ) ^ (1 - α)) =
              (1 + f p / p) + (f p / p) * ((p : ℝ) ^ α - 1) := by
            rw [Real.rpow_sub hppos, Real.rpow_one]
            field_simp; ring
          have hfpB : f p ≤ B := by simpa using hf.prime_pow_le p 1 hpp le_rfl
          have h1f : 1 ≤ 1 + f p / p := by have := hf.nonneg p; linarith [div_nonneg this hppos.le]
          have hsub_nn : 0 ≤ (p : ℝ) ^ α - 1 :=
            sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast hpp.one_le) hαpos.le)
          calc 1 + f p / ((p : ℝ) ^ (1 - α))
              = (1 + f p / p) + (f p / p) * ((p : ℝ) ^ α - 1) := hdiff
            _ ≤ (1 + f p / p) + (B / p) * (3 * (α * Real.log p)) := by
                gcongr
            _ = (1 + f p / p) + (3 * B * α * (Real.log p / p)) * 1 := by ring
            _ ≤ (1 + f p / p) + (3 * B * α * (Real.log p / p)) * (1 + f p / p) := by
                gcongr
            _ = (3 * B * α * (Real.log p / p) + 1) * (1 + f p / p) := by ring
            _ ≤ Real.exp (3 * B * α * (Real.log p / p)) * (1 + f p / p) := by
                gcongr; exact Real.add_one_le_exp _
        calc ∏ p ∈ P, (1 + f p / ((p : ℝ) ^ (1 - α)))
            ≤ ∏ p ∈ P, (Real.exp (3 * B * α * (Real.log p / p)) * (1 + f p / p)) :=
              prod_le_prod (fun p _ => by have := hf.nonneg p; positivity) hterm_le
          _ = (∏ p ∈ P, Real.exp (3 * B * α * (Real.log p / p))) * ∏ p ∈ P, (1 + f p / p) :=
              prod_mul_distrib
          _ = Real.exp (3 * B * α * ∑ p ∈ P, Real.log p / p) * ∏ p ∈ P, (1 + f p / p) := by
              rw [← Real.exp_sum, ← mul_sum]
          _ ≤ Real.exp (6 * B * (C₁ + 1)) * ∏ p ∈ P, (1 + f p / p) := by
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
                (prod_nonneg fun p _ => by have := hf.nonneg p; positivity)
              have hM := (abs_le.mp (hM1 y₀ hy₀_ge2)).2
              have hly₀_ge : Real.log 2 ≤ Real.log y₀ := Real.log_le_log (by norm_num) hy₀_ge2
              have hly₀_lo : (1 : ℝ) / 2 < Real.log y₀ := by linarith [Real.log_two_gt_d9]
              have hmul : α * ∑ p ∈ P, Real.log p / p ≤ 2 * (C₁ + 1) := by
                simp only [α, one_div]
                rw [inv_mul_le_iff₀ hly₀]
                nlinarith
              calc 3 * B * α * ∑ p ∈ P, Real.log p / p
                  = (3 * B) * (α * ∑ p ∈ P, Real.log p / p) := by ring
                _ ≤ (3 * B) * (2 * (C₁ + 1)) := mul_le_mul_of_nonneg_left hmul (by linarith)
                _ = 6 * B * (C₁ + 1) := by ring
      have hy_rpow : y ^ (-α) = Real.exp (-K) := by
        rw [Real.rpow_def_of_pos (by linarith)]
        congr 1
        have hly₀_eq : Real.log y₀ = Real.log y / K := by
          simp only [y₀, Real.log_rpow (by linarith : (0 : ℝ) < y)]; ring
        simp only [α, hly₀_eq]
        have hly_ne : Real.log y ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
        field_simp
      calc ∑ S ∈ P.powerset.filter (fun S => ¬ prodS S ≤ ⌊y⌋₊), f (prodS S) / (prodS S : ℝ)
          ≤ y ^ (-α) * ∏ p ∈ P, (1 + f p / ((p : ℝ) ^ (1 - α))) := h1
        _ ≤ Real.exp (-K) * (Real.exp (6 * B * (C₁ + 1)) * ∏ p ∈ P, (1 + f p / p)) := by
            rw [hy_rpow]; gcongr
        _ = Real.exp (-K + 6 * B * (C₁ + 1)) * ∏ p ∈ P, (1 + f p / p) := by
            rw [← mul_assoc, ← Real.exp_add]
        _ ≤ (1 / 2) * ∏ p ∈ P, (1 + f p / p) := by
            refine mul_le_mul_of_nonneg_right ?_
              (prod_nonneg fun p _ => by have := hf.nonneg p; positivity)
            calc Real.exp (-K + 6 * B * (C₁ + 1))
                ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
              _ ≤ 1 / 2 := by
                  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                  linarith [Real.exp_one_gt_d9]
    have hhalf_le : (1 / 2) * ∏ p ∈ P, (1 + f p / p) ≤
        ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / m := by linarith
    have hprod_lo : Real.exp (∑ p ∈ P, f p / p - B ^ 2) ≤ ∏ p ∈ P, (1 + f p / p) := by
      have hprod_pos : 0 < ∏ p ∈ P, (1 + f p / p) :=
        prod_pos fun p _ => by have := hf.nonneg p; positivity
      rw [← Real.exp_log hprod_pos, Real.log_prod (fun p _ => by have := hf.nonneg p; positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hsq : ∑ p ∈ P, (f p / p) ^ 2 ≤ B ^ 2 := by
        calc ∑ p ∈ P, (f p / p) ^ 2
            ≤ ∑ p ∈ P, B ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              refine sum_le_sum fun p hp => ?_
              have hpp := (mem_primesLE.mp hp).2
              have hfpB : f p ≤ B := by simpa using hf.prime_pow_le p 1 hpp le_rfl
              have hfp0 : 0 ≤ f p := hf.nonneg p
              rw [div_pow, mul_one_div]
              exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          _ = B ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := (mul_sum _ _ _).symm
          _ ≤ B ^ 2 * 1 := by gcongr; exact sum_prime_inv_sq_le ⌊y₀⌋₊
          _ = B ^ 2 := mul_one _
      have hterm : ∀ p ∈ P, f p / p - (f p / p) ^ 2 ≤ Real.log (1 + f p / p) := by
        intro p _
        have hx0 : 0 ≤ f p / p := div_nonneg (hf.nonneg p) (Nat.cast_nonneg p)
        have hlo := (log_one_add_bounds hx0).1
        refine le_trans ?_ hlo
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      calc ∑ p ∈ P, f p / p - B ^ 2
          ≤ ∑ p ∈ P, f p / p - ∑ p ∈ P, (f p / p) ^ 2 := by linarith
        _ = ∑ p ∈ P, (f p / p - (f p / p) ^ 2) := (sum_sub_distrib _ _).symm
        _ ≤ ∑ p ∈ P, Real.log (1 + f p / p) := sum_le_sum hterm
    have hPsub : P ⊆ primesLE ⌊y⌋₊ := fun p hp => by
      rw [mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.floor_mono hy₀_le_y), hp.2⟩
    have hdiff_sum : ∑ p ∈ primesLE ⌊y⌋₊, f p / p - ∑ p ∈ P, f p / p ≤ B * (Real.log K + 2 * C₂) := by
      rw [← sum_sdiff hPsub, add_sub_cancel_right]
      have h1 : ∑ p ∈ primesLE ⌊y⌋₊ \ P, f p / p ≤ B * ∑ p ∈ primesLE ⌊y⌋₊ \ P, (1 : ℝ) / p := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hpp := (mem_primesLE.mp (mem_sdiff.mp hp).1).2
        have hfpB : f p ≤ B := by simpa using hf.prime_pow_le p 1 hpp le_rfl
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hfpB (Nat.cast_nonneg p)
      have h2 : ∑ p ∈ primesLE ⌊y⌋₊ \ P, (1 : ℝ) / p ≤ Real.log K + 2 * C₂ := by
        have hsum_sdiff : ∑ p ∈ primesLE ⌊y⌋₊ \ P, (1 : ℝ) / p =
            ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p - ∑ p ∈ P, (1 : ℝ) / p := by
          rw [← sum_sdiff hPsub, add_sub_cancel_right]
        rw [hsum_sdiff]
        have hMy := (abs_le.mp (hM2 y hy)).2
        have hMy₀ := (abs_le.mp (hM2 y₀ hy₀_ge2)).1
        have hly₀_eq : Real.log y₀ = Real.log y / K := by
          simp only [y₀, Real.log_rpow (by linarith : (0 : ℝ) < y)]; ring
        have hll_eq : Real.log (Real.log y) - Real.log (Real.log y₀) = Real.log K := by
          rw [hly₀_eq, Real.log_div (ne_of_gt (Real.log_pos (by linarith))) (by linarith)]
          ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
    have hexp_eq : c_large * Real.exp (∑ p ∈ primesLE ⌊y⌋₊, f p / p) =
        (1 / 2) * Real.exp (∑ p ∈ primesLE ⌊y⌋₊, f p / p - B * (Real.log K + 2 * C₂) - B ^ 2) := by
      simp only [c_large, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hexp_eq]
    have hstep1 : Real.exp (∑ p ∈ primesLE ⌊y⌋₊, f p / p - B * (Real.log K + 2 * C₂) - B ^ 2) ≤
        Real.exp (∑ p ∈ P, f p / p - B ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (hstep1.trans hprod_lo) (by norm_num)).trans hhalf_le

end Erdos143
