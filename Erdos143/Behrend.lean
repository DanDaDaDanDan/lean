import Erdos143.Basic
import Erdos143.AnalyticNT
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Section 4 of KLL25: A Refinement of Behrend's Theorem

Proves:
- `choose_half_le`: `n.choose (n / 2) ≤ 2^n / √(max 1 n)`
- `sperner_primitive_divisors`: Sperner bound on squarefree quotients of divisors from a primitive set
- `behrend_theorem` (`thm:behrend`): uniform Behrend bound for bounded multiplicative functions
- `behrend_corollary` (`cor:behrend`): coprime-to-`q` Behrend bound with `φ(q)/q * log y / √(log log y)`
-/

namespace Erdos143

open Finset Nat Real
open scoped Classical

/-! ### Part 1: Middle Binomial Coefficient and Sperner Divisibility Bound -/

private lemma add_one_mul_choose_eq_aux (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ (n + 1) (k + 1), add_mul, Nat.choose_succ_succ n k, mul_add]
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [Nat.choose_succ_succ n k] at h2
      simp only [Nat.succ_eq_add_one] at h1 h2 ⊢
      linarith

private lemma choose_two_mul_sq_le (k : ℕ) :
    ((2 * k).choose k) ^ 2 * (3 * k + 1) ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec : (2 * (k + 1)).choose (k + 1) * (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      have h3 : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1; omega
      have h4 : (2 * (k + 1)).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
      have h5 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by omega
      have h6 : (2 * k + 1).choose (k + 1) * (k + 1) = (2 * k + 1) * (2 * k).choose k :=
        (add_one_mul_choose_eq_aux (2 * k) k).symm
      nlinarith
    have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have hpoly : 4 * (2 * k + 1) ^ 2 * (3 * (k + 1) + 1) ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) := by
      nlinarith
    have hmul : ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (3 * (k + 1) + 1) ≤
        4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by
      calc ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (3 * (k + 1) + 1)
          = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (3 * (k + 1) + 1) := by rw [hrec]
        _ = (4 * (2 * k + 1) ^ 2 * (3 * (k + 1) + 1)) * ((2 * k).choose k) ^ 2 := by ring
        _ ≤ (16 * (k + 1) ^ 2 * (3 * k + 1)) * ((2 * k).choose k) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 16 * (k + 1) ^ 2 * (((2 * k).choose k) ^ 2 * (3 * k + 1)) := by ring
        _ ≤ 16 * (k + 1) ^ 2 * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by rw [hpow]; ring
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    have hmul' : ((2 * (k + 1)).choose (k + 1)) ^ 2 * (3 * (k + 1) + 1) * (k + 1) ^ 2 ≤
        4 ^ (2 * (k + 1)) * (k + 1) ^ 2 := by linarith
    exact Nat.le_of_mul_le_mul_right hmul' hpos

/-- Middle binomial bound: `n.choose (n / 2) ≤ 2^n / √(max 1 n)` for all `n : ℕ`. -/
lemma choose_half_le (n : ℕ) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (max 1 n) := by
  have hsq_nat : (n.choose (n / 2)) ^ 2 * max 1 n ≤ 4 ^ n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, Nat.mul_div_right k (by norm_num : 0 < 2)]
      exact (Nat.mul_le_mul_left _ (by omega : max 1 (2 * k) ≤ 3 * k + 1)).trans
        (choose_two_mul_sq_le k)
    · rw [show (2 * k + 1) / 2 = k by omega]
      have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
      have hdouble : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, ← hsym]; ring
      have hle := choose_two_mul_sq_le (k + 1)
      rw [hdouble] at hle
      have h4 : 4 ^ (2 * (k + 1)) = 4 * 4 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]
      have hmax : max 1 (2 * k + 1) ≤ 3 * (k + 1) + 1 := by omega
      have h1 : 4 * (((2 * k + 1).choose k) ^ 2 * max 1 (2 * k + 1)) ≤ 4 * 4 ^ (2 * k + 1) := by
        calc 4 * (((2 * k + 1).choose k) ^ 2 * max 1 (2 * k + 1))
            = (2 * (2 * k + 1).choose k) ^ 2 * max 1 (2 * k + 1) := by ring
          _ ≤ (2 * (2 * k + 1).choose k) ^ 2 * (3 * (k + 1) + 1) := Nat.mul_le_mul_left _ hmax
          _ ≤ 4 ^ (2 * (k + 1)) := hle
          _ = 4 * 4 ^ (2 * k + 1) := h4
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
  have hmax_pos : (0 : ℝ) < (max 1 n : ℕ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (max 1 n : ℕ) := Real.sqrt_pos.mpr hmax_pos
  have hcast : ((max 1 n : ℕ) : ℝ) = max (1 : ℝ) (n : ℝ) := by push_cast; rfl
  rw [← hcast, le_div_iff₀ hsqrt_pos]
  have hsq_real : ((n.choose (n / 2) : ℝ) * Real.sqrt (max 1 n : ℕ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hmax_pos.le, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
    exact_mod_cast hsq_nat
  exact le_of_sq_le_sq hsq_real (by positivity)

/-- Squarefree positive integers are determined by their `primeFactors`. -/
private lemma eq_prod_primeFactors_of_squarefree {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    m = ∏ p ∈ m.primeFactors, p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
  refine prod_congr rfl fun p hp => ?_
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hge1 : 1 ≤ m.factorization p := (hpp.dvd_iff_one_le_factorization hm0).mp (Nat.mem_primeFactors.mp hp).2.1
  have hle1 : m.factorization p ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hdvd : p * p ∣ m := by
      rw [← sq]
      exact (hpp.pow_dvd_iff_le_factorization hm0).mpr (by omega)
    exact hpp.not_isUnit (hsq p hdvd)
  dsimp only
  rw [show m.factorization p = 1 by omega, pow_one]

/-- Sperner divisibility bound for primitive subsets of `[z/y, z]` (`Sec. 4` of KLL25). -/
lemma sperner_primitive_divisors {A : Finset ℕ} (hprim : IsPrimitive (A : Set ℕ))
    {y z : ℝ} (hy : 2 ≤ y) (hz : y ≤ z)
    (hA : ∀ a ∈ A, z / y ≤ (a : ℝ) ∧ (a : ℝ) ≤ z)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ z * y) :
    ((A.filter (fun a => a ∣ n ∧ Squarefree (n / a))).card : ℝ) ≤
      (2 : ℝ) ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y ^ 2)).card /
        Real.sqrt (max 1 (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y ^ 2)).card) := by
  set S := A.filter (fun a => a ∣ n ∧ Squarefree (n / a))
  set P := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y ^ 2)
  let toSub : ℕ → Finset {p : ℕ // p ∈ P} := fun a => P.attach.filter (fun p => p.1 ∈ (n / a).primeFactors)
  have hsub_P : ∀ a ∈ S, (n / a).primeFactors ⊆ P := by
    intro a ha p hp
    have haA : a ∈ A := (mem_filter.mp ha).1
    have hadvd : a ∣ n := (mem_filter.mp ha).2.1
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at hadvd; omega
    have hna_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) ha_pos
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hpdvd : p ∣ n / a := (Nat.mem_primeFactors.mp hp).2.1
    have hple : (p : ℝ) ≤ y ^ 2 := by
      have hp1 : (p : ℝ) ≤ ((n / a : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hna_pos hpdvd
      have hna_eq : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
        rw [eq_div_iff (by positivity : (a : ℝ) ≠ 0)]
        exact_mod_cast Nat.div_mul_cancel hadvd
      have ha_lo : z / y ≤ (a : ℝ) := (hA a haA).1
      have hy_pos : 0 < y := by linarith
      have hz_pos : 0 < z := by linarith
      have hzy_pos : 0 < z / y := div_pos hz_pos hy_pos
      calc (p : ℝ) ≤ (n : ℝ) / (a : ℝ) := hna_eq ▸ hp1
        _ ≤ (z * y) / (z / y) := div_le_div₀ (by positivity) hn hzy_pos ha_lo
        _ = y ^ 2 := by field_simp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpdvd.trans (Nat.div_dvd_of_dvd hadvd), by omega⟩, hple⟩
  have htoSub_sub_iff : ∀ a ∈ S, ∀ b ∈ S, toSub a ⊆ toSub b ↔ (n / a).primeFactors ⊆ (n / b).primeFactors := by
    intro a ha b hb
    constructor
    · intro hsub p hp
      have hpP : p ∈ P := hsub_P a ha hp
      have hmem : (⟨p, hpP⟩ : {q // q ∈ P}) ∈ toSub a := mem_filter.mpr ⟨mem_attach _ _, hp⟩
      exact (mem_filter.mp (hsub hmem)).2
    · intro hsub ⟨p, hpP⟩ hmem
      exact mem_filter.mpr ⟨mem_attach _ _, hsub (mem_filter.mp hmem).2⟩
  have htoSub_inj : Set.InjOn toSub (S : Set ℕ) := by
    intro a ha b hb heq
    rw [mem_coe] at ha hb
    have hpf_eq : (n / a).primeFactors = (n / b).primeFactors :=
      Subset.antisymm ((htoSub_sub_iff a ha b hb).mp heq.subset) ((htoSub_sub_iff b hb a ha).mp heq.symm.subset)
    have ha_dvd : a ∣ n := (mem_filter.mp ha).2.1
    have hb_dvd : b ∣ n := (mem_filter.mp hb).2.1
    have ha_sq : Squarefree (n / a) := (mem_filter.mp ha).2.2
    have hb_sq : Squarefree (n / b) := (mem_filter.mp hb).2.2
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at ha_dvd; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hb_dvd; omega
    have hna0 : n / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos).ne'
    have hnb0 : n / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hb_pos).ne'
    have hdiv_eq : n / a = n / b := by
      rw [eq_prod_primeFactors_of_squarefree hna0 ha_sq, eq_prod_primeFactors_of_squarefree hnb0 hb_sq, hpf_eq]
    have hmul_a : a * (n / a) = n := Nat.mul_div_cancel' ha_dvd
    have hmul_b : b * (n / b) = n := Nat.mul_div_cancel' hb_dvd
    rw [hdiv_eq] at hmul_a
    exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hnb0) (hmul_a.trans hmul_b.symm)
  have hantichain : IsAntichain (· ⊆ ·) ((S.image toSub : Finset (Finset {p // p ∈ P})) : Set (Finset {p // p ∈ P})) := by
    intro s hs t ht hne hsub
    rw [mem_coe, mem_image] at hs ht
    obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨b, hb, rfl⟩ := ht
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hpf_sub : (n / a).primeFactors ⊆ (n / b).primeFactors := (htoSub_sub_iff a ha b hb).mp hsub
    have ha_dvd : a ∣ n := (mem_filter.mp ha).2.1
    have hb_dvd : b ∣ n := (mem_filter.mp hb).2.1
    have ha_sq : Squarefree (n / a) := (mem_filter.mp ha).2.2
    have hb_sq : Squarefree (n / b) := (mem_filter.mp hb).2.2
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at ha_dvd; omega
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hb_dvd; omega
    have hna0 : n / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos).ne'
    have hnb0 : n / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hb_pos).ne'
    have hna_dvd_nb : n / a ∣ n / b := by
      rw [eq_prod_primeFactors_of_squarefree hna0 ha_sq, eq_prod_primeFactors_of_squarefree hnb0 hb_sq]
      exact prod_dvd_prod_of_subset _ _ _ hpf_sub
    obtain ⟨k, hk⟩ := hna_dvd_nb
    have hb_dvd_a : b ∣ a := by
      have hmul : a * (n / a) = b * (n / b) := (Nat.mul_div_cancel' ha_dvd).trans (Nat.mul_div_cancel' hb_dvd).symm
      rw [hk, ← mul_assoc, mul_comm b (n / a), mul_assoc] at hmul
      have h1 : a = b * k := by
        have := Nat.mul_right_cancel (Nat.pos_of_ne_zero hna0) (by linarith : a * (n / a) = (b * k) * (n / a))
        exact this
      exact ⟨k, h1⟩
    exact hprim.2 b (mem_filter.mp hb).1 a (mem_filter.mp ha).1 hab.symm hb_dvd_a
  have hsperner := hantichain.sperner
  rw [Fintype.card_coe, Finset.card_image_of_injOn htoSub_inj] at hsperner
  exact (Nat.cast_le.mpr hsperner).trans (choose_half_le P.card)

/-! ### Part 2: Auxiliary Multiplicative Functions `g` and `g * 2^{ω(n; y^2)}` -/

/-- The multiplicative majorant `g(p^k) = max(f(p^k), f(p) * f(p^{k-1}))`. -/
noncomputable def behrendUpperMult (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, max (f (p ^ n.factorization p)) (f p * f (p ^ (n.factorization p - 1)))

lemma behrendUpperMult_prime_pow {f : ℕ → ℝ} {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    behrendUpperMult f (p ^ k) = max (f (p ^ k)) (f p * f (p ^ (k - 1))) := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [behrendUpperMult, hne, ↓reduceIte, Nat.primeFactors_pow _ (by omega : k ≠ 0),
    hp.primeFactors, prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

lemma behrendUpperMult_prime {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B) {p : ℕ} (hp : p.Prime) :
    behrendUpperMult f p = f p := by
  have h := behrendUpperMult_prime_pow (f := f) hp (le_refl 1)
  simp only [pow_one, Nat.sub_self, pow_zero, hf.map_one, mul_one, max_self] at h
  exact h

lemma behrendUpperMult_isBoundedMult {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B) (hB : 1 ≤ B) :
    IsBoundedMult (behrendUpperMult f) (B ^ 2) where
  nonneg n := by
    simp only [behrendUpperMult]
    split_ifs
    · rfl
    · exact prod_nonneg fun p _ => le_trans (hf.nonneg _) (le_max_left _ _)
  map_zero := by simp [behrendUpperMult]
  map_one := by simp [behrendUpperMult]
  map_mul_coprime a b hcop := by
    by_cases ha : a = 0
    · simp [ha, behrendUpperMult]
    by_cases hb : b = 0
    · simp [hb, behrendUpperMult]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [behrendUpperMult, ha, hb, hab, ↓reduceIte]
    rw [hcop.primeFactors_mul, prod_union hcop.disjoint_primeFactors]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      have hpb : b.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization b ▸ Finset.disjoint_left.mp hcop.disjoint_primeFactors hp)
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hpb, add_zero]
    · refine prod_congr rfl fun p hp => ?_
      have hpa : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ Finset.disjoint_right.mp hcop.disjoint_primeFactors hp)
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hpa, zero_add]
  prime_pow_le p a hp ha := by
    rw [behrendUpperMult_prime_pow hp ha]
    have h1 : f (p ^ a) ≤ B := hf.prime_pow_le p a hp ha
    have hfp : f p ≤ B := by simpa using hf.prime_pow_le p 1 hp le_rfl
    have hprev : f (p ^ (a - 1)) ≤ B := by
      rcases eq_or_lt_of_le ha with rfl | hgt
      · simp [hf.map_one, hB]
      · exact hf.prime_pow_le p (a - 1) hp (by omega)
    refine max_le (h1.trans (by nlinarith)) ?_
    exact mul_le_mul hfp hprev (hf.nonneg _) (by linarith) |>.trans_eq (by ring)

/-- `f(a) * f(n/a) ≤ g(n)` whenever `a ∣ n`, `n ≥ 1`, and `n/a` is squarefree. -/
lemma mul_le_behrendUpperMult {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B)
    {a n : ℕ} (hn : 1 ≤ n) (hdvd : a ∣ n) (hsq : Squarefree (n / a)) :
    f a * f (n / a) ≤ behrendUpperMult f n := by
  have hn0 : n ≠ 0 := by omega
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
  set m := n / a
  have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero ha0)).ne'
  have hmul : a * m = n := Nat.mul_div_cancel' hdvd
  rw [hf.eq_prod_primeFactors ha0, hf.eq_prod_primeFactors hm0]
  have hsub_a : a.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn0
  have hsub_m : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hn0
  have ha_eq : ∏ p ∈ a.primeFactors, f (p ^ a.factorization p) =
      ∏ p ∈ n.primeFactors, f (p ^ a.factorization p) :=
    prod_subset hsub_a fun p _ hna => by
      rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ hna), pow_zero, hf.map_one]
  have hm_eq : ∏ p ∈ m.primeFactors, f (p ^ m.factorization p) =
      ∏ p ∈ n.primeFactors, f (p ^ m.factorization p) :=
    prod_subset hsub_m fun p _ hnm => by
      rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hnm), pow_zero, hf.map_one]
  rw [ha_eq, hm_eq, ← prod_mul_distrib]
  simp only [behrendUpperMult, hn0, ↓reduceIte]
  refine prod_le_prod (fun p _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)) fun p hp => ?_
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hfac_add : a.factorization p + m.factorization p = n.factorization p := by
    rw [← hmul, Nat.factorization_mul ha0 hm0, Finsupp.add_apply]
  have hm_le1 : m.factorization p ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact hpp.not_isUnit (hsq p (by rw [← sq]; exact (hpp.pow_dvd_iff_le_factorization hm0).mpr (by omega)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with hm0' | hm1'
  · rw [hm0', pow_zero, hf.map_one, mul_one, show a.factorization p = n.factorization p by omega]
    exact le_max_left _ _
  · rw [hm1', pow_one, mul_comm, show a.factorization p = n.factorization p - 1 by omega]
    exact le_max_right _ _

/-- `h₁(n) = g(n) * 2^{ω(n; y^2)}` for Behrend's theorem. -/
noncomputable def behrendWeightedMult (f : ℕ → ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  behrendUpperMult f n * (2 : ℝ) ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y ^ 2)).card

lemma behrendWeightedMult_isBoundedMult {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B) (hB : 1 ≤ B)
    (y : ℝ) : IsBoundedMult (behrendWeightedMult f y) (2 * B ^ 2) where
  nonneg n := mul_nonneg ((behrendUpperMult_isBoundedMult hf hB).nonneg n) (by positivity)
  map_zero := by simp [behrendWeightedMult, behrendUpperMult]
  map_one := by simp [behrendWeightedMult, behrendUpperMult]
  map_mul_coprime a b hcop := by
    by_cases ha : a = 0
    · simp [ha, behrendWeightedMult, behrendUpperMult]
    by_cases hb : b = 0
    · simp [hb, behrendWeightedMult, behrendUpperMult]
    simp only [behrendWeightedMult]
    rw [(behrendUpperMult_isBoundedMult hf hB).map_mul_coprime a b hcop,
      hcop.primeFactors_mul, filter_union,
      card_union_of_disjoint (disjoint_filter_filter hcop.disjoint_primeFactors), pow_add]
    ring
  prime_pow_le p a hp ha := by
    simp only [behrendWeightedMult]
    have h1 := (behrendUpperMult_isBoundedMult hf hB).prime_pow_le p a hp ha
    have hcard : ((p ^ a).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y ^ 2)).card ≤ 1 := by
      rw [Nat.primeFactors_pow _ (by omega : a ≠ 0), hp.primeFactors]
      exact (card_filter_le _ _).trans (by simp)
    have hpow : (2 : ℝ) ^ ((p ^ a).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y ^ 2)).card ≤ 2 := by
      calc (2 : ℝ) ^ ((p ^ a).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y ^ 2)).card
          ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hcard
        _ = 2 := pow_one 2
    exact (mul_le_mul h1 hpow (by positivity) (by positivity)).trans_eq (by ring)

lemma behrendWeightedMult_prime {f : ℕ → ℝ} {B : ℝ} (hf : IsBoundedMult f B) (y : ℝ)
    {p : ℕ} (hp : p.Prime) :
    behrendWeightedMult f y p = if (p : ℝ) ≤ y ^ 2 then 2 * f p else f p := by
  simp only [behrendWeightedMult, behrendUpperMult_prime hf hp, hp.primeFactors]
  split_ifs with h
  · rw [filter_singleton, if_pos h, card_singleton, pow_one, mul_comm]
  · rw [filter_singleton, if_neg h, card_empty, pow_zero, mul_one]

/-! ### Part 3: Dyadic Summation Lemma for Bounded Multiplicative Functions -/

/-- For `z ≥ y^2`, `y ≥ 2`, and `IsBoundedMult h B'` (`1 ≤ B'`),
`∑_{z/y ≤ n ≤ z*y} h(n)/n ≤ C(B') * log y * exp(∑_{p ≤ z} (h(p) - 1)/p)`. -/
lemma sum_div_Icc_dyadic_le {B' : ℝ} (hB' : 1 ≤ B') :
    ∃ C > 0, ∀ {h : ℕ → ℝ}, IsBoundedMult h B' → ∀ {y z : ℝ}, 2 ≤ y → y ^ 2 ≤ z →
      ∑ n ∈ (Icc 1 ⌊z * y⌋₊).filter (fun n : ℕ => z / y ≤ (n : ℝ)), h n / n ≤
        C * Real.log y * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p) := by
  obtain ⟨C_ms, hCms_pos, hms⟩ := mult_sum_le_exp_sub B' hB'
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  set E := Real.exp (B' * (Real.log 3 + 2 * C₂))
  refine ⟨10 * C_ms * E, by positivity, fun {h} hh {y z} hy hy2z => ?_⟩
  have hz4 : 4 ≤ z := by nlinarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lo : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set K : ℕ := ⌊2 * Real.log y / Real.log 2⌋₊ + 1
  have hK_gt : 2 * Real.log y / Real.log 2 < (K : ℝ) := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ 5 * Real.log y := by
    have hfl : (⌊2 * Real.log y / Real.log 2⌋₊ : ℝ) ≤ 2 * Real.log y / Real.log 2 :=
      Nat.floor_le (by positivity)
    have hly_lo : (0.69 : ℝ) ≤ Real.log y := hl2_lo.trans (Real.log_le_log (by norm_num) hy)
    have hdiv : 2 * Real.log y / Real.log 2 ≤ (2 / 0.69) * Real.log y := by
      have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.log y) (by norm_num) hl2_lo
      linarith [show 2 * Real.log y / (0.69 : ℝ) = (2 / 0.69) * Real.log y by ring]
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith
  have h2K_gt : y ^ 2 < (2 : ℝ) ^ K := by
    rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]]
    rw [show y ^ 2 = Real.exp (2 * Real.log y) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; norm_num; ring_nf]
    apply Real.exp_lt_exp.mpr
    exact (div_lt_iff₀ hl2).mp hK_gt
  have h2Km1_le : (2 : ℝ) ^ (K - 1) ≤ y ^ 2 := by
    have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ 2 * Real.log y / Real.log 2 := by
      simp only [K, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    rw [show (2 : ℝ) ^ (K - 1) = Real.exp (((K - 1 : ℕ) : ℝ) * Real.log 2) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]]
    rw [show y ^ 2 = Real.exp (2 * Real.log y) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; norm_num; ring_nf]
    apply Real.exp_le_exp.mpr
    exact (le_div_iff₀ hl2).mp hKm1
  let block (j : ℕ) : Finset ℕ :=
    (Icc 1 ⌊z * y⌋₊).filter (fun n : ℕ => (z / y) * (2 : ℝ) ^ j ≤ (n : ℝ) ∧ (n : ℝ) ≤ (z / y) * (2 : ℝ) ^ (j + 1))
  have hcover : (Icc 1 ⌊z * y⌋₊).filter (fun n : ℕ => z / y ≤ (n : ℝ)) ⊆ (range K).biUnion block := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_biUnion]
    have hzy_pos : 0 < z / y := by positivity
    have hratio_ge1 : 1 ≤ (n : ℝ) / (z / y) := (one_le_div hzy_pos).mpr hn.2
    have hratio_le : (n : ℝ) / (z / y) ≤ y ^ 2 := by
      rw [div_le_iff₀ hzy_pos]
      have hn_le : (n : ℝ) ≤ z * y := (Nat.cast_le.mpr (mem_Icc.mp hn.1).2).trans (Nat.floor_le (by positivity))
      calc (n : ℝ) ≤ z * y := hn_le
        _ = y ^ 2 * (z / y) := by field_simp
    set j : ℕ := ⌊Real.log ((n : ℝ) / (z / y)) / Real.log 2⌋₊
    have hj_lt : j < K := by
      by_contra hge; push Not at hge
      have h1 : (K : ℝ) ≤ Real.log ((n : ℝ) / (z / y)) / Real.log 2 := by
        have := Nat.cast_le (α := ℝ).mpr hge
        exact this.trans (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hl2.le))
      have h2 : (2 : ℝ) ^ K ≤ (n : ℝ) / (z / y) := by
        rw [show (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]]
        rw [← Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ) / (z / y))]
        exact Real.exp_le_exp.mpr ((le_div_iff₀ hl2).mp h1)
      linarith
    have h2j_le : (2 : ℝ) ^ j ≤ (n : ℝ) / (z / y) := by
      rw [show (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]]
      rw [← Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ) / (z / y))]
      exact Real.exp_le_exp.mpr ((le_div_iff₀ hl2).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hl2.le)))
    have h2jp1_gt : (n : ℝ) / (z / y) < (2 : ℝ) ^ (j + 1) := by
      rw [show (2 : ℝ) ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]]
      rw [← Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ) / (z / y))]
      apply Real.exp_lt_exp.mpr
      rw [Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hl2).mp (Nat.lt_floor_add_one _)
    refine ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨hn.1, ?_, ?_⟩⟩
    · exact (le_div_iff₀ hzy_pos).mp h2j_le |>.trans_eq' (mul_comm _ _)
    · exact ((div_lt_iff₀ hzy_pos).mp h2jp1_gt).le.trans_eq (mul_comm _ _)
  have hblock_le : ∀ j ∈ range K,
      ∑ n ∈ block j, h n / n ≤ 2 * C_ms * E * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p) := by
    intro j hj
    set t : ℝ := (z / y) * (2 : ℝ) ^ j
    have ht_ge_sqrt : Real.sqrt z ≤ t := by
      have h1 : Real.sqrt z ≤ z / y := by
        rw [le_div_iff₀ (by linarith)]
        have hyle : y ≤ Real.sqrt z := by
          rw [Real.le_sqrt (by linarith) (by linarith)]; exact hy2z
        have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg z]
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      simp only [t]; nlinarith [Real.sqrt_nonneg z]
    have ht_ge2 : 2 ≤ t := by
      have : (2 : ℝ) ≤ Real.sqrt z := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    have h2t_le : 2 * t ≤ 2 * z * y := by
      have hjle : j ≤ K - 1 := by have := mem_range.mp hj; omega
      have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (K - 1) := pow_le_pow_right₀ (by norm_num) hjle
      have : t ≤ z * y := by
        calc t = (z / y) * (2 : ℝ) ^ j := rfl
          _ ≤ (z / y) * y ^ 2 := mul_le_mul_of_nonneg_left (h2j_le.trans h2Km1_le) (by positivity)
          _ = z * y := by field_simp
      linarith
    have hsub_2t : block j ⊆ Icc 1 ⌊2 * t⌋₊ := fun n hn => by
      rw [mem_filter, mem_Icc] at hn
      refine mem_Icc.mpr ⟨hn.1.1, Nat.le_floor ?_⟩
      calc (n : ℝ) ≤ (z / y) * (2 : ℝ) ^ (j + 1) := hn.2.2
        _ = 2 * t := by simp only [t, pow_succ]; ring
    have hexp_diff : ∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p - ∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p ≤
        B' * (Real.log 3 + 2 * C₂) := by
      rcases le_or_gt (2 * t) z with hle | hgt
      · have hsub_p : primesLE ⌊2 * t⌋₊ ⊆ primesLE ⌊z⌋₊ :=
          primesLE_mono (Nat.floor_mono hle)
        rw [← sum_sdiff hsub_p]
        have hneg : ∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p -
            (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊, (h p - 1) / p +
              ∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p) =
            ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊, (1 - h p) / p := by
          have h1 : ∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p -
              (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊, (h p - 1) / p +
                ∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p) =
              -(∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊, (h p - 1) / p) := by ring
          rw [h1, ← sum_neg_distrib]
          exact sum_congr rfl fun p _ => by ring
        rw [hneg]
        have hsqrt_le : Real.sqrt z ≤ 2 * t := by linarith
        have hsub_sdiff : primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊ ⊆ primesLE ⌊z⌋₊ \ primesLE ⌊Real.sqrt z⌋₊ :=
          sdiff_subset_sdiff Subset.rfl (primesLE_mono (Nat.floor_mono hsqrt_le))
        have hsz2 : 2 ≤ Real.sqrt z := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hM_z := (abs_le.mp (hM2 z (by linarith))).2
        have hM_s := (abs_le.mp (hM2 (Real.sqrt z) hsz2)).1
        have hsub_sz : primesLE ⌊Real.sqrt z⌋₊ ⊆ primesLE ⌊z⌋₊ :=
          primesLE_mono (Nat.floor_mono (by
            have : Real.sqrt z ≤ z := by
              rw [Real.sqrt_le_left (by linarith)]; nlinarith
            exact this))
        have hlog_eq : Real.log (Real.log z) - Real.log (Real.log (Real.sqrt z)) = Real.log 2 := by
          rw [Real.log_sqrt (by linarith), Real.log_div (ne_of_gt (Real.log_pos (by linarith))) (by norm_num)]
          ring
        calc ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊, (1 - h p) / p
            ≤ ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊2 * t⌋₊, (1 : ℝ) / p :=
              sum_le_sum fun p _ => div_le_div_of_nonneg_right (by linarith [hh.nonneg p]) (by positivity)
          _ ≤ ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊Real.sqrt z⌋₊, (1 : ℝ) / p :=
              sum_le_sum_of_subset_of_nonneg hsub_sdiff fun _ _ _ => by positivity
          _ = ∑ p ∈ primesLE ⌊z⌋₊, (1 : ℝ) / p - ∑ p ∈ primesLE ⌊Real.sqrt z⌋₊, (1 : ℝ) / p := by
              rw [← sum_sdiff hsub_sz]; ring
          _ ≤ Real.log 2 + 2 * C₂ := by linarith
          _ ≤ B' * (Real.log 3 + 2 * C₂) := by
              have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
              nlinarith
      · have hsub_p : primesLE ⌊z⌋₊ ⊆ primesLE ⌊2 * t⌋₊ :=
          primesLE_mono (Nat.floor_mono hgt.le)
        rw [← sum_sdiff hsub_p, add_sub_cancel_right]
        have h2t_z3 : 2 * t ≤ z ^ 3 := by
          have hyz : y ≤ z := by nlinarith
          calc 2 * t ≤ 2 * z * y := h2t_le
            _ ≤ 2 * z ^ 2 := by nlinarith
            _ ≤ z * z ^ 2 := by nlinarith [sq_nonneg z]
            _ = z ^ 3 := by ring
        have hsub_sdiff : primesLE ⌊2 * t⌋₊ \ primesLE ⌊z⌋₊ ⊆ primesLE ⌊z ^ 3⌋₊ \ primesLE ⌊z⌋₊ :=
          sdiff_subset_sdiff (primesLE_mono (Nat.floor_mono h2t_z3)) Subset.rfl
        have hsub_z3 : primesLE ⌊z⌋₊ ⊆ primesLE ⌊z ^ 3⌋₊ :=
          primesLE_mono (Nat.floor_mono (by nlinarith))
        have hM_z3 := (abs_le.mp (hM2 (z ^ 3) (by nlinarith))).2
        have hM_z := (abs_le.mp (hM2 z (by linarith))).1
        have hlog_eq : Real.log (Real.log (z ^ 3)) - Real.log (Real.log z) = Real.log 3 := by
          rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (ne_of_gt (Real.log_pos (by linarith)))]
          ring
        calc ∑ p ∈ primesLE ⌊2 * t⌋₊ \ primesLE ⌊z⌋₊, (h p - 1) / p
            ≤ ∑ p ∈ primesLE ⌊2 * t⌋₊ \ primesLE ⌊z⌋₊, B' * ((1 : ℝ) / p) := by
              refine sum_le_sum fun p hp => ?_
              have hpp := (mem_primesLE.mp (mem_sdiff.mp hp).1).2
              have hhp : h p ≤ B' := by simpa using hh.prime_pow_le p 1 hpp le_rfl
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = B' * ∑ p ∈ primesLE ⌊2 * t⌋₊ \ primesLE ⌊z⌋₊, (1 : ℝ) / p := (mul_sum _ _ _).symm
          _ ≤ B' * ∑ p ∈ primesLE ⌊z ^ 3⌋₊ \ primesLE ⌊z⌋₊, (1 : ℝ) / p :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum_of_subset_of_nonneg hsub_sdiff fun _ _ _ => by positivity) (by linarith)
          _ = B' * (∑ p ∈ primesLE ⌊z ^ 3⌋₊, (1 : ℝ) / p - ∑ p ∈ primesLE ⌊z⌋₊, (1 : ℝ) / p) := by
              rw [← sum_sdiff hsub_z3]; ring
          _ ≤ B' * (Real.log 3 + 2 * C₂) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc ∑ n ∈ block j, h n / n
        ≤ ∑ n ∈ block j, h n / t := by
          refine sum_le_sum fun n hn => ?_
          exact div_le_div_of_nonneg_left (hh.nonneg n) (by linarith) (mem_filter.mp hn).2.1
      _ = (1 / t) * ∑ n ∈ block j, h n := by rw [mul_sum]; refine sum_congr rfl fun n _ => by ring
      _ ≤ (1 / t) * ∑ n ∈ Icc 1 ⌊2 * t⌋₊, h n :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_2t fun _ _ _ => hh.nonneg _) (by positivity)
      _ ≤ (1 / t) * (C_ms * (2 * t) * Real.exp (∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p)) :=
          mul_le_mul_of_nonneg_left (hms h hh (2 * t) (by linarith)) (by positivity)
      _ = 2 * C_ms * Real.exp (∑ p ∈ primesLE ⌊2 * t⌋₊, (h p - 1) / p) := by field_simp
      _ ≤ 2 * C_ms * (E * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
      _ = 2 * C_ms * E * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p) := by ring
  calc ∑ n ∈ (Icc 1 ⌊z * y⌋₊).filter (fun n : ℕ => z / y ≤ (n : ℝ)), h n / n
      ≤ ∑ n ∈ (range K).biUnion block, h n / n :=
        sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => div_nonneg (hh.nonneg _) (by positivity)
    _ ≤ ∑ j ∈ range K, ∑ n ∈ block j, h n / n := by
        have hbi : ∀ s : Finset ℕ, ∑ n ∈ s.biUnion block, h n / n ≤ ∑ j ∈ s, ∑ n ∈ block j, h n / n := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [biUnion_insert, sum_insert ha]
            have hsu : ∑ n ∈ block a ∪ s.biUnion block, h n / n ≤
                ∑ n ∈ block a, h n / n + ∑ n ∈ s.biUnion block, h n / n := by
              have h1 := Finset.sum_union_inter (s₁ := block a) (s₂ := s.biUnion block) (f := fun n : ℕ => h n / n)
              have h2 : 0 ≤ ∑ n ∈ block a ∩ s.biUnion block, h n / n :=
                sum_nonneg fun _ _ => div_nonneg (hh.nonneg _) (by positivity)
              linarith
            exact hsu.trans (add_le_add le_rfl ih)
        exact hbi (range K)
    _ ≤ ∑ _j ∈ range K, 2 * C_ms * E * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p) :=
        sum_le_sum hblock_le
    _ = (K : ℝ) * (2 * C_ms * E * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p)) := by simp
    _ ≤ (5 * Real.log y) * (2 * C_ms * E * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 10 * C_ms * E * Real.log y * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h p - 1) / p) := by ring

/-! ### Part 4: Theorem 4.1 (`thm:behrend`) and Corollary 4.2 (`cor:behrend`) -/

/-- `(2 / e)^L * √(L + 1) ≤ 4` for all `L ≥ 0`. -/
private lemma two_div_exp_rpow_mul_sqrt_le {L : ℝ} (hL : 0 ≤ L) :
    (2 : ℝ) ^ (L + 1) * Real.exp L ≤ 8 * (Real.exp (2 * L) / Real.sqrt (L + 1)) := by
  have hsq_pos : 0 < Real.sqrt (L + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [mul_div_assoc', le_div_iff₀ hsq_pos]
  -- Need: 2^(L+1) * √(L+1) ≤ 8 * e^L, i.e., √(L+1) ≤ 4 * (e/2)^L
  have h2L : (2 : ℝ) ^ (L + 1) = 2 * Real.exp (L * Real.log 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2) L, mul_comm]
  have h1 : Real.sqrt (L + 1) ≤ 1 + L / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hc : (1 : ℝ) / 4 ≤ 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hexp_ge : 1 + L / 4 ≤ Real.exp (L * (1 - Real.log 2)) := by
    have := Real.add_one_le_exp (L * (1 - Real.log 2))
    nlinarith
  have h2 : 2 * Real.sqrt (L + 1) ≤ 8 * Real.exp (L * (1 - Real.log 2)) := by nlinarith
  calc (2 : ℝ) ^ (L + 1) * Real.exp L * Real.sqrt (L + 1)
      = (2 * Real.sqrt (L + 1)) * Real.exp (L * Real.log 2 + L) := by
        rw [h2L, Real.exp_add]; ring
    _ ≤ (8 * Real.exp (L * (1 - Real.log 2))) * Real.exp (L * Real.log 2 + L) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 8 * Real.exp (2 * L) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 800000 in
/-- **Theorem 4.1 (`thm:behrend` of KLL25)**:
Uniform refinement of Behrend's theorem for bounded multiplicative functions. -/
theorem behrend_theorem {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > 0, ∀ {f : ℕ → ℝ}, IsBoundedMult f B → ∀ {A : Finset ℕ}, IsPrimitive (A : Set ℕ) →
      ∀ {y z : ℝ}, 2 ≤ y → y ≤ z →
        (∀ a ∈ A, z / y ≤ (a : ℝ) ∧ (a : ℝ) ≤ z) →
        ∑ a ∈ A, f a / a ≤
          C * (Real.log y / Real.sqrt (∑ p ∈ primesLE ⌊y⌋₊, f p / p + 1)) *
            Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by
  obtain ⟨c_sq, hc_sq_pos, hsq_ge⟩ := mult_sum_div_sqfree_ge B hB
  obtain ⟨C_d1, hCd1_pos, hdyad1⟩ := sum_div_Icc_dyadic_le (show (1 : ℝ) ≤ 2 * B ^ 2 by nlinarith)
  obtain ⟨C_d2, hCd2_pos, hdyad2⟩ := sum_div_Icc_dyadic_le (show (1 : ℝ) ≤ B ^ 2 by nlinarith)
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  set E₁ := Real.exp (B * (Real.log 2 + 2 * C₂) + C₂)
  set E₂ := Real.exp (4 * B ^ 2 + (2 * B + 1) * (Real.log 3 + 2 * C₂) + C₂)
  set C_big := (C_d1 * E₁ + 8 * C_d2 * E₁ + 9 * E₂) * Real.exp C₂ / c_sq
  refine ⟨C_big, by positivity, fun {f} hf {A} hprim {y z} hy hyz hA => ?_⟩
  set L : ℝ := ∑ p ∈ primesLE ⌊y⌋₊, f p / p
  have hL_nn : 0 ≤ L := sum_nonneg fun p _ => div_nonneg (hf.nonneg p) (by positivity)
  have hL1_pos : 0 < L + 1 := by linarith
  have hly_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set g := behrendUpperMult f
  set h₁ := behrendWeightedMult f y
  have hg : IsBoundedMult g (B ^ 2) := behrendUpperMult_isBoundedMult hf hB
  have hh₁ : IsBoundedMult h₁ (2 * B ^ 2) := behrendWeightedMult_isBoundedMult hf hB y
  -- Define r(n) and R = ∑_{z/y ≤ n ≤ z*y} r(n) / n
  set N_set := (Icc 1 ⌊z * y⌋₊).filter (fun n : ℕ => z / y ≤ (n : ℝ))
  let r (n : ℕ) : ℝ := ∑ a ∈ A.filter (fun a => a ∣ n ∧ Squarefree (n / a)), f a * f (n / a)
  set R : ℝ := ∑ n ∈ N_set, r n / n
  -- Lower bound on R (eq:R lb)
  have hR_lb : c_sq * Real.exp L * ∑ a ∈ A, f a / a ≤ R := by
    have hprod_le : (∑ a ∈ A, f a / a) * ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / m ≤ R := by
      rw [sum_mul]
      simp_rw [mul_sum]
      rw [sum_sigma']
      have hR_eq : R = ∑ s ∈ N_set.sigma (fun n => A.filter (fun a => a ∣ n ∧ Squarefree (n / a))),
          (f s.2 * f (s.1 / s.2)) / (s.1 : ℝ) := by
        simp only [R, r, sum_div, sum_sigma']
      rw [hR_eq]
      let ι : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun s => ⟨s.1 * s.2, s.1⟩
      let G : (Σ _ : ℕ, ℕ) → ℝ := fun t => (f t.2 * f (t.1 / t.2)) / (t.1 : ℝ)
      have hι_mem : ∀ s ∈ A.sigma (fun _ => (Icc 1 ⌊y⌋₊).filter Squarefree),
          ι s ∈ N_set.sigma (fun n => A.filter (fun a => a ∣ n ∧ Squarefree (n / a))) := by
        intro ⟨a, m⟩ hs
        simp only [mem_sigma, mem_filter, mem_Icc, ι, N_set] at hs ⊢
        have ha_pos : 0 < a := hprim.1 a hs.1
        have ha_rng := hA a hs.1
        have hm1 : 1 ≤ m := hs.2.1.1
        have hm_le : (m : ℝ) ≤ y := (Nat.cast_le.mpr hs.2.1.2).trans (Nat.floor_le (by linarith))
        refine ⟨⟨⟨by nlinarith, Nat.le_floor (by push_cast; nlinarith)⟩, ?_⟩, hs.1, dvd_mul_right a m, ?_⟩
        · push_cast; nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
        · rw [Nat.mul_div_cancel_left m ha_pos]; exact hs.2.2
      have hι_inj : Set.InjOn ι ↑(A.sigma (fun _ => (Icc 1 ⌊y⌋₊).filter Squarefree)) := by
        intro ⟨a₁, m₁⟩ h₁ ⟨a₂, m₂⟩ h₂ heq
        simp only [mem_coe, mem_sigma] at h₁ h₂
        simp only [ι, Sigma.mk.inj_iff, heq_eq_eq] at heq
        have ha_eq : a₁ = a₂ := heq.2
        subst ha_eq
        have ha_pos : 0 < a₁ := hprim.1 a₁ h₁.1
        have hm_eq : m₁ = m₂ := Nat.mul_left_cancel ha_pos heq.1
        subst hm_eq; rfl
      have hterm : ∀ s ∈ A.sigma (fun _ => (Icc 1 ⌊y⌋₊).filter Squarefree),
          (f s.1 / s.1) * (f s.2 / s.2) = G (ι s) := by
        intro ⟨a, m⟩ hs
        simp only [mem_sigma] at hs
        have ha_pos : 0 < a := hprim.1 a hs.1
        simp only [G, ι, Nat.mul_div_cancel_left m ha_pos, Nat.cast_mul]
        ring
      calc ∑ s ∈ A.sigma (fun _ => (Icc 1 ⌊y⌋₊).filter Squarefree), (f s.1 / s.1) * (f s.2 / s.2)
          = ∑ s ∈ A.sigma (fun _ => (Icc 1 ⌊y⌋₊).filter Squarefree), G (ι s) :=
            sum_congr rfl hterm
        _ = ∑ t ∈ (A.sigma (fun _ => (Icc 1 ⌊y⌋₊).filter Squarefree)).image ι, G t :=
            (sum_image (f := G) hι_inj).symm
        _ ≤ ∑ t ∈ N_set.sigma (fun n => A.filter (fun a => a ∣ n ∧ Squarefree (n / a))), G t := by
            refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => ?_)
            · obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact hι_mem s hs
            · exact div_nonneg (mul_nonneg (hf.nonneg _) (hf.nonneg _)) (by positivity)
    have hsq := hsq_ge f hf y hy
    have hsumA_nn : 0 ≤ ∑ a ∈ A, f a / a := sum_nonneg fun a _ => div_nonneg (hf.nonneg a) (by positivity)
    calc c_sq * Real.exp L * ∑ a ∈ A, f a / a
        = (∑ a ∈ A, f a / a) * (c_sq * Real.exp L) := by ring
      _ ≤ (∑ a ∈ A, f a / a) * ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Squarefree, f m / m :=
          mul_le_mul_of_nonneg_left hsq hsumA_nn
      _ ≤ R := hprod_le
  -- Upper bound on R via Sperner (eq:from r to r tilde)
  have hR_ub_split : R ≤ (1 / Real.sqrt (L + 1)) * ∑ n ∈ N_set, h₁ n / n +
      (2 : ℝ) ^ (L + 1) * ∑ n ∈ N_set, g n / n := by
    simp only [R, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hn_le : (n : ℝ) ≤ z * y :=
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le (by nlinarith))
    set ωn := (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y ^ 2)).card
    have hr_le : r n ≤ g n * ((A.filter (fun a => a ∣ n ∧ Squarefree (n / a))).card : ℝ) := by
      calc r n = ∑ a ∈ A.filter (fun a => a ∣ n ∧ Squarefree (n / a)), f a * f (n / a) := rfl
        _ ≤ ∑ _a ∈ A.filter (fun a => a ∣ n ∧ Squarefree (n / a)), g n :=
            sum_le_sum fun a ha => mul_le_behrendUpperMult hf hn1 (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
        _ = g n * ((A.filter (fun a => a ∣ n ∧ Squarefree (n / a))).card : ℝ) := by simp [mul_comm]
    have hsperner := sperner_primitive_divisors hprim hy hyz hA hn1 hn_le
    have hcase : (2 : ℝ) ^ ωn / Real.sqrt (max 1 ωn) ≤
        (1 / Real.sqrt (L + 1)) * (2 : ℝ) ^ ωn + (2 : ℝ) ^ (L + 1) := by
      rcases le_or_gt (L + 1) (ωn : ℝ) with hbig | hsmall
      · have h1 : (2 : ℝ) ^ ωn / Real.sqrt (max 1 ωn) ≤ (1 / Real.sqrt (L + 1)) * (2 : ℝ) ^ ωn := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL1_pos)
            (Real.sqrt_le_sqrt (hbig.trans (le_max_right 1 (ωn : ℝ))))
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (L + 1) by positivity]
      · have h1 : (2 : ℝ) ^ ωn / Real.sqrt (max 1 ωn) ≤ (2 : ℝ) ^ (L + 1) := by
          have hsq1 : 1 ≤ Real.sqrt (max (1 : ℝ) (ωn : ℝ)) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
          calc (2 : ℝ) ^ ωn / Real.sqrt (max 1 ωn)
              ≤ (2 : ℝ) ^ ωn / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq1
            _ = (2 : ℝ) ^ (ωn : ℝ) := by rw [div_one, Real.rpow_natCast]
            _ ≤ (2 : ℝ) ^ (L + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsmall.le
        have hnn : 0 ≤ (1 / Real.sqrt (L + 1)) * (2 : ℝ) ^ ωn := by positivity
        linarith
    have hgn_nn : 0 ≤ g n := hg.nonneg n
    have hrn_le : r n ≤ (1 / Real.sqrt (L + 1)) * h₁ n + (2 : ℝ) ^ (L + 1) * g n := by
      calc r n ≤ g n * ((1 / Real.sqrt (L + 1)) * (2 : ℝ) ^ ωn + (2 : ℝ) ^ (L + 1)) :=
            hr_le.trans (mul_le_mul_of_nonneg_left (hsperner.trans hcase) hgn_nn)
        _ = (1 / Real.sqrt (L + 1)) * (g n * (2 : ℝ) ^ ωn) + (2 : ℝ) ^ (L + 1) * g n := by ring
        _ = (1 / Real.sqrt (L + 1)) * h₁ n + (2 : ℝ) ^ (L + 1) * g n := rfl
    calc r n / n ≤ ((1 / Real.sqrt (L + 1)) * h₁ n + (2 : ℝ) ^ (L + 1) * g n) / n :=
          div_le_div_of_nonneg_right hrn_le (by positivity)
      _ = 1 / Real.sqrt (L + 1) * (h₁ n / n) + (2 : ℝ) ^ (L + 1) * (g n / n) := by ring
  -- Bound the two sums over N_set in the two regimes `y^2 ≤ z` vs `z < y^2`
  have hR_ub : R ≤ (C_d1 * E₁ + 8 * C_d2 * E₁ + 9 * E₂) * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
      Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
    have hsub_yz : primesLE ⌊y⌋₊ ⊆ primesLE ⌊z⌋₊ := primesLE_mono (Nat.floor_mono hyz)
    have hMy := abs_le.mp (hM2 y hy)
    rcases le_or_gt (y ^ 2) z with hy2z | hz_lt
    · -- Regime 1: `y^2 ≤ z`, use dyadic summation lemma
      have hsum1 := hdyad1 hh₁ hy hy2z
      have hsum2 := hdyad2 hg hy hy2z
      have hsub_y_y2 : primesLE ⌊y⌋₊ ⊆ primesLE ⌊y ^ 2⌋₊ := primesLE_mono (Nat.floor_mono (by nlinarith))
      have hsub_y2_z : primesLE ⌊y ^ 2⌋₊ ⊆ primesLE ⌊z⌋₊ := primesLE_mono (Nat.floor_mono hy2z)
      have hMy2 := (abs_le.mp (hM2 (y ^ 2) (by nlinarith))).2
      have hlog_y2 : Real.log (Real.log (y ^ 2)) - Real.log (Real.log y) = Real.log 2 := by
        rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hly_pos.ne']; ring
      have hmid_le : ∑ p ∈ primesLE ⌊y ^ 2⌋₊ \ primesLE ⌊y⌋₊, f p / p ≤ B * (Real.log 2 + 2 * C₂) := by
        calc ∑ p ∈ primesLE ⌊y ^ 2⌋₊ \ primesLE ⌊y⌋₊, f p / p
            ≤ ∑ p ∈ primesLE ⌊y ^ 2⌋₊ \ primesLE ⌊y⌋₊, B * ((1 : ℝ) / p) := by
              refine sum_le_sum fun p hp => ?_
              have hpp := (mem_primesLE.mp (mem_sdiff.mp hp).1).2
              have hfp : f p ≤ B := by simpa using hf.prime_pow_le p 1 hpp le_rfl
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hfp (by positivity)
          _ = B * ∑ p ∈ primesLE ⌊y ^ 2⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p := (mul_sum _ _ _).symm
          _ = B * (∑ p ∈ primesLE ⌊y ^ 2⌋₊, (1 : ℝ) / p - ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p) := by
              rw [← sum_sdiff hsub_y_y2]; ring
          _ ≤ B * (Real.log 2 + 2 * C₂) := mul_le_mul_of_nonneg_left (by linarith [hMy.1]) (by linarith)
      have hexp1 : ∑ p ∈ primesLE ⌊z⌋₊, (h₁ p - 1) / p ≤
          2 * L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p - Real.log (Real.log y) +
            (B * (Real.log 2 + 2 * C₂) + C₂) := by
        have hdiff : ∑ p ∈ primesLE ⌊z⌋₊, (h₁ p - 1) / p - ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p =
            ∑ p ∈ primesLE ⌊y ^ 2⌋₊, f p / p := by
          rw [← sum_sub_distrib]
          calc ∑ p ∈ primesLE ⌊z⌋₊, ((h₁ p - 1) / p - (f p - 1) / p)
              = ∑ p ∈ primesLE ⌊z⌋₊, (if (p : ℝ) ≤ y ^ 2 then f p / p else 0) := by
                refine sum_congr rfl fun p hp => ?_
                simp only [h₁, behrendWeightedMult_prime hf y (mem_primesLE.mp hp).2]
                split_ifs <;> ring
            _ = ∑ p ∈ (primesLE ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) ≤ y ^ 2), f p / p := by
                rw [sum_filter]
            _ = ∑ p ∈ primesLE ⌊y ^ 2⌋₊, f p / p := by
                congr 1; ext p; simp only [mem_filter, mem_primesLE]
                exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨Nat.le_floor hle, hp⟩, fun ⟨hle, hp⟩ =>
                  ⟨⟨hle.trans (Nat.floor_mono hy2z), hp⟩, (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))⟩⟩
        have hsplit_f : ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p =
            L - ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p := by
          rw [← sum_sdiff hsub_yz, add_comm]
          congr 1
          simp only [L, sub_div, sum_sub_distrib]
        have hsplit_y2 : ∑ p ∈ primesLE ⌊y ^ 2⌋₊, f p / p =
            L + ∑ p ∈ primesLE ⌊y ^ 2⌋₊ \ primesLE ⌊y⌋₊, f p / p := by
          rw [← sum_sdiff hsub_y_y2, add_comm]
        linarith [hMy.1]
      have hexp2 : ∑ p ∈ primesLE ⌊z⌋₊, (g p - 1) / p ≤
          L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p - Real.log (Real.log y) + C₂ := by
        have hgf : ∑ p ∈ primesLE ⌊z⌋₊, (g p - 1) / p = ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p :=
          sum_congr rfl fun p hp => by simp only [g, behrendUpperMult_prime hf (mem_primesLE.mp hp).2]
        rw [hgf, ← sum_sdiff hsub_yz]
        have hL_eq : ∑ p ∈ primesLE ⌊y⌋₊, (f p - 1) / p = L - ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p := by
          simp only [L, sub_div, sum_sub_distrib]
        linarith [hMy.1]
      have hterm1 : (1 / Real.sqrt (L + 1)) * ∑ n ∈ N_set, h₁ n / n ≤
          C_d1 * E₁ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
            Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        calc (1 / Real.sqrt (L + 1)) * ∑ n ∈ N_set, h₁ n / n
            ≤ (1 / Real.sqrt (L + 1)) * (C_d1 * Real.log y * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (h₁ p - 1) / p)) :=
              mul_le_mul_of_nonneg_left hsum1 (by positivity)
          _ ≤ (1 / Real.sqrt (L + 1)) * (C_d1 * Real.log y *
                Real.exp (2 * L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p -
                  Real.log (Real.log y) + (B * (Real.log 2 + 2 * C₂) + C₂))) := by
              gcongr
          _ = C_d1 * E₁ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
              rw [show 2 * L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p -
                  Real.log (Real.log y) + (B * (Real.log 2 + 2 * C₂) + C₂) =
                  (2 * L) + (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) +
                  (-Real.log (Real.log y)) + (B * (Real.log 2 + 2 * C₂) + C₂) by ring]
              rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hly_pos]
              have hly_ne : Real.log y ≠ 0 := hly_pos.ne'
              simp only [E₁]; field_simp
      have hterm2 : (2 : ℝ) ^ (L + 1) * ∑ n ∈ N_set, g n / n ≤
          8 * C_d2 * E₁ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
            Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        have hE1_ge : Real.exp C₂ ≤ E₁ := Real.exp_le_exp.mpr (by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); nlinarith)
        calc (2 : ℝ) ^ (L + 1) * ∑ n ∈ N_set, g n / n
            ≤ (2 : ℝ) ^ (L + 1) * (C_d2 * Real.log y * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (g p - 1) / p)) :=
              mul_le_mul_of_nonneg_left hsum2 (by positivity)
          _ ≤ (2 : ℝ) ^ (L + 1) * (C_d2 * Real.log y *
                Real.exp (L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p -
                  Real.log (Real.log y) + C₂)) := by gcongr
          _ = C_d2 * Real.exp C₂ * ((2 : ℝ) ^ (L + 1) * Real.exp L) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
              rw [show L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p -
                  Real.log (Real.log y) + C₂ =
                  L + (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) +
                  (-Real.log (Real.log y)) + C₂ by ring]
              rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hly_pos]
              have hly_ne : Real.log y ≠ 0 := hly_pos.ne'
              field_simp
          _ ≤ C_d2 * E₁ * (8 * (Real.exp (2 * L) / Real.sqrt (L + 1))) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hE1_ge hCd2_pos.le)
                (two_div_exp_rpow_mul_sqrt_le hL_nn) (by positivity) (by positivity)
          _ = 8 * C_d2 * E₁ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by ring
      have hnn_e2 : 0 ≤ 9 * E₂ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by positivity
      linarith
    · -- Regime 2: `y ≤ z < y^2`, bound directly via `mult_sum_div_le`
      have hzy_le : z * y ≤ y ^ 3 := by nlinarith
      have hsub_zy_y3 : primesLE ⌊z * y⌋₊ ⊆ primesLE ⌊y ^ 3⌋₊ := primesLE_mono (Nat.floor_mono hzy_le)
      have hsub_y_zy : primesLE ⌊y⌋₊ ⊆ primesLE ⌊z * y⌋₊ := primesLE_mono (Nat.floor_mono (by nlinarith))
      have hsub_y_y3 : primesLE ⌊y⌋₊ ⊆ primesLE ⌊y ^ 3⌋₊ := primesLE_mono (Nat.floor_mono (by nlinarith))
      have hMy3 := (abs_le.mp (hM2 (y ^ 3) (by nlinarith))).2
      have hlog_y3 : Real.log (Real.log (y ^ 3)) - Real.log (Real.log y) = Real.log 3 := by
        rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hly_pos.ne']; ring
      have htail_1p : ∑ p ∈ primesLE ⌊y ^ 3⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p ≤ Real.log 3 + 2 * C₂ := by
        rw [← sum_sdiff hsub_y_y3] at hMy3; linarith [hMy.1]
      have htail_neg : -(Real.log 3 + 2 * C₂) ≤ ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p := by
        have hsub_z_y3 : primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊ ⊆ primesLE ⌊y ^ 3⌋₊ \ primesLE ⌊y⌋₊ :=
          sdiff_subset_sdiff (primesLE_mono (Nat.floor_mono (by nlinarith))) Subset.rfl
        have hle : ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p ≤ Real.log 3 + 2 * C₂ :=
          (sum_le_sum_of_subset_of_nonneg hsub_z_y3 fun _ _ _ => by positivity).trans htail_1p
        have hge : -(∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p) ≤
            ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p := by
          rw [← sum_neg_distrib]
          refine sum_le_sum fun p _ => ?_
          rw [show -((1 : ℝ) / p) = (-1 : ℝ) / p by ring]
          exact div_le_div_of_nonneg_right (by linarith [hf.nonneg p]) (by positivity)
        linarith
      have hsum1_div : ∑ n ∈ N_set, h₁ n / n ≤
          E₂ * Real.exp (2 * L) * Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        have h1 := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n : ℕ => z / y ≤ (n : ℝ)) (Icc 1 ⌊z * y⌋₊)) fun _ _ _ =>
          div_nonneg (hh₁.nonneg _) (by positivity)).trans
          (mult_sum_div_le hh₁ (by positivity) (by nlinarith : (2 : ℝ) ≤ z * y))
        have h2 : ∑ p ∈ primesLE ⌊z * y⌋₊, h₁ p / p ≤ 2 * L + 2 * B * (Real.log 3 + 2 * C₂) := by
          rw [← sum_sdiff hsub_y_zy]
          have hlow : ∑ p ∈ primesLE ⌊y⌋₊, h₁ p / p = 2 * L := by
            rw [mul_sum]
            refine sum_congr rfl fun p hp => ?_
            have hpp := (mem_primesLE.mp hp).2
            have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr (mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))
            simp only [h₁]
            rw [behrendWeightedMult_prime hf y hpp, if_pos (by nlinarith)]; ring
          have hhi : ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, h₁ p / p ≤ 2 * B * (Real.log 3 + 2 * C₂) := by
            calc ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, h₁ p / p
                ≤ ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, (2 * B) * ((1 : ℝ) / p) := by
                  refine sum_le_sum fun p hp => ?_
                  have hpp := (mem_primesLE.mp (mem_sdiff.mp hp).1).2
                  have hfp : f p ≤ B := by simpa using hf.prime_pow_le p 1 hpp le_rfl
                  simp only [h₁]
                  rw [behrendWeightedMult_prime hf y hpp, mul_one_div]
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  split_ifs <;> linarith [hf.nonneg p]
              _ = 2 * B * ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p := (mul_sum _ _ _).symm
              _ ≤ 2 * B * ∑ p ∈ primesLE ⌊y ^ 3⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p :=
                  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
                    (sdiff_subset_sdiff hsub_zy_y3 Subset.rfl) fun _ _ _ => by positivity) (by positivity)
              _ ≤ 2 * B * (Real.log 3 + 2 * C₂) := mul_le_mul_of_nonneg_left htail_1p (by positivity)
          linarith
        calc ∑ n ∈ N_set, h₁ n / n
            ≤ Real.exp (2 * (2 * B ^ 2)) * Real.exp (∑ p ∈ primesLE ⌊z * y⌋₊, h₁ p / p) := h1
          _ ≤ Real.exp (4 * B ^ 2) * Real.exp (2 * L + 2 * B * (Real.log 3 + 2 * C₂)) := by
              rw [show 2 * (2 * B ^ 2) = 4 * B ^ 2 by ring]; gcongr
          _ = Real.exp (4 * B ^ 2 + 2 * B * (Real.log 3 + 2 * C₂)) * Real.exp (2 * L) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ E₂ * Real.exp (2 * L) * Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
              simp only [E₂]
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
      have hsum2_div : ∑ n ∈ N_set, g n / n ≤
          E₂ * Real.exp L * Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        have h1 := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n : ℕ => z / y ≤ (n : ℝ)) (Icc 1 ⌊z * y⌋₊)) fun _ _ _ =>
          div_nonneg (hg.nonneg _) (by positivity)).trans
          (mult_sum_div_le hg (by positivity) (by nlinarith : (2 : ℝ) ≤ z * y))
        have h2 : ∑ p ∈ primesLE ⌊z * y⌋₊, g p / p ≤ L + B * (Real.log 3 + 2 * C₂) := by
          rw [← sum_sdiff hsub_y_zy]
          have hlow : ∑ p ∈ primesLE ⌊y⌋₊, g p / p = L :=
            sum_congr rfl fun p hp => by simp only [g]; rw [behrendUpperMult_prime hf (mem_primesLE.mp hp).2]
          have hhi : ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, g p / p ≤ B * (Real.log 3 + 2 * C₂) := by
            calc ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, g p / p
                ≤ ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, B * ((1 : ℝ) / p) := by
                  refine sum_le_sum fun p hp => ?_
                  have hpp := (mem_primesLE.mp (mem_sdiff.mp hp).1).2
                  simp only [g]
                  rw [behrendUpperMult_prime hf hpp, mul_one_div]
                  exact div_le_div_of_nonneg_right (by simpa using hf.prime_pow_le p 1 hpp le_rfl) (by positivity)
              _ = B * ∑ p ∈ primesLE ⌊z * y⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p := (mul_sum _ _ _).symm
              _ ≤ B * ∑ p ∈ primesLE ⌊y ^ 3⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p :=
                  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
                    (sdiff_subset_sdiff hsub_zy_y3 Subset.rfl) fun _ _ _ => by positivity) (by positivity)
              _ ≤ B * (Real.log 3 + 2 * C₂) := mul_le_mul_of_nonneg_left htail_1p (by positivity)
          linarith
        calc ∑ n ∈ N_set, g n / n
            ≤ Real.exp (2 * B ^ 2) * Real.exp (∑ p ∈ primesLE ⌊z * y⌋₊, g p / p) := h1
          _ ≤ Real.exp (2 * B ^ 2) * Real.exp (L + B * (Real.log 3 + 2 * C₂)) := by gcongr
          _ = Real.exp (2 * B ^ 2 + B * (Real.log 3 + 2 * C₂)) * Real.exp L := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ E₂ * Real.exp L * Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
              simp only [E₂]
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by
                have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
                nlinarith)
      have hterm1 : (1 / Real.sqrt (L + 1)) * ∑ n ∈ N_set, h₁ n / n ≤
          E₂ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
            Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        calc (1 / Real.sqrt (L + 1)) * ∑ n ∈ N_set, h₁ n / n
            ≤ (1 / Real.sqrt (L + 1)) * (E₂ * Real.exp (2 * L) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p)) :=
              mul_le_mul_of_nonneg_left hsum1_div (by positivity)
          _ = E₂ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by ring
      have hterm2 : (2 : ℝ) ^ (L + 1) * ∑ n ∈ N_set, g n / n ≤
          8 * E₂ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
            Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        calc (2 : ℝ) ^ (L + 1) * ∑ n ∈ N_set, g n / n
            ≤ (2 : ℝ) ^ (L + 1) * (E₂ * Real.exp L *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p)) :=
              mul_le_mul_of_nonneg_left hsum2_div (by positivity)
          _ = E₂ * ((2 : ℝ) ^ (L + 1) * Real.exp L) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by ring
          _ ≤ E₂ * (8 * (Real.exp (2 * L) / Real.sqrt (L + 1))) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (two_div_exp_rpow_mul_sqrt_le hL_nn) (by positivity)
          _ = 8 * E₂ * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
                Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by ring
      have hnn_e1 : 0 ≤ (C_d1 * E₁ + 8 * C_d2 * E₁) * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by positivity
      linarith
  -- Combine lower and upper bounds on R
  have hcomb : c_sq * Real.exp L * ∑ a ∈ A, f a / a ≤
      (C_d1 * E₁ + 8 * C_d2 * E₁ + 9 * E₂) * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
        Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) :=
    hR_lb.trans hR_ub
  have hMy_hi := (abs_le.mp (hM2 y hy)).2
  have hsub_yz : primesLE ⌊y⌋₊ ⊆ primesLE ⌊z⌋₊ := primesLE_mono (Nat.floor_mono hyz)
  have hL_rel : L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p ≤
      Real.log (Real.log y) + C₂ + ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p := by
    rw [← sum_sdiff hsub_yz]
    have hL_eq : ∑ p ∈ primesLE ⌊y⌋₊, (f p - 1) / p = L - ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p := by
      simp only [L, sub_div, sum_sub_distrib]
    linarith
  have hdiv_pos : 0 < c_sq * Real.exp L := by positivity
  rw [← le_div_iff₀' hdiv_pos] at hcomb
  calc ∑ a ∈ A, f a / a
      ≤ (C_d1 * E₁ + 8 * C_d2 * E₁ + 9 * E₂) * (Real.exp (2 * L) / Real.sqrt (L + 1)) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) / (c_sq * Real.exp L) := hcomb
    _ = ((C_d1 * E₁ + 8 * C_d2 * E₁ + 9 * E₂) / c_sq) * (1 / Real.sqrt (L + 1)) *
          Real.exp (L + ∑ p ∈ primesLE ⌊z⌋₊ \ primesLE ⌊y⌋₊, (f p - 1) / p) := by
        rw [Real.exp_add, show Real.exp (2 * L) = Real.exp L * Real.exp L by
          rw [← Real.exp_add]; congr 1; ring]
        have heL : Real.exp L ≠ 0 := (Real.exp_pos L).ne'
        field_simp
    _ ≤ ((C_d1 * E₁ + 8 * C_d2 * E₁ + 9 * E₂) / c_sq) * (1 / Real.sqrt (L + 1)) *
          Real.exp (Real.log (Real.log y) + C₂ + ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by gcongr
    _ = C_big * (Real.log y / Real.sqrt (L + 1)) * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hly_pos]
        simp only [C_big]; ring

/-- **Corollary 4.2 (`cor:behrend` of KLL25)**:
Coprime-to-`q` Behrend bound for `1 ≤ f(p) ≤ B`, `q ≤ y^C₀`, `z ≥ y ≥ 3`. -/
theorem behrend_corollary {B C₀ : ℝ} (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀) :
    ∃ K > 0, ∀ {f : ℕ → ℝ}, IsBoundedMult f B → (∀ p : ℕ, p.Prime → 1 ≤ f p) →
      ∀ {A : Finset ℕ}, IsPrimitive (A : Set ℕ) →
      ∀ {y z : ℝ}, 3 ≤ y → y ≤ z →
      (∀ a ∈ A, z / y ≤ (a : ℝ) ∧ (a : ℝ) ≤ z) →
      ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ y ^ C₀ →
        ∑ a ∈ A.filter (fun a => a.Coprime q), f a / a ≤
          K * ((Nat.totient q : ℝ) / q) * (Real.log y / Real.sqrt (Real.log (Real.log y))) *
            Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by
  obtain ⟨C_beh, hCbeh_pos, hbeh⟩ := behrend_theorem hB
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  set D : ℝ := C₂ + B * (2 + C₂ + Real.log (4 * B)) + Real.log (C₀ + 2) / 4 + 1
  have hD_ge1 : 1 ≤ D := by
    have h1 : 0 ≤ Real.log (C₀ + 2) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (4 * B) := Real.log_nonneg (by linarith)
    simp only [D]; nlinarith
  set K_tot : ℝ := C_beh * Real.sqrt (4 * D) * Real.exp (B * (Real.log C₀ + 2 * C₂) + 2)
  refine ⟨K_tot, by positivity, fun {f} hf hf1 {A} hprim {y z} hy hyz hA {q} hq1 hq_le => ?_⟩
  have hy2 : 2 ≤ y := by linarith
  have hly_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hly_gt1 : 1 < Real.log y := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
      _ ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hlly_pos : 0 < Real.log (Real.log y) := Real.log_pos hly_gt1
  -- Multiplicative function `g(a) = f(a) * 1_{gcd(a, q) = 1}`
  let g : ℕ → ℝ := fun a => if a.Coprime q then f a else 0
  have hg : IsBoundedMult g B := {
    nonneg := fun n => by dsimp [g]; split_ifs; exact hf.nonneg n; rfl
    map_zero := by simp [g, hf.map_zero]
    map_one := by simp [g, hf.map_one]
    map_mul_coprime := fun a b hcop => by
      dsimp [g]
      by_cases ha : a.Coprime q <;> by_cases hb : b.Coprime q
      · rw [if_pos (ha.mul_left hb), if_pos ha, if_pos hb, hf.map_mul_coprime a b hcop]
      · have hnot : ¬ (a * b).Coprime q := fun h => hb (Nat.coprime_mul_iff_left.mp h).2
        rw [if_neg hnot, if_pos ha, if_neg hb, mul_zero]
      · have hnot : ¬ (a * b).Coprime q := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
        rw [if_neg hnot, if_neg ha, zero_mul]
      · have hnot : ¬ (a * b).Coprime q := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
        rw [if_neg hnot, if_neg ha, zero_mul]
    prime_pow_le := fun p a hp ha => by
      dsimp [g]; split_ifs
      · exact hf.prime_pow_le p a hp ha
      · linarith
  }
  have hsum_eq : ∑ a ∈ A.filter (fun a => a.Coprime q), f a / a = ∑ a ∈ A, g a / a := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ => by dsimp [g]; split_ifs <;> simp
  rw [hsum_eq]
  have hbeh_app := hbeh hg hprim hy2 hyz hA
  set L_g : ℝ := ∑ p ∈ primesLE ⌊y⌋₊, g p / p
  -- Bound missing primes `p ∣ q, p > y`
  have hmiss : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤
      Real.log C₀ + 2 * C₂ := by
    have hsub_y : primesLE ⌊y⌋₊ ⊆ primesLE ⌊y ^ C₀⌋₊ :=
      primesLE_mono (Nat.floor_mono (by
        calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ C₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hC₀))
    have hsub_q : q.primeFactors.filter (fun p : ℕ => y < (p : ℝ)) ⊆
        primesLE ⌊y ^ C₀⌋₊ \ primesLE ⌊y⌋₊ := by
      intro p hp
      rw [mem_filter, Nat.mem_primeFactors] at hp
      rw [mem_sdiff, mem_primesLE, mem_primesLE]
      refine ⟨⟨Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hp.1.2.1)).trans hq_le), hp.1.1⟩, ?_⟩
      intro ⟨hle, _⟩
      have : (p : ℝ) ≤ y := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
      linarith [hp.2]
    have hMy := (abs_le.mp (hM2 y hy2)).1
    have hyC_ge2 : 2 ≤ y ^ C₀ := hy2.trans (by
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ C₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hC₀)
    have hMyC := (abs_le.mp (hM2 (y ^ C₀) hyC_ge2)).2
    have hlog_yC : Real.log (Real.log (y ^ C₀)) - Real.log (Real.log y) = Real.log C₀ := by
      rw [Real.log_rpow (by linarith), Real.log_mul (by linarith) hly_pos.ne']; ring
    calc ∑ p ∈ q.primeFactors.filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p
        ≤ ∑ p ∈ primesLE ⌊y ^ C₀⌋₊ \ primesLE ⌊y⌋₊, (1 : ℝ) / p :=
          sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ => by positivity
      _ = ∑ p ∈ primesLE ⌊y ^ C₀⌋₊, (1 : ℝ) / p - ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p := by
          rw [← sum_sdiff hsub_y]; ring
      _ ≤ Real.log C₀ + 2 * C₂ := by linarith
  -- Bound `∑_{p ≤ z} (g p - 1)/p`
  have hexp_g : ∑ p ∈ primesLE ⌊z⌋₊, (g p - 1) / p ≤
      ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p - ∑ p ∈ q.primeFactors, (1 : ℝ) / p +
        B * (Real.log C₀ + 2 * C₂) := by
    have hdiff : ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p - ∑ p ∈ primesLE ⌊z⌋₊, (g p - 1) / p =
        ∑ p ∈ (primesLE ⌊z⌋₊).filter (fun p => p ∣ q), f p / p := by
      rw [← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun p hp => ?_
      have hpp := (mem_primesLE.mp hp).2
      by_cases hdvd : p ∣ q
      · have hnc : ¬ p.Coprime q := fun hc => hpp.not_dvd_one (Nat.dvd_gcd dvd_rfl hdvd |>.trans (by rw [hc.gcd_eq_one]))
        simp only [g, if_neg hnc, if_pos hdvd]; ring
      · have hc : p.Coprime q := hpp.coprime_iff_not_dvd.mpr hdvd
        simp only [g, if_pos hc, if_neg hdvd]; ring
    have hge_low : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y), (1 : ℝ) / p ≤
        ∑ p ∈ (primesLE ⌊z⌋₊).filter (fun p => p ∣ q), f p / p := by
      have hsub : q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆
          (primesLE ⌊z⌋₊).filter (fun p => p ∣ q) := by
        intro p hp
        rw [mem_filter, Nat.mem_primeFactors] at hp
        exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨Nat.le_floor (hp.2.trans hyz), hp.1.1⟩, hp.1.2.1⟩
      calc ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y), (1 : ℝ) / p
          ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y), f p / p :=
            sum_le_sum fun p hp => div_le_div_of_nonneg_right
              (hf1 p (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1) (by positivity)
        _ ≤ ∑ p ∈ (primesLE ⌊z⌋₊).filter (fun p => p ∣ q), f p / p :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg (hf.nonneg _) (by positivity)
    have hsplit_q : ∑ p ∈ q.primeFactors, (1 : ℝ) / p =
        ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y), (1 : ℝ) / p +
        ∑ p ∈ q.primeFactors.filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p := by
      rw [← sum_filter_add_sum_filter_not q.primeFactors (fun p : ℕ => (p : ℝ) ≤ y)]
      congr 2; ext p; simp [not_le]
    have hmiss_B : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤
        B * (Real.log C₀ + 2 * C₂) := by
      have h1 : 0 ≤ Real.log C₀ + 2 * C₂ := by have := Real.log_nonneg hC₀; linarith
      nlinarith
    linarith
  -- Relate `exp(-∑_{p∣q} 1/p)` to `φ(q)/q`
  have hphi_ge : Real.exp (-(∑ p ∈ q.primeFactors, (1 : ℝ) / p)) ≤
      Real.exp 2 * ((Nat.totient q : ℝ) / q) := by
    have hphi_eq : ((Nat.totient q : ℝ) / q) = ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / p) := by
      have hqpos : (0 : ℝ) < q := by positivity
      have hrat : (Nat.totient q : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) :=
        Nat.totient_eq_mul_prod_factors q
      have hreal := congrArg (fun x : ℚ => (x : ℝ)) hrat
      push_cast at hreal
      rw [hreal, mul_div_cancel_left₀ _ hqpos.ne']
      refine prod_congr rfl fun p _ => by rw [one_div]
    rw [hphi_eq]
    have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / p) :=
      prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
    rw [← Real.exp_log hprod_pos, ← Real.exp_add, Real.log_prod (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hsq_le : ∑ p ∈ q.primeFactors, 2 * ((1 : ℝ) / p) ^ 2 ≤ 2 := by
      have hsub : q.primeFactors ⊆ primesLE q := fun p hp =>
        mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1,
          (Nat.mem_primeFactors.mp hp).1⟩
      calc ∑ p ∈ q.primeFactors, 2 * ((1 : ℝ) / p) ^ 2
          = 2 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun p _ => by rw [one_div_pow]
        _ ≤ 2 * ∑ p ∈ primesLE q, (1 : ℝ) / (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 2 * 1 := by gcongr; exact sum_prime_inv_sq_le q
        _ = 2 := mul_one 2
    have hlog_ge : ∑ p ∈ q.primeFactors, (-((1 : ℝ) / p) - 2 * ((1 : ℝ) / p) ^ 2) ≤
        ∑ p ∈ q.primeFactors, Real.log (1 - 1 / p) := by
      refine sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      exact (log_one_sub_bounds (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)).1
    rw [sum_sub_distrib, sum_neg_distrib] at hlog_ge
    linarith
  -- Lower bound `L_g + 1 ≥ (1 / (4 * D)) * log log y`
  have hLg_lb : (1 / (4 * D)) * Real.log (Real.log y) ≤ L_g + 1 := by
    have hLg_nn : 0 ≤ L_g := sum_nonneg fun p _ => div_nonneg (hg.nonneg p) (by positivity)
    set u : ℝ := Real.log (Real.log y)
    rcases le_or_gt u (4 * D) with hu_sm | hu_lg
    · have : (1 / (4 * D)) * u ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by linarith)]; exact hu_sm
      linarith
    · have hsub_y : (primesLE ⌊y⌋₊).filter (fun p => p ∣ q) ⊆ q.primeFactors := fun p hp => by
        rw [mem_filter, mem_primesLE] at hp
        exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
      have hLg_ge : ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p - B * ∑ p ∈ q.primeFactors, (1 : ℝ) / p ≤ L_g := by
        have hdiff : ∑ p ∈ primesLE ⌊y⌋₊, f p / p - L_g =
            ∑ p ∈ (primesLE ⌊y⌋₊).filter (fun p => p ∣ q), f p / p := by
          simp only [L_g, ← sum_sub_distrib, sum_filter]
          refine sum_congr rfl fun p hp => ?_
          have hpp := (mem_primesLE.mp hp).2
          by_cases hdvd : p ∣ q
          · have hnc : ¬ p.Coprime q := fun hc => hpp.not_dvd_one (Nat.dvd_gcd dvd_rfl hdvd |>.trans (by rw [hc.gcd_eq_one]))
            simp only [g, if_neg hnc, if_pos hdvd]; ring
          · have hc : p.Coprime q := hpp.coprime_iff_not_dvd.mpr hdvd
            simp only [g, if_pos hc, if_neg hdvd]; ring
        have hf_ge1 : ∑ p ∈ primesLE ⌊y⌋₊, (1 : ℝ) / p ≤ ∑ p ∈ primesLE ⌊y⌋₊, f p / p :=
          sum_le_sum fun p hp => div_le_div_of_nonneg_right (hf1 p (mem_primesLE.mp hp).2) (by positivity)
        have hq_le_B : ∑ p ∈ (primesLE ⌊y⌋₊).filter (fun p => p ∣ q), f p / p ≤
            B * ∑ p ∈ q.primeFactors, (1 : ℝ) / p := by
          calc ∑ p ∈ (primesLE ⌊y⌋₊).filter (fun p => p ∣ q), f p / p
              ≤ ∑ p ∈ (primesLE ⌊y⌋₊).filter (fun p => p ∣ q), B * ((1 : ℝ) / p) := by
                refine sum_le_sum fun p hp => ?_
                have hpp := (mem_primesLE.mp (mem_filter.mp hp).1).2
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right (by simpa using hf.prime_pow_le p 1 hpp le_rfl) (by positivity)
            _ = B * ∑ p ∈ (primesLE ⌊y⌋₊).filter (fun p => p ∣ q), (1 : ℝ) / p := (mul_sum _ _ _).symm
            _ ≤ B * ∑ p ∈ q.primeFactors, (1 : ℝ) / p :=
                mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_y fun _ _ _ => by positivity) (by linarith)
        linarith
      have hyC_ge3 : 3 ≤ y ^ C₀ := hy.trans (by
        calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
          _ ≤ y ^ C₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hC₀)
      have hpf_q := sum_inv_p_primeFactors_le hq1 hyC_ge3 hq_le
      have harg_ge2 : 2 ≤ Real.log (y ^ C₀) + 2 := by
        have : 0 ≤ Real.log (y ^ C₀) := Real.log_nonneg (by linarith)
        linarith
      have hM_arg := (abs_le.mp (hM2 (Real.log (y ^ C₀) + 2) harg_ge2)).2
      have hlog_arg : Real.log (Real.log (y ^ C₀) + 2) ≤ Real.log (C₀ + 2) + u := by
        have hle : Real.log (y ^ C₀) + 2 ≤ (C₀ + 2) * Real.log y := by
          rw [Real.log_rpow (by linarith)]
          nlinarith
        calc Real.log (Real.log (y ^ C₀) + 2)
            ≤ Real.log ((C₀ + 2) * Real.log y) := Real.log_le_log (by linarith) hle
          _ = Real.log (C₀ + 2) + u := Real.log_mul (by linarith) hly_pos.ne'
      have hlog_log_arg : Real.log (Real.log (Real.log (y ^ C₀) + 2)) ≤
          (Real.log (C₀ + 2) + u) / (4 * B) + Real.log (4 * B) := by
        have hpos_in : 0 < Real.log (Real.log (y ^ C₀) + 2) :=
          Real.log_pos (by linarith [Real.log_pos (by linarith : (1 : ℝ) < y ^ C₀)])
        have hpos_sum : 0 < Real.log (C₀ + 2) + u := by
          have : 0 ≤ Real.log (C₀ + 2) := Real.log_nonneg (by linarith)
          linarith
        have h1 : Real.log (Real.log (C₀ + 2) + u) ≤
            (Real.log (C₀ + 2) + u) / (4 * B) + Real.log (4 * B) := by
          have hdiv : Real.log ((Real.log (C₀ + 2) + u) / (4 * B)) ≤ (Real.log (C₀ + 2) + u) / (4 * B) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          rw [Real.log_div hpos_sum.ne' (by positivity)] at hdiv
          linarith
        exact (Real.log_le_log hpos_in hlog_arg).trans h1
      have hB_pf : B * ∑ p ∈ q.primeFactors, (1 : ℝ) / p ≤
          u / 4 + B * (2 + C₂ + Real.log (4 * B)) + Real.log (C₀ + 2) / 4 := by
        have h1 : ∑ p ∈ q.primeFactors, (1 : ℝ) / p ≤
            (Real.log (C₀ + 2) + u) / (4 * B) + Real.log (4 * B) + C₂ + 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ B)
        have hBne : B ≠ 0 := by linarith
        have h3 : B * ((Real.log (C₀ + 2) + u) / (4 * B) + Real.log (4 * B) + C₂ + 2) =
            u / 4 + B * (2 + C₂ + Real.log (4 * B)) + Real.log (C₀ + 2) / 4 := by
          field_simp; ring
        linarith
      have hMy_lo := (abs_le.mp (hM2 y hy2)).1
      have hLg_34 : (3 / 4) * u - D + 1 ≤ L_g + 1 := by
        simp only [D]; linarith
      have hhalf : (1 / (4 * D)) * u ≤ (3 / 4) * u - D + 1 := by
        have h1 : (1 / (4 * D)) * u ≤ (1 / 2) * u := by
          refine mul_le_mul_of_nonneg_right ?_ hlly_pos.le
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      linarith
  -- Combine `hbeh_app`, `hexp_g`, `hphi_ge`, `hLg_lb`
  have hsqrt_le : 1 / Real.sqrt (L_g + 1) ≤ Real.sqrt (4 * D) / Real.sqrt (Real.log (Real.log y)) := by
    have h1 : Real.sqrt (Real.log (Real.log y)) / Real.sqrt (4 * D) ≤ Real.sqrt (L_g + 1) := by
      rw [← Real.sqrt_div hlly_pos.le, show Real.log (Real.log y) / (4 * D) = (1 / (4 * D)) * Real.log (Real.log y) by ring]
      exact Real.sqrt_le_sqrt hLg_lb
    have hpos1 : 0 < Real.sqrt (L_g + 1) := Real.sqrt_pos.mpr (by
      have : 0 ≤ L_g := sum_nonneg fun p _ => div_nonneg (hg.nonneg p) (by positivity); linarith)
    have hpos2 : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr hlly_pos
    have hpos3 : 0 < Real.sqrt (4 * D) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hpos1 hpos2]
    rw [div_le_iff₀ hpos3] at h1
    linarith
  calc ∑ a ∈ A, g a / a
      ≤ C_beh * (Real.log y / Real.sqrt (L_g + 1)) * Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (g p - 1) / p) := hbeh_app
    _ ≤ C_beh * (Real.log y * (Real.sqrt (4 * D) / Real.sqrt (Real.log (Real.log y)))) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p - ∑ p ∈ q.primeFactors, (1 : ℝ) / p +
            B * (Real.log C₀ + 2 * C₂)) := by
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr hexp_g) (by positivity) (by positivity)
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hly_pos.le) hCbeh_pos.le
    _ = C_beh * Real.sqrt (4 * D) * Real.exp (B * (Real.log C₀ + 2 * C₂)) *
          Real.exp (-(∑ p ∈ q.primeFactors, (1 : ℝ) / p)) *
          (Real.log y / Real.sqrt (Real.log (Real.log y))) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by
        rw [show ∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p - ∑ p ∈ q.primeFactors, (1 : ℝ) / p +
            B * (Real.log C₀ + 2 * C₂) =
            (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) + (-(∑ p ∈ q.primeFactors, (1 : ℝ) / p)) +
            (B * (Real.log C₀ + 2 * C₂)) by ring]
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ C_beh * Real.sqrt (4 * D) * Real.exp (B * (Real.log C₀ + 2 * C₂)) *
          (Real.exp 2 * ((Nat.totient q : ℝ) / q)) *
          (Real.log y / Real.sqrt (Real.log (Real.log y))) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by gcongr
    _ = K_tot * ((Nat.totient q : ℝ) / q) * (Real.log y / Real.sqrt (Real.log (Real.log y))) *
          Real.exp (∑ p ∈ primesLE ⌊z⌋₊, (f p - 1) / p) := by
        simp only [K_tot, Real.exp_add]; ring

end Erdos143
