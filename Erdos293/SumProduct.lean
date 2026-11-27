import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic

open Finset Nat

namespace Erdos293

/-!
# Hart–Iosevich Sum-Product Lemma and Good Primes

This file proves:
1. `hart_iosevich`: If `p` is prime and `A ⊆ (ZMod p) \ {0}` satisfies `p ^ 3 ≤ A.card ^ 4`,
   then for every `t ≠ 0` in `ZMod p`, there exist `u₁, v₁, u₂, v₂ ∈ A` with
   `u₁ * v₁ + u₂ * v₂ = t` (elementary Cauchy–Schwarz / incidence proof in `F_p^2`).
2. `card_divisors_primorial`: `(primorial y).divisors.card = 2 ^ Nat.primeCounting y`.
3. `bad_primes_card_le`: Almost all primes `p ≤ x` are `y`-good (Lemma `lem-prime` in
   Bloom–van Doorn).
-/

/-! ### Hart–Iosevich Sum-Product Lemma in `ZMod p` -/

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i j, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) := fun i j => by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  linarith

section HartIosevich

variable {p : ℕ} [Fact p.Prime]

private lemma card_dot_eq (u : ZMod p × ZMod p) (hu1 : u.1 ≠ 0) (t : ZMod p) :
    (univ.filter fun v : ZMod p × ZMod p => u.1 * v.1 + u.2 * v.2 = t).card = p := by
  have hbij : (univ.filter fun v : ZMod p × ZMod p => u.1 * v.1 + u.2 * v.2 = t).card =
      (univ : Finset (ZMod p)).card := by
    refine Finset.card_bij (fun v _ => v.2) (fun _ _ => mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ h2
      simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
      have h1 : u.1 * v₁.1 = u.1 * v₂.1 := by
        rw [h2] at hv₁
        exact add_right_cancel (hv₁.trans hv₂.symm)
      exact Prod.ext (mul_left_cancel₀ hu1 h1) h2
    · intro y _
      refine ⟨(u.1⁻¹ * (t - u.2 * y), y), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← mul_assoc, mul_inv_cancel₀ hu1, one_mul, sub_add_cancel]
  rw [hbij, Finset.card_univ, ZMod.card]

private lemma card_dot_eq_both_collinear {u u' : ZMod p × ZMod p}
    (hu1 : u.1 ≠ 0) (hne : u ≠ u') (hdet : u.1 * u'.2 - u.2 * u'.1 = 0)
    {t : ZMod p} (ht : t ≠ 0) :
    (univ.filter fun v : ZMod p × ZMod p =>
      u.1 * v.1 + u.2 * v.2 = t ∧ u'.1 * v.1 + u'.2 * v.2 = t).card = 0 := by
  rw [Finset.card_eq_zero, filter_eq_empty_iff]
  intro v _ ⟨h1, h2⟩
  have hdet' : u.1 * u'.2 = u.2 * u'.1 := sub_eq_zero.mp hdet
  have h3 : u'.1 * (u.1 * v.1 + u.2 * v.2) = u.1 * (u'.1 * v.1 + u'.2 * v.2) := by
    calc u'.1 * (u.1 * v.1 + u.2 * v.2)
        = u.1 * u'.1 * v.1 + (u.2 * u'.1) * v.2 := by ring
      _ = u.1 * u'.1 * v.1 + (u.1 * u'.2) * v.2 := by rw [hdet']
      _ = u.1 * (u'.1 * v.1 + u'.2 * v.2) := by ring
  rw [h1, h2] at h3
  have hu1_eq : u'.1 = u.1 := mul_right_cancel₀ ht h3
  have hu2_eq : u'.2 = u.2 := by
    rw [hu1_eq] at hdet'
    exact mul_left_cancel₀ hu1 (hdet'.trans (mul_comm _ _))
  exact hne (Prod.ext hu1_eq.symm hu2_eq.symm)

private lemma card_dot_eq_both_indep {u u' : ZMod p × ZMod p}
    (hdet : u.1 * u'.2 - u.2 * u'.1 ≠ 0) (t : ZMod p) :
    (univ.filter fun v : ZMod p × ZMod p =>
      u.1 * v.1 + u.2 * v.2 = t ∧ u'.1 * v.1 + u'.2 * v.2 = t).card = 1 := by
  set d := u.1 * u'.2 - u.2 * u'.1
  set v0 : ZMod p × ZMod p := (d⁻¹ * (t * (u'.2 - u.2)), d⁻¹ * (t * (u.1 - u'.1)))
  have hsub : (univ.filter fun v : ZMod p × ZMod p =>
      u.1 * v.1 + u.2 * v.2 = t ∧ u'.1 * v.1 + u'.2 * v.2 = t) = {v0} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hv1 : d * v.1 = t * (u'.2 - u.2) := by
        calc d * v.1 = u'.2 * (u.1 * v.1 + u.2 * v.2) - u.2 * (u'.1 * v.1 + u'.2 * v.2) := by
              simp only [d]; ring
          _ = u'.2 * t - u.2 * t := by rw [h1, h2]
          _ = t * (u'.2 - u.2) := by ring
      have hv2 : d * v.2 = t * (u.1 - u'.1) := by
        calc d * v.2 = u.1 * (u'.1 * v.1 + u'.2 * v.2) - u'.1 * (u.1 * v.1 + u.2 * v.2) := by
              simp only [d]; ring
          _ = u.1 * t - u'.1 * t := by rw [h2, h1]
          _ = t * (u.1 - u'.1) := by ring
      refine Prod.ext ?_ ?_
      · dsimp only [v0]
        rw [← hv1, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
      · dsimp only [v0]
        rw [← hv2, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
    · rintro rfl
      constructor
      · calc u.1 * (d⁻¹ * (t * (u'.2 - u.2))) + u.2 * (d⁻¹ * (t * (u.1 - u'.1)))
            = d⁻¹ * (d * t) := by simp only [d]; ring
          _ = t := by rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
      · calc u'.1 * (d⁻¹ * (t * (u'.2 - u.2))) + u'.2 * (d⁻¹ * (t * (u.1 - u'.1)))
            = d⁻¹ * (d * t) := by simp only [d]; ring
          _ = t := by rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  rw [hsub, card_singleton]

/-- Elementary Hart–Iosevich sum-product lemma in `ZMod p`: if `0 ∉ A` and `p ^ 3 ≤ A.card ^ 4`,
then every nonzero `t ∈ ZMod p` lies in `A * A + A * A`. -/
theorem hart_iosevich (A : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ A)
    (hcard : p ^ 3 ≤ A.card ^ 4) {t : ZMod p} (ht : t ≠ 0) :
    ∃ u₁ ∈ A, ∃ v₁ ∈ A, ∃ u₂ ∈ A, ∃ v₂ ∈ A, u₁ * v₁ + u₂ * v₂ = t := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  set P : Finset (ZMod p × ZMod p) := A ×ˢ A
  have hP_card : P.card = A.card * A.card := card_product A A
  have hP_pos : 0 < P.card := by
    have hA_pos : 0 < A.card := by
      by_contra h
      have hA0 : A.card = 0 := by omega
      rw [hA0] at hcard
      have := (Fact.out : p.Prime).pos
      have : 0 < p ^ 3 := pow_pos this 3
      omega
    rw [hP_card]; exact Nat.mul_pos hA_pos hA_pos
  have hP_u1 : ∀ u ∈ P, u.1 ≠ 0 := fun u hu heq => h0 (heq ▸ (mem_product.mp hu).1)
  let ind : (ZMod p × ZMod p) → (ZMod p × ZMod p) → ℝ :=
    fun u v => if u.1 * v.1 + u.2 * v.2 = t then 1 else 0
  let f : (ZMod p × ZMod p) → (ZMod p × ZMod p) → ℝ :=
    fun u v => ind u v - (1 : ℝ) / p
  let I : ℝ := ∑ u ∈ P, ∑ v ∈ P, ind u v
  have hcov : ∀ u ∈ P, ∀ u' ∈ P,
      (∑ v : ZMod p × ZMod p, f u v * f u' v) ≤ if u = u' then (p : ℝ) - 1 else 0 := by
    intro u hu u' hu'
    have h1 : ∑ v : ZMod p × ZMod p, ind u v = (p : ℝ) := by
      simp only [ind, sum_boole]
      exact_mod_cast card_dot_eq u (hP_u1 u hu) t
    have h2 : ∑ v : ZMod p × ZMod p, ind u' v = (p : ℝ) := by
      simp only [ind, sum_boole]
      exact_mod_cast card_dot_eq u' (hP_u1 u' hu') t
    have htot : ∑ _v : ZMod p × ZMod p, (1 : ℝ) = (p : ℝ) ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, sq]
    have hexpand : ∑ v : ZMod p × ZMod p, f u v * f u' v =
        (∑ v : ZMod p × ZMod p, ind u v * ind u' v) - 1 := by
      have hlin : ∀ v : ZMod p × ZMod p,
          f u v * f u' v = ind u v * ind u' v - (1 / (p : ℝ)) * ind u v -
            (1 / (p : ℝ)) * ind u' v + (1 / (p : ℝ)) ^ 2 * 1 := by
        intro v; simp only [f]; ring
      simp_rw [hlin, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, htot]
      field_simp [hp_ne]
      ring
    rw [hexpand]
    have hboth : ∑ v : ZMod p × ZMod p, ind u v * ind u' v =
        ((univ.filter fun v : ZMod p × ZMod p =>
          u.1 * v.1 + u.2 * v.2 = t ∧ u'.1 * v.1 + u'.2 * v.2 = t).card : ℝ) := by
      have hite : ∀ v : ZMod p × ZMod p, ind u v * ind u' v =
          if u.1 * v.1 + u.2 * v.2 = t ∧ u'.1 * v.1 + u'.2 * v.2 = t then 1 else 0 := by
        intro v; simp only [ind]; split_ifs <;> simp_all
      simp_rw [hite, sum_boole]
    rw [hboth]
    split_ifs with heq
    · subst heq
      have hsame : (univ.filter fun v : ZMod p × ZMod p =>
          u.1 * v.1 + u.2 * v.2 = t ∧ u.1 * v.1 + u.2 * v.2 = t).card = p := by
        simpa [and_self] using card_dot_eq u (hP_u1 u hu) t
      rw [hsame]
    · by_cases hdet : u.1 * u'.2 - u.2 * u'.1 = 0
      · rw [card_dot_eq_both_collinear (hP_u1 u hu) heq hdet ht]; norm_num
      · rw [card_dot_eq_both_indep hdet t]; norm_num
  have hI_diff : I - (P.card : ℝ) ^ 2 / p = ∑ v ∈ P, ∑ u ∈ P, f u v := by
    simp only [I, f, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [sum_comm]
    ring
  have hCS : (I - (P.card : ℝ) ^ 2 / p) ^ 2 ≤ (P.card : ℝ) * ((p : ℝ) - 1) * P.card := by
    calc (I - (P.card : ℝ) ^ 2 / p) ^ 2
        = (∑ v ∈ P, ∑ u ∈ P, f u v) ^ 2 := by rw [hI_diff]
      _ ≤ (P.card : ℝ) * ∑ v ∈ P, (∑ u ∈ P, f u v) ^ 2 := sq_sum_le_card_mul_sum_sq' P _
      _ ≤ (P.card : ℝ) * ∑ v : ZMod p × ZMod p, (∑ u ∈ P, f u v) ^ 2 := by
          gcongr
          exact subset_univ P
      _ = (P.card : ℝ) * ∑ u ∈ P, ∑ u' ∈ P, ∑ v : ZMod p × ZMod p, f u v * f u' v := by
          congr 1
          simp_rw [sq, sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
      _ ≤ (P.card : ℝ) * ∑ u ∈ P, ∑ u' ∈ P, (if u = u' then (p : ℝ) - 1 else 0) := by
          gcongr with u hu u' hu'
          exact hcov u hu u' hu'
      _ = (P.card : ℝ) * ((p : ℝ) - 1) * P.card := by
          have : ∑ u ∈ P, ∑ u' ∈ P, (if u = u' then (p : ℝ) - 1 else 0) =
              (P.card : ℝ) * ((p : ℝ) - 1) := by
            trans ∑ u ∈ P, ((p : ℝ) - 1)
            · refine sum_congr rfl fun u hu => ?_
              simp [hu]
            · simp; ring
          rw [this]; ring
  have hP_sq_ge : (p : ℝ) ^ 3 ≤ (P.card : ℝ) ^ 2 := by
    have : p ^ 3 ≤ P.card ^ 2 := by rw [hP_card]; linarith [show (A.card * A.card) ^ 2 = A.card ^ 4 by ring]
    exact_mod_cast this
  have hI_pos : 0 < I := by
    by_contra hle
    push Not at hle
    have hI_nonneg : 0 ≤ I := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by simp only [ind]; split_ifs <;> norm_num
    have hI0 : I = 0 := le_antisymm hle hI_nonneg
    rw [hI0, zero_sub, neg_sq] at hCS
    have hlt : (P.card : ℝ) * ((p : ℝ) - 1) * P.card < ((P.card : ℝ) ^ 2 / p) ^ 2 := by
      have hP_rpos : (0 : ℝ) < P.card := by exact_mod_cast hP_pos
      have h1 : (P.card : ℝ) ^ 2 * (p - 1) < (P.card : ℝ) ^ 2 * p := by nlinarith
      have h2 : (P.card : ℝ) ^ 2 * p ≤ (P.card : ℝ) ^ 4 / p ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hp_pos)]
        nlinarith [hP_sq_ge]
      have h3 : ((P.card : ℝ) ^ 2 / p) ^ 2 = (P.card : ℝ) ^ 4 / p ^ 2 := by ring
      linarith
    linarith
  have hex_u : ∃ u ∈ P, 0 < ∑ v ∈ P, ind u v := by
    by_contra hall
    push Not at hall
    have : I ≤ 0 := sum_nonpos hall
    linarith
  obtain ⟨u, hu, hu_pos⟩ := hex_u
  have hex_v : ∃ v ∈ P, 0 < ind u v := by
    by_contra hall
    push Not at hall
    have : ∑ v ∈ P, ind u v ≤ 0 := sum_nonpos hall
    linarith
  obtain ⟨v, hv, hv_pos⟩ := hex_v
  have heq : u.1 * v.1 + u.2 * v.2 = t := by
    by_contra hne
    simp [ind, hne] at hv_pos
  exact ⟨u.1, (mem_product.mp hu).1, v.1, (mem_product.mp hv).1,
         u.2, (mem_product.mp hu).2, v.2, (mem_product.mp hv).2, heq⟩

end HartIosevich

/-! ### Good Primes and Double-Counting Bad Primes (`lem-prime`) -/

/-- A prime `p` is `y`-good if there exist squarefree `y`-smooth integers `u₁, v₁, u₂, v₂`
(i.e. divisors of `primorial y`) such that `p ∣ u₁ * v₁ + u₂ * v₂ + 1`. -/
def IsGoodPrime (y p : ℕ) : Prop :=
  ∃ u₁ ∈ (primorial y).divisors, ∃ v₁ ∈ (primorial y).divisors,
  ∃ u₂ ∈ (primorial y).divisors, ∃ v₂ ∈ (primorial y).divisors,
    p ∣ u₁ * v₁ + u₂ * v₂ + 1

instance (y p : ℕ) : Decidable (IsGoodPrime y p) := by
  unfold IsGoodPrime
  infer_instance

/-- The number of divisors of `primorial y` is `2 ^ π(y)`. -/
theorem card_divisors_primorial (y : ℕ) :
    (primorial y).divisors.card = 2 ^ Nat.primeCounting y := by
  have hsq : Squarefree (primorial y) := squarefree_primorial y
  have hne : primorial y ≠ 0 := primorial_ne_zero y
  have hcard : (primorial y).divisors.card = (primorial y).primeFactors.powerset.card := by
    refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
    · intro d hd
      rw [mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hne
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsq1 : Squarefree d₁ := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁)
      have hsq2 : Squarefree d₂ := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂)
      rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
    · intro s hs
      rw [mem_powerset] at hs
      refine ⟨∏ p ∈ s, p, ?_, ?_⟩
      · rw [Nat.mem_divisors]
        refine ⟨?_, hne⟩
        calc ∏ p ∈ s, p ∣ ∏ p ∈ (primorial y).primeFactors, p :=
              Finset.prod_dvd_prod_of_subset _ _ _ hs
          _ = primorial y := Nat.prod_primeFactors_of_squarefree hsq
      · exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
  rw [hcard, card_powerset, primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]

/-- Every positive integer `d ≤ 4 ^ y` has at most `2 * y` distinct prime factors. -/
private lemma card_primeFactors_le_two_mul {d y : ℕ} (hd : 0 < d) (hle : d ≤ 4 ^ y) :
    d.primeFactors.card ≤ 2 * y := by
  have h2 : 2 ^ d.primeFactors.card ≤ 2 ^ (2 * y) := by
    calc 2 ^ d.primeFactors.card
        = ∏ _p ∈ d.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ d.primeFactors, p :=
          prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
      _ ≤ 4 ^ y := hle
      _ = 2 ^ (2 * y) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2

/-- Almost all primes `p ≤ x` are `y`-good (Lemma `lem-prime` in Bloom–van Doorn):
if `x ^ 3 ≤ R ^ 4` and `2 * R ≤ 2 ^ π(y)`, then at most `4 * R * y` primes `p ∈ (y, x]`
fail to be `y`-good. -/
theorem bad_primes_card_le (y x R : ℕ)
    (hR : x ^ 3 ≤ R ^ 4) (hA : 2 * R ≤ 2 ^ Nat.primeCounting y) :
    ((Nat.primesLE x).filter (fun p => y < p ∧ ¬ IsGoodPrime y p)).card ≤ 4 * R * y := by
  set A : Finset ℕ := (primorial y).divisors
  have hA_card : A.card = 2 ^ Nat.primeCounting y := card_divisors_primorial y
  set Q : Finset ℕ := (Nat.primesLE x).filter (fun p => y < p ∧ ¬ IsGoodPrime y p)
  have hQ_small : ∀ p ∈ Q, (A.image (fun a : ℕ => (a : ZMod p))).card < R := by
    intro p hp
    simp only [Q, mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨hpx, hp_prime⟩, hyp, hnotgood⟩ := hp
    have : Fact p.Prime := ⟨hp_prime⟩
    by_contra hge
    push Not at hge
    set Ap : Finset (ZMod p) := A.image (fun a : ℕ => (a : ZMod p))
    have h0 : (0 : ZMod p) ∉ Ap := by
      rw [mem_image]
      rintro ⟨a, haA, ha0⟩
      have hp_dvd_a : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
      have ha_dvd : a ∣ primorial y := Nat.dvd_of_mem_divisors haA
      have hp_le_y : p ≤ y := hp_prime.dvd_primorial_iff.mp (dvd_trans hp_dvd_a ha_dvd)
      omega
    have hcard_p : p ^ 3 ≤ Ap.card ^ 4 := by
      calc p ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hpx 3
        _ ≤ R ^ 4 := hR
        _ ≤ Ap.card ^ 4 := Nat.pow_le_pow_left hge 4
    have hm1_ne : (-1 : ZMod p) ≠ 0 := by
      intro h
      have h1 : (1 : ZMod p) = 0 := neg_eq_zero.mp h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) h1
    obtain ⟨u₁', hu₁', v₁', hv₁', u₂', hu₂', v₂', hv₂', heq⟩ :=
      hart_iosevich Ap h0 hcard_p hm1_ne
    obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hu₁'
    obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hv₁'
    obtain ⟨u₂, hu₂, rfl⟩ := mem_image.mp hu₂'
    obtain ⟨v₂, hv₂, rfl⟩ := mem_image.mp hv₂'
    have hdvd : p ∣ u₁ * v₁ + u₂ * v₂ + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [heq]; ring
    exact hnotgood ⟨u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂, hdvd⟩
  let coll : ℕ → Finset (ℕ × ℕ) :=
    fun p => (A ×ˢ A).filter fun ab => ab.1 ≠ ab.2 ∧ (ab.1 : ZMod p) = (ab.2 : ZMod p)
  have hupper : ∑ p ∈ Q, (coll p).card ≤ A.card * A.card * (2 * y) := by
    calc ∑ p ∈ Q, (coll p).card
        = ∑ p ∈ Q, ∑ ab ∈ A ×ˢ A, if ab.1 ≠ ab.2 ∧ (ab.1 : ZMod p) = (ab.2 : ZMod p) then 1 else 0 := by
          refine sum_congr rfl fun p _ => ?_
          rw [card_filter]
      _ = ∑ ab ∈ A ×ˢ A, ∑ p ∈ Q, if ab.1 ≠ ab.2 ∧ (ab.1 : ZMod p) = (ab.2 : ZMod p) then 1 else 0 :=
          sum_comm
      _ ≤ ∑ _ab ∈ A ×ˢ A, (2 * y) := by
          refine sum_le_sum fun ab hab => ?_
          by_cases hne : ab.1 = ab.2
          · simp [hne]
          · simp only [hne, ne_eq, not_false_eq_true, true_and]
            rw [← card_filter]
            set d : ℕ := (ab.1 - ab.2) + (ab.2 - ab.1)
            have hd_pos : 0 < d := by dsimp only [d]; omega
            have hd_le : d ≤ 4 ^ y := by
              have h1 : ab.1 ≤ primorial y := Nat.le_of_dvd (primorial_pos y) (Nat.dvd_of_mem_divisors (mem_product.mp hab).1)
              have h2 : ab.2 ≤ primorial y := Nat.le_of_dvd (primorial_pos y) (Nat.dvd_of_mem_divisors (mem_product.mp hab).2)
              have h3 : d ≤ primorial y := by dsimp only [d]; omega
              exact h3.trans (primorial_le_four_pow y)
            have hsub : Q.filter (fun p => (ab.1 : ZMod p) = (ab.2 : ZMod p)) ⊆ d.primeFactors := by
              intro p hp
              simp only [mem_filter, Q, Nat.mem_primesLE] at hp
              refine Nat.mem_primeFactors.mpr ⟨hp.1.1.2, ?_, hd_pos.ne'⟩
              have hmod : ab.1 ≡ ab.2 [MOD p] := (ZMod.natCast_eq_natCast_iff ab.1 ab.2 p).mp hp.2
              dsimp only [d]
              rcases le_total ab.1 ab.2 with hle | hle
              · rw [Nat.sub_eq_zero_of_le hle, zero_add]
                exact (Nat.modEq_iff_dvd' hle).mp hmod
              · rw [Nat.sub_eq_zero_of_le hle, add_zero]
                exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
            exact (card_le_card hsub).trans (card_primeFactors_le_two_mul hd_pos hd_le)
      _ = A.card * A.card * (2 * y) := by rw [sum_const, card_product, smul_eq_mul]
  have hlower_each : ∀ p ∈ Q, A.card * A.card ≤ 2 * R * (coll p).card := by
    intro p hp
    set Ap : Finset (ZMod p) := A.image (fun a : ℕ => (a : ZMod p))
    have hAp_le : Ap.card ≤ R := le_of_lt (hQ_small p hp)
    let fib : ZMod p → ℕ := fun r => (A.filter fun a : ℕ => (a : ZMod p) = r).card
    have hsum_fib : ∑ r ∈ Ap, fib r = A.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun a : ℕ => (a : ZMod p)) (s := A) (t := Ap)
        (fun a ha => mem_image_of_mem _ ha)
      exact h.symm
    have hsum_sq : ∑ r ∈ Ap, (fib r) ^ 2 = ((A ×ˢ A).filter fun ab => (ab.1 : ZMod p) = (ab.2 : ZMod p)).card := by
      have h1 : ∀ r ∈ Ap, (fib r) ^ 2 = ((A ×ˢ A).filter fun ab => (ab.1 : ZMod p) = r ∧ (ab.2 : ZMod p) = r).card := by
        intro r _
        have hprod : (A.filter fun a : ℕ => (a : ZMod p) = r) ×ˢ (A.filter fun a : ℕ => (a : ZMod p) = r) =
            (A ×ˢ A).filter fun ab => (ab.1 : ZMod p) = r ∧ (ab.2 : ZMod p) = r := by
          ext ⟨a, b⟩; simp [and_assoc, and_left_comm]
        rw [← hprod, card_product, sq]
      rw [sum_congr rfl h1, ← card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [mem_biUnion, mem_filter, mem_product, Ap, mem_image]
        constructor
        · rintro ⟨r, _, hab, h1, h2⟩; exact ⟨hab, h1.trans h2.symm⟩
        · rintro ⟨hab, h12⟩; exact ⟨(a : ZMod p), ⟨a, hab.1, rfl⟩, hab, rfl, h12.symm⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h₁ h₂
        simp only [mem_filter] at h₁ h₂
        exact hne (h₁.2.1.symm.trans h₂.2.1)
    have hdiag : ((A ×ˢ A).filter fun ab => (ab.1 : ZMod p) = (ab.2 : ZMod p)).card =
        (coll p).card + A.card := by
      have hdisj : Disjoint (coll p) (A.image fun a => (a, a)) := by
        rw [Finset.disjoint_left]
        intro ab h1 h2
        simp only [coll, mem_filter, mem_image] at h1 h2
        obtain ⟨a, _, rfl⟩ := h2
        exact h1.2.1 rfl
      have hunion : (A ×ˢ A).filter (fun ab => (ab.1 : ZMod p) = (ab.2 : ZMod p)) =
          coll p ∪ A.image (fun a => (a, a)) := by
        ext ⟨a, b⟩
        simp only [coll, mem_union, mem_filter, mem_product, mem_image]
        constructor
        · rintro ⟨⟨ha, hb⟩, hmod⟩
          by_cases hab : a = b
          · right; exact ⟨a, ha, by simp [hab]⟩
          · left; exact ⟨⟨ha, hb⟩, hab, hmod⟩
        · rintro (⟨⟨ha, hb⟩, _, hmod⟩ | ⟨c, hc, hce⟩)
          · exact ⟨⟨ha, hb⟩, hmod⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hce
            exact ⟨⟨hc, hc⟩, rfl⟩
      rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hcs_real : ((∑ r ∈ Ap, (fib r : ℝ)) ^ 2) ≤ (Ap.card : ℝ) * ∑ r ∈ Ap, (fib r : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq' Ap _
    have hcs_nat : A.card * A.card ≤ Ap.card * ((coll p).card + A.card) := by
      rw [← hdiag, ← hsum_sq, ← sq, ← hsum_fib]
      exact_mod_cast hcs_real
    have h1 : A.card * A.card ≤ R * ((coll p).card + A.card) :=
      hcs_nat.trans (Nat.mul_le_mul_right _ hAp_le)
    have h2 : 2 * R * A.card ≤ A.card * A.card := by
      rw [hA_card]
      exact Nat.mul_le_mul_right _ hA
    nlinarith
  have hlower : Q.card * (A.card * A.card) ≤ 2 * R * ∑ p ∈ Q, (coll p).card := by
    rw [mul_sum]
    calc Q.card * (A.card * A.card) = ∑ _p ∈ Q, (A.card * A.card) := by simp
      _ ≤ ∑ p ∈ Q, 2 * R * (coll p).card := sum_le_sum hlower_each
  have hcomb : Q.card * (A.card * A.card) ≤ (4 * R * y) * (A.card * A.card) := by
    calc Q.card * (A.card * A.card)
        ≤ 2 * R * ∑ p ∈ Q, (coll p).card := hlower
      _ ≤ 2 * R * (A.card * A.card * (2 * y)) := Nat.mul_le_mul_left _ hupper
      _ = (4 * R * y) * (A.card * A.card) := by ring
  have hA_pos : 0 < A.card * A.card := by
    rw [hA_card]; positivity
  exact Nat.le_of_mul_le_mul_right hcomb hA_pos

end Erdos293
