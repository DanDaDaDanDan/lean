import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset Nat Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Erdos293

/-!
# Selberg Sieve Upper Bound and Goldbach Second Moment

This file proves:
1. `selberg_upper_bound`: completes Mathlib's `BoundingSieve` into the full Selberg upper bound
   `s.siftedSum ≤ s.totalMass / S_z + ∑ d1, ∑ d2, |s.rem (lcm d1 d2)|` with `S_z = ∑_{l ∣ P, l ≤ z} g(l)`.
2. `goldbach_pointwise_bound`: for `n ≥ 10000`,
   `goldbachCount X n ≤ C₁ * (2n / φ(2n))^2 * n / (log n)^2 + 4 * n^(4/5)`.
3. `totient_ratio_fourth_moment`:
   `∑ n ∈ Icc 1 N, ((2 * n : ℝ) / φ (2 * n)) ^ 4 ≤ C₂ * N`.
4. `goldbach_second_moment`:
   `∃ C > 0, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∑ n ∈ Icc 1 (2 * X), (goldbachCount X n : ℝ) ^ 2 ≤ C * X^3 / (log X)^4`.
-/

/-- Number of ordered prime pairs `(p, q)` with `p, q ≤ X` and `p + q = n`. -/
def goldbachCount (X n : ℕ) : ℕ :=
  ((Nat.primesLE X).filter (fun p => p < n ∧ (n - p).Prime ∧ n - p ≤ X)).card

/-! ### Elementary Arithmetic Helpers -/

private lemma gcd_mul_right_of_coprime {a b c : ℕ} (h : b.Coprime c) :
    Nat.gcd (a * b) c = Nat.gcd a c := by
  rw [mul_comm a b, h.gcd_mul_left_cancel a]

private lemma lcm_mul_left_of_coprime {p a b : ℕ} (hp : p.Coprime b) :
    Nat.lcm (p * a) b = p * Nat.lcm a b := by
  have hgcd : Nat.gcd (p * a) b = Nat.gcd a b := hp.gcd_mul_left_cancel a
  have h1 : Nat.gcd (p * a) b * Nat.lcm (p * a) b = p * a * b := Nat.gcd_mul_lcm (p * a) b
  have h2 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  rw [hgcd] at h1
  rcases eq_or_ne (Nat.gcd a b) 0 with hg0 | hgne
  · have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    subst ha0; simp
  · have h3 : Nat.gcd a b * Nat.lcm (p * a) b = Nat.gcd a b * (p * Nat.lcm a b) := by
      calc Nat.gcd a b * Nat.lcm (p * a) b = p * (a * b) := by rw [h1]; ring
        _ = p * (Nat.gcd a b * Nat.lcm a b) := by rw [h2]
        _ = Nat.gcd a b * (p * Nat.lcm a b) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hgne) h3

private lemma lcm_le_mul' {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd_mul a b)

private lemma prod_le_prod_of_subset_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hone : ∀ u : Finset ι, (∀ i ∈ u, 1 ≤ f i) → 1 ≤ ∏ i ∈ u, f i := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a v hav ih =>
      intro hv
      rw [prod_insert hav]
      have ha : 1 ≤ f a := hv a (mem_insert_self a v)
      have hv1 : 1 ≤ ∏ i ∈ v, f i := ih fun i hi => hv i (mem_insert_of_mem hi)
      nlinarith
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := hone (t \ s) fun i hi => hf i (Finset.sdiff_subset hi)
  have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  nlinarith

/-! ### Part 1: Completing Mathlib's `BoundingSieve` to the Selberg Upper Bound -/

section SelbergUpper

variable (s : BoundingSieve)

/-- For a squarefree `m` and `l ∣ m`, the Möbius sum over divisors of `m` divisible by `l`
equals `μ l` if `m = l` and `0` otherwise. -/
private lemma sum_moebius_divisors_mul {l m : ℕ} (hm : Squarefree m) (hlm : l ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ) = if m = l then (μ l : ℝ) else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  obtain ⟨q, hq⟩ := hlm
  have hl0 : l ≠ 0 := by rintro rfl; simp at hq; exact hm0 hq
  have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hm0 hq
  have hcop : l.Coprime q := (Nat.squarefree_mul_iff.mp (hq ▸ hm)).1
  have hbij : ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
      ∑ e ∈ q.divisors, (μ (l * e) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      refine Nat.mem_divisors.mpr ⟨?_, hq0⟩
      obtain ⟨r, hr⟩ := hd.2
      rw [hr, Nat.mul_div_cancel_left r hl_pos]
      have h1 : l * r ∣ l * q := hr ▸ hq ▸ hd.1.1
      exact (Nat.mul_dvd_mul_iff_left hl_pos).mp h1
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [mem_filter] at hd₁ hd₂
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    · intro e he
      rw [Nat.mem_divisors] at he
      refine ⟨l * e, ?_, Nat.mul_div_cancel_left e hl_pos⟩
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨⟨hq ▸ mul_dvd_mul_left l he.1, hm0⟩, dvd_mul_right l e⟩
    · intro d hd
      simp only [mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hmult : ∑ e ∈ q.divisors, (μ (l * e) : ℝ) = (μ l : ℝ) * ∑ e ∈ q.divisors, (μ e : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    have heq : e ∣ q := Nat.dvd_of_mem_divisors he
    have hcop_le : l.Coprime e := hcop.coprime_dvd_right heq
    have hm_mul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_le
    exact_mod_cast hm_mul
  rw [hmult]
  have hsum_q : (∑ e ∈ q.divisors, (μ e : ℤ)) = if q = 1 then 1 else 0 := by
    have h2 : (μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q = (1 : ArithmeticFunction ℤ) q := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h2
    rw [← h2, ← Nat.sum_divisorsAntidiagonal (f := fun a _ => μ a)]
    refine sum_congr rfl fun ⟨a, b⟩ hab => ?_
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [Nat.mem_divisorsAntidiagonal] at hab
      simp at hab; exact hq0 hab.1.symm
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hb0]
  have hsum_qR : ∑ e ∈ q.divisors, (μ e : ℝ) = if q = 1 then 1 else 0 := by
    rw [← Int.cast_sum, hsum_q]
    split_ifs <;> norm_num
  rw [hsum_qR]
  by_cases hq1 : q = 1
  · subst hq1; simp [hq]
  · have hml : m ≠ l := by
      intro heq
      rw [heq] at hq
      have : l * 1 = l * q := by rw [mul_one]; exact hq
      exact hq1 (Nat.eq_of_mul_eq_mul_left hl_pos this).symm
    simp [hq1, hml]

/-- Full Selberg upper bound theorem built directly on top of Mathlib's `BoundingSieve`. -/
theorem selberg_upper_bound (z : ℕ) (hz : 1 ≤ z) :
    let D := s.prodPrimes.divisors.filter (· ≤ z)
    let Sz := ∑ l ∈ D, s.selbergTerms l
    0 < Sz ∧
    s.siftedSum ≤ s.totalMass / Sz +
      ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| := by
  intro D Sz
  have h1D : 1 ∈ D := by
    simp only [D, mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz⟩
  have hg_nonneg : ∀ l ∈ s.prodPrimes.divisors, 0 ≤ s.selbergTerms l := fun l hl =>
    le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl))
  have hSz_ge1 : 1 ≤ Sz := by
    have h1eq : s.selbergTerms 1 = 1 := s.selbergTerms_isMultiplicative.map_one
    calc (1 : ℝ) = s.selbergTerms 1 := h1eq.symm
      _ ≤ ∑ l ∈ D, s.selbergTerms l :=
          single_le_sum (fun l hl => hg_nonneg l (mem_filter.mp hl).1) h1D
  have hSz_pos : 0 < Sz := lt_of_lt_of_le zero_lt_one hSz_ge1
  let w : ℕ → ℝ := fun d =>
    if d ∣ s.prodPrimes ∧ d ≤ z then
      (μ d : ℝ) / (s.nu d * Sz) *
        ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m
    else 0
  have hw1 : w 1 = 1 := by
    have hfilt : D.filter (fun m => 1 ∣ m) = D := filter_true_of_mem fun _ _ => one_dvd _
    dsimp only [w]
    rw [if_pos ⟨one_dvd _, hz⟩, hfilt, ArithmeticFunction.moebius_apply_one, Int.cast_one,
      s.nu_mult.map_one, one_mul]
    exact one_div_mul_cancel hSz_pos.ne'
  -- Step 1: |w d| ≤ 1 for all d.
  have hw_abs : ∀ d, |w d| ≤ 1 := by
    intro d
    dsimp only [w]
    split_ifs with hd
    · obtain ⟨hdP, hdz⟩ := hd
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hmu_abs : |(μ d : ℝ)| = 1 := by
        have hsq : (μ d : ℤ) ^ 2 = 1 :=
          ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hdP)
        have hsqR : (μ d : ℝ) ^ 2 = 1 := by exact_mod_cast hsq
        nlinarith [sq_abs (μ d : ℝ), abs_nonneg (μ d : ℝ)]
      have hsum_nonneg : 0 ≤ ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m :=
        sum_nonneg fun m hm => hg_nonneg m (mem_filter.mp (mem_filter.mp hm).1).1
      rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hnu_pos hSz_pos),
        abs_of_nonneg hsum_nonneg, one_div_mul_eq_div, div_le_one (mul_pos hnu_pos hSz_pos)]
      have hdiv_sum : (s.nu d)⁻¹ * ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m ≤ Sz := by
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP
        have hsum_r : ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m =
            s.selbergTerms d * ∑ r ∈ (s.prodPrimes / d).divisors.filter (fun r => d * r ≤ z),
              s.selbergTerms r := by
          rw [mul_sum]
          refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [D, mem_filter, Nat.mem_divisors] at hm ⊢
            refine ⟨⟨Nat.div_dvd_div hm.2 hm.1.1.1,
              Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hdP⟩⟩, ?_⟩
            rw [Nat.mul_div_cancel' hm.2]
            exact hm.1.2
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [mem_filter] at hm₁ hm₂
            rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, heq]
          · intro r hr
            simp only [D, mem_filter, Nat.mem_divisors] at hr ⊢
            refine ⟨d * r, ⟨⟨⟨?_, s.prodPrimes_ne_zero⟩, hr.2⟩, dvd_mul_right d r⟩,
              Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hd0)⟩
            calc d * r ∣ d * (s.prodPrimes / d) := mul_dvd_mul_left d hr.1.1
              _ = s.prodPrimes := Nat.mul_div_cancel' hdP
          · intro m hm
            simp only [D, mem_filter, Nat.mem_divisors] at hm
            have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hm.1.1.1
            have hcop : d.Coprime (m / d) :=
              (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hm.2).symm ▸ hm_sq)).1
            rw [← s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, Nat.mul_div_cancel' hm.2]
        rw [hsum_r, ← mul_assoc, mul_comm (s.nu d)⁻¹,
          ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
        have hleft_eq : (∑ l ∈ s.prodPrimes.divisors, if l ∣ d then s.selbergTerms l else 0) =
            ∑ e ∈ d.divisors, s.selbergTerms e := by
          rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP]
        rw [hleft_eq, sum_mul_sum, ← Finset.sum_product']
        set T := (s.prodPrimes / d).divisors.filter (fun r => d * r ≤ z)
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ T : Finset (ℕ × ℕ)) := by
          intro ⟨e₁, r₁⟩ h₁ ⟨e₂, r₂⟩ h₂ heq
          dsimp only at heq
          simp only [mem_coe, mem_product, T, mem_filter, Nat.mem_divisors] at h₁ h₂
          have hcop_P : d.Coprime (s.prodPrimes / d) :=
            (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)).1
          have he1 : e₁ = Nat.gcd (e₁ * r₁) d := by
            have hcr : r₁.Coprime d := (hcop_P.coprime_dvd_right h₁.2.1.1).symm
            rw [gcd_mul_right_of_coprime hcr, Nat.gcd_eq_left h₁.1.1]
          have he2 : e₂ = Nat.gcd (e₂ * r₂) d := by
            have hcr : r₂.Coprime d := (hcop_P.coprime_dvd_right h₂.2.1.1).symm
            rw [gcd_mul_right_of_coprime hcr, Nat.gcd_eq_left h₂.1.1]
          have he_eq : e₁ = e₂ := by rw [he1, he2, heq]
          have he1_pos : 0 < e₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 h₁.1.1)
          exact Prod.ext he_eq (Nat.eq_of_mul_eq_mul_left he1_pos (he_eq ▸ heq))
        have hsub : (d.divisors ×ˢ T).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ D := by
          intro x hx
          rw [mem_image] at hx
          obtain ⟨⟨e, r⟩, her, rfl⟩ := hx
          simp only [mem_product, T, mem_filter, Nat.mem_divisors] at her
          simp only [D, mem_filter, Nat.mem_divisors]
          refine ⟨⟨?_, s.prodPrimes_ne_zero⟩, ?_⟩
          · calc e * r ∣ d * (s.prodPrimes / d) := mul_dvd_mul her.1.1 her.2.1.1
              _ = s.prodPrimes := Nat.mul_div_cancel' hdP
          · calc e * r ≤ d * r := Nat.mul_le_mul_right r (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) her.1.1)
              _ ≤ z := her.2.2
        calc ∑ p ∈ d.divisors ×ˢ T, s.selbergTerms p.1 * s.selbergTerms p.2
            = ∑ p ∈ d.divisors ×ˢ T, s.selbergTerms (p.1 * p.2) := by
              refine sum_congr rfl fun ⟨e, r⟩ her => ?_
              simp only [mem_product, T, mem_filter, Nat.mem_divisors] at her
              have hcop_P : d.Coprime (s.prodPrimes / d) :=
                (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)).1
              have hcop : e.Coprime r := (hcop_P.coprime_dvd_left her.1.1).coprime_dvd_right her.2.1.1
              exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
          _ = ∑ x ∈ (d.divisors ×ˢ T).image (fun p : ℕ × ℕ => p.1 * p.2), s.selbergTerms x :=
              (Finset.sum_image hinj).symm
          _ ≤ ∑ x ∈ D, s.selbergTerms x :=
              sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hg_nonneg x (mem_filter.mp hx).1
      calc ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m
          = s.nu d * ((s.nu d)⁻¹ * ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m) := by
            field_simp [hnu_pos.ne']
        _ ≤ s.nu d * Sz := mul_le_mul_of_nonneg_left hdiv_sum hnu_pos.le
    · simp
  -- Step 2: mainSum (lambdaSquared w) = 1 / Sz.
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / Sz := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hinner : ∀ l ∈ s.prodPrimes.divisors,
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
          if l ≤ z then (μ l : ℝ) * s.selbergTerms l / Sz else 0 := by
      intro l hl
      have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) =
          (1 / Sz) * ∑ d ∈ D.filter (fun d => l ∣ d),
            (μ d : ℝ) * ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m := by
        rw [mul_sum, ← sum_filter]
        have hsub : (s.prodPrimes.divisors.filter (fun d => l ∣ d)).filter (fun d => d ≤ z) =
            D.filter (fun d => l ∣ d) := by
          ext d; simp only [D, mem_filter]; tauto
        rw [← sum_filter_add_sum_filter_not (s.prodPrimes.divisors.filter (fun d => l ∣ d)) (· ≤ z)]
        have hzero : ∑ d ∈ (s.prodPrimes.divisors.filter (fun d => l ∣ d)).filter (fun d => ¬ d ≤ z),
            s.nu d * w d = 0 := by
          refine sum_eq_zero fun d hd => ?_
          simp only [mem_filter] at hd
          simp [w, hd.2]
        rw [hzero, add_zero, hsub]
        refine sum_congr rfl fun d hd => ?_
        simp only [D, mem_filter, Nat.mem_divisors] at hd
        have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hd.1.1.1
        simp only [w, hd.1.1.1, hd.1.2, and_self, ↓reduceIte]
        field_simp [hnu0, hSz_pos.ne']
      rw [hstep1]
      have hswap : (∑ d ∈ D.filter (fun d => l ∣ d),
            (μ d : ℝ) * ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m) =
          ∑ m ∈ D.filter (fun m => l ∣ m),
            s.selbergTerms m * ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ) := by
        have h1 : ∀ d ∈ D.filter (fun d => l ∣ d),
            (μ d : ℝ) * ∑ m ∈ D.filter (fun m => d ∣ m), s.selbergTerms m =
            ∑ m ∈ D, if d ∣ m then (μ d : ℝ) * s.selbergTerms m else 0 := by
          intro d _
          rw [mul_sum, sum_filter]
        rw [sum_congr rfl h1, sum_comm]
        rw [← sum_filter_add_sum_filter_not (s := D) (p := fun m => l ∣ m)]
        have hzero2 : (∑ m ∈ D.filter (fun m => ¬ l ∣ m),
            ∑ d ∈ D.filter (fun d => l ∣ d), (if d ∣ m then (μ d : ℝ) * s.selbergTerms m else 0)) = 0 := by
          refine sum_eq_zero fun m hm => sum_eq_zero fun d hd => ?_
          simp only [mem_filter] at hm hd
          split_ifs with hdm
          · exact absurd (dvd_trans hd.2 hdm) hm.2
          · rfl
        rw [hzero2, add_zero]
        refine sum_congr rfl fun m hm => ?_
        simp only [D, mem_filter, Nat.mem_divisors] at hm
        rw [mul_sum]
        have hset : (D.filter (fun d => l ∣ d)).filter (fun d => d ∣ m) =
            m.divisors.filter (fun d => l ∣ d) := by
          ext d
          simp only [D, mem_filter, Nat.mem_divisors]
          have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hm.1.1.1
          constructor
          · rintro ⟨⟨⟨_, _⟩, hld⟩, hdm⟩; exact ⟨⟨hdm, hm0⟩, hld⟩
          · rintro ⟨⟨hdm, _⟩, hld⟩
            exact ⟨⟨⟨⟨dvd_trans hdm hm.1.1.1, s.prodPrimes_ne_zero⟩,
              le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) hm.1.2⟩, hld⟩, hdm⟩
        rw [← sum_filter, hset]
        refine sum_congr rfl fun d _ => mul_comm _ _
      rw [hswap]
      have hmob : ∑ m ∈ D.filter (fun m => l ∣ m),
          s.selbergTerms m * ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
          if l ≤ z then (μ l : ℝ) * s.selbergTerms l else 0 := by
        have hcongr : ∑ m ∈ D.filter (fun m => l ∣ m),
            s.selbergTerms m * ∑ d ∈ m.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
            ∑ m ∈ D.filter (fun m => l ∣ m), if m = l then s.selbergTerms l * (μ l : ℝ) else 0 := by
          refine sum_congr rfl fun m hm => ?_
          simp only [D, mem_filter, Nat.mem_divisors] at hm
          rw [sum_moebius_divisors_mul (s.squarefree_of_dvd_prodPrimes hm.1.1.1) hm.2]
          split_ifs with heq
          · subst heq; rfl
          · ring
        rw [hcongr, sum_ite_eq']
        by_cases hlz : l ≤ z
        · have hlmem : l ∈ D.filter (fun m => l ∣ m) := by
            simp only [D, mem_filter, Nat.mem_divisors]
            exact ⟨⟨⟨hlP, s.prodPrimes_ne_zero⟩, hlz⟩, dvd_refl l⟩
          simp [hlmem, hlz, mul_comm]
        · have hlnmem : l ∉ D.filter (fun m => l ∣ m) := by
            simp only [D, mem_filter]; intro h; exact hlz h.1.2
          simp [hlnmem, hlz]
      rw [hmob]
      split_ifs <;> ring
    rw [sum_congr rfl fun l hl => by rw [hinner l hl]]
    have hsplit : ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (if l ≤ z then (μ l : ℝ) * s.selbergTerms l / Sz else 0) ^ 2 =
        ∑ l ∈ D, s.selbergTerms l / Sz ^ 2 := by
      rw [← sum_filter_add_sum_filter_not s.prodPrimes.divisors (· ≤ z)]
      have hzero : ∑ l ∈ s.prodPrimes.divisors.filter (fun l => ¬ l ≤ z),
          (s.selbergTerms l)⁻¹ * (if l ≤ z then (μ l : ℝ) * s.selbergTerms l / Sz else 0) ^ 2 = 0 := by
        refine sum_eq_zero fun l hl => ?_
        simp [(mem_filter.mp hl).2]
      rw [hzero, add_zero]
      refine sum_congr rfl fun l hl => ?_
      simp only [D, mem_filter, Nat.mem_divisors] at hl
      have hg0 : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hl.1.1).ne'
      have hmu2 : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hl.1.1)
      simp only [hl.2, ↓reduceIte]
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / Sz) ^ 2
          = (μ l : ℝ) ^ 2 * ((s.selbergTerms l)⁻¹ * s.selbergTerms l ^ 2 / Sz ^ 2) := by ring
        _ = 1 * (s.selbergTerms l / Sz ^ 2) := by rw [hmu2]; field_simp [hg0]
        _ = s.selbergTerms l / Sz ^ 2 := one_mul _
    rw [hsplit, ← sum_div]
    change Sz / Sz ^ 2 = 1 / Sz
    field_simp [hSz_pos.ne']
  -- Step 3: errSum (lambdaSquared w) ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)|.
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| := by
    unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
    calc ∑ d ∈ s.prodPrimes.divisors,
          |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| * |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors,
          (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) * |s.rem d| := by
            refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d1 _ => ?_)
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d2 _ => ?_)
            split_ifs
            · rw [abs_mul]
            · simp
      _ ≤ ∑ d ∈ s.prodPrimes.divisors,
          (∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |s.rem d| else 0) := by
            refine sum_le_sum fun d hd => ?_
            rw [sum_mul]
            simp_rw [sum_mul, ite_mul, zero_mul]
            have hsub1 : d.divisors ⊆ s.prodPrimes.divisors :=
              Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd)
            calc ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0)
                ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
                  (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) := by
                    refine (sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
                      sum_nonneg fun _ _ => by split_ifs <;> positivity).trans ?_
                    refine sum_le_sum fun d1 _ =>
                      sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by split_ifs <;> positivity
              _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
                  (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) := by
                    rw [← sum_filter_add_sum_filter_not (s := s.prodPrimes.divisors) (p := (· ≤ z))]
                    have hzero1 : (∑ d1 ∈ s.prodPrimes.divisors.filter (fun x => ¬ x ≤ z),
                        ∑ d2 ∈ s.prodPrimes.divisors,
                        (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0)) = 0 := by
                      refine sum_eq_zero fun d1 hd1 => sum_eq_zero fun d2 _ => ?_
                      have hwd1 : w d1 = 0 := by simp [w, (mem_filter.mp hd1).2]
                      simp [hwd1]
                    rw [hzero1, add_zero]
                    refine sum_congr rfl fun d1 _ => ?_
                    rw [← sum_filter_add_sum_filter_not (s := s.prodPrimes.divisors) (p := (· ≤ z))]
                    have hzero2 : (∑ d2 ∈ s.prodPrimes.divisors.filter (fun x => ¬ x ≤ z),
                        (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0)) = 0 := by
                      refine sum_eq_zero fun d2 hd2 => ?_
                      have hwd2 : w d2 = 0 := by simp [w, (mem_filter.mp hd2).2]
                      simp [hwd2]
                    rw [hzero2, add_zero]
              _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (if d = Nat.lcm d1 d2 then |s.rem d| else 0) := by
                    refine sum_le_sum fun d1 _ => sum_le_sum fun d2 _ => ?_
                    split_ifs
                    · have h12 : |w d1| * |w d2| ≤ 1 := by
                        calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
                          _ = 1 := one_mul 1
                      calc |w d1| * |w d2| * |s.rem d| ≤ 1 * |s.rem d| :=
                            mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
                        _ = |s.rem d| := one_mul _
                    · exact le_rfl
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| := by
            rw [sum_comm]
            refine sum_congr rfl fun d1 hd1 => ?_
            rw [sum_comm]
            refine sum_congr rfl fun d2 hd2 => ?_
            have hlcm : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors := by
              rw [Nat.mem_divisors]
              exact ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1)
                (Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1), s.prodPrimes_ne_zero⟩
            rw [Finset.sum_ite_eq' s.prodPrimes.divisors (Nat.lcm d1 d2) (fun d => |s.rem d|)]
            simp [hlcm]
  refine ⟨hSz_pos, ?_⟩
  have hub := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  rw [hmain] at hub
  calc s.siftedSum ≤ s.totalMass * (1 / Sz) + s.errSum (BoundingSieve.lambdaSquared w) := hub
    _ ≤ s.totalMass / Sz + ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| := by
        rw [mul_one_div]; gcongr

end SelbergUpper

/-! ### Part 2: Elementary Helpers (Harmonic, `∑ 1/s²`, `∑ 1/(d√d)`, Totient Ratio) -/

private lemma sum_inv_sq_le_two (R : ℕ) :
    ∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  have htel : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ Icc 1 n, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 - (1 : ℝ) / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / m - (1 : ℝ) / (m + 1 : ℕ) := by
        have hdiff : (1 : ℝ) / m - (1 : ℝ) / (m + 1 : ℕ) = 1 / ((m : ℝ) * (m + 1 : ℕ)) := by
          push_cast; field_simp; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; nlinarith
      linarith
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · have h := htel R (Nat.one_le_iff_ne_zero.mpr hR)
    have : (0 : ℝ) ≤ (1 : ℝ) / R := by positivity
    linarith

private lemma sum_inv_mul_sqrt_le_three (N : ℕ) :
    ∑ d ∈ Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt d) ≤ 3 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ Icc 1 n, (1 : ℝ) / ((d : ℝ) * Real.sqrt d) ≤ 3 - 2 / Real.sqrt n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
      have hsm1_pos : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr hm1_pos
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt (m + 1 : ℕ)) ≤
          2 / Real.sqrt m - 2 / Real.sqrt (m + 1 : ℕ) := by
        have hrat : Real.sqrt (m + 1 : ℕ) - Real.sqrt m =
            1 / (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) := by
          rw [eq_div_iff (by positivity)]
          have hsq1 : Real.sqrt (m + 1 : ℕ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
          have hsq0 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          push_cast at hsq1 ⊢
          nlinarith
        have hdiff : 2 / Real.sqrt m - 2 / Real.sqrt (m + 1 : ℕ) =
            2 / (Real.sqrt m * Real.sqrt (m + 1 : ℕ) * (Real.sqrt (m + 1 : ℕ) + Real.sqrt m)) := by
          have h1 : 2 / Real.sqrt m - 2 / Real.sqrt (m + 1 : ℕ) =
              2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) / (Real.sqrt m * Real.sqrt (m + 1 : ℕ)) := by
            field_simp
          rw [h1, hrat]; field_simp
        rw [hdiff]
        have hle1 : Real.sqrt m ≤ Real.sqrt (m + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
        have hle2 : Real.sqrt m * Real.sqrt (m + 1 : ℕ) * (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt (m + 1 : ℕ)) := by
          have hsq1 : Real.sqrt (m + 1 : ℕ) * Real.sqrt (m + 1 : ℕ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1_pos.le
          have hm1 : Real.sqrt m * Real.sqrt (m + 1 : ℕ) ≤ Real.sqrt (m + 1 : ℕ) * Real.sqrt (m + 1 : ℕ) :=
            mul_le_mul_of_nonneg_right hle1 hsm1_pos.le
          have hm2 : Real.sqrt (m + 1 : ℕ) + Real.sqrt m ≤ 2 * Real.sqrt (m + 1 : ℕ) := by linarith
          calc Real.sqrt m * Real.sqrt (m + 1 : ℕ) * (Real.sqrt (m + 1 : ℕ) + Real.sqrt m)
              ≤ (Real.sqrt (m + 1 : ℕ) * Real.sqrt (m + 1 : ℕ)) * (2 * Real.sqrt (m + 1 : ℕ)) :=
                mul_le_mul hm1 hm2 (by positivity) (by positivity)
            _ = 2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt (m + 1 : ℕ)) := by rw [hsq1]; ring
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have h := htel N (Nat.one_le_iff_ne_zero.mpr hN)
    have : 0 ≤ 2 / Real.sqrt N := by positivity
    linarith

private lemma nat_div_totient_eq_prod {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / Nat.totient m = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hphi_pos : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    refine prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' hprod_pos.ne']
  have hnat := Nat.totient_mul_prod_primeFactors m
  have hcast : ((Nat.totient m * ∏ p ∈ m.primeFactors, p : ℕ) : ℝ) =
      ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  have hsub : ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    refine prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hsub] at hcast
  linarith

/-- Fourth-moment bound for `(2n / φ(2n))`: `∑_{n=1}^N (2n / φ(2n))^4 ≤ (192 * 15^225) * N`. -/
private lemma totient_ratio_fourth_moment (N : ℕ) :
    ∑ n ∈ Icc 1 N, ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4 ≤ (192 * (15 : ℝ) ^ 225) * N := by
  -- For every even positive m = 2*n, factor out p=2 (contributing 16), and bound odd primes p ≥ 3 by 1 + 15/p!
  have hpoint : ∀ n : ℕ, 0 < n →
      ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4 ≤
        16 * ∑ d ∈ (2 * n).divisors.filter Squarefree, (15 : ℝ) ^ d.primeFactors.card / d := by
    intro n hn
    have hm : 0 < 2 * n := by omega
    have h2mem : 2 ∈ (2 * n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 n, hm.ne'⟩
    have hprod := nat_div_totient_eq_prod hm
    rw [show ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) by push_cast; rfl] at hprod
    rw [hprod, ← Finset.prod_pow, ← Finset.mul_prod_erase _ _ h2mem]
    have h2val : ((2 : ℝ) / ((2 : ℝ) - 1)) ^ 4 = 16 := by norm_num
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, h2val]
    have hodd : ∏ p ∈ (2 * n).primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 ≤
        ∏ p ∈ (2 * n).primeFactors, (1 + 15 / (p : ℝ)) := by
      have h1 : ∏ p ∈ (2 * n).primeFactors.erase 2, ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 ≤
          ∏ p ∈ (2 * n).primeFactors.erase 2, (1 + 15 / (p : ℝ)) := by
        refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
        have hp_ne2 : p ≠ 2 := (mem_erase.mp hp).1
        have hp3 : (3 : ℝ) ≤ p := by
          have : 3 ≤ p := by have := hp_prime.two_le; omega
          exact_mod_cast this
        have hp_pos : (0 : ℝ) < p := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_pow, div_le_iff₀ (pow_pos hp1_pos 4)]
        -- Compare p^5 ≤ (p + 15) * (p - 1)^4 for p ≥ 3:
        -- (p + 15)(p - 1)^4 - p^5 = 11 p^4 - 54 p^3 + 86 p^2 - 59 p + 15.
        -- Write t = p - 3 ≥ 0: 11(t+3)^4 - 54(t+3)^3 + 86(t+3)^2 - 59(t+3) + 15 = 11 t^4 + 78 t^3 + 194 t^2 + 178 t + 45 ≥ 0!
        have hpoly : (p : ℝ) ^ 5 ≤ ((p : ℝ) + 15) * ((p : ℝ) - 1) ^ 4 := by
          set t : ℝ := (p : ℝ) - 3
          have ht : 0 ≤ t := by linarith
          have hid : ((p : ℝ) + 15) * ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 5 =
              11 * t ^ 4 + 78 * t ^ 3 + 194 * t ^ 2 + 187 * t + 45 := by
            dsimp only [t]; ring
          have hnn : 0 ≤ 11 * t ^ 4 + 78 * t ^ 3 + 194 * t ^ 2 + 187 * t + 45 := by positivity
          linarith
        have hdiv : ((p : ℝ) + 15) / p = 1 + 15 / p := by field_simp [hp_pos.ne']
        rw [← hdiv, div_mul_eq_mul_div, le_div_iff₀ hp_pos]
        linarith
      exact h1.trans (prod_le_prod_of_subset_one_le (erase_subset _ _) fun p hp => by
        have : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        have : (0 : ℝ) ≤ 15 / p := by positivity
        linarith)
    have hbij : ∏ p ∈ (2 * n).primeFactors, (1 + 15 / (p : ℝ)) =
        ∑ d ∈ (2 * n).divisors.filter Squarefree, (15 : ℝ) ^ d.primeFactors.card / d := by
      rw [Finset.prod_one_add]
      refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      · intro s hs
        rw [mem_powerset] at hs
        simp only [mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, hm.ne'⟩, ?_⟩
        · calc ∏ p ∈ s, p ∣ ∏ p ∈ (2 * n).primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
            _ ∣ 2 * n := Nat.prod_primeFactors_dvd (2 * n)
        · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
            (fun p hp => (Nat.prime_of_mem_primeFactors (hs hp)).squarefree)
          dsimp only [Function.onFun]
          rw [← Nat.coprime_iff_isRelPrime]
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs hp))
            (Nat.prime_of_mem_primeFactors (hs hq))).mpr hpq
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [mem_powerset] at hs₁ hs₂
        have h1 := Nat.primeFactors_prod (s := s₁) fun p hp => Nat.prime_of_mem_primeFactors (hs₁ hp)
        have h2 := Nat.primeFactors_prod (s := s₂) fun p hp => Nat.prime_of_mem_primeFactors (hs₂ hp)
        rw [← h1, ← h2, heq]
      · intro d hd
        simp only [mem_filter, Nat.mem_divisors] at hd
        refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 hm.ne'),
          Nat.prod_primeFactors_of_squarefree hd.2⟩
      · intro s hs
        rw [mem_powerset] at hs
        have hpf : (∏ p ∈ s, p).primeFactors = s :=
          Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
        rw [hpf, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    rw [← hbij]
    exact mul_le_mul_of_nonneg_left hodd (by norm_num)
  -- Bound 15^(ω(d)) ≤ 15^225 * √d for squarefree d.
  have h15_bound : ∀ d : ℕ, Squarefree d →
      (15 : ℝ) ^ d.primeFactors.card ≤ (15 : ℝ) ^ 225 * Real.sqrt d := by
    intro d hd
    have hsmall : (d.primeFactors.filter (· < 225)).card ≤ 225 := by
      calc (d.primeFactors.filter (· < 225)).card ≤ (range 225).card :=
            card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
        _ = 225 := card_range 225
    have hbig : (15 : ℝ) ^ (d.primeFactors.filter (fun p => ¬ p < 225)).card ≤ Real.sqrt d := by
      have hsq : ((15 : ℝ) ^ (d.primeFactors.filter (fun p => ¬ p < 225)).card) ^ 2 ≤ (d : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul, show ((15 : ℝ) ^ 2) = 225 by norm_num]
        calc (225 : ℝ) ^ (d.primeFactors.filter (fun p => ¬ p < 225)).card
            = ∏ _p ∈ d.primeFactors.filter (fun p => ¬ p < 225), (225 : ℝ) := by rw [prod_const]
          _ ≤ ∏ p ∈ d.primeFactors.filter (fun p => ¬ p < 225), (p : ℝ) :=
              prod_le_prod (fun _ _ => by norm_num) fun p hp => by
                have := (mem_filter.mp hp).2; exact_mod_cast (show 225 ≤ p by omega)
          _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) :=
              prod_le_prod_of_subset_one_le (filter_subset _ _) fun p hp => by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
          _ = (d : ℝ) := by
              rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
      exact Real.le_sqrt_of_sq_le hsq
    have hcard : d.primeFactors.card =
        (d.primeFactors.filter (· < 225)).card + (d.primeFactors.filter (fun p => ¬ p < 225)).card :=
      (card_filter_add_card_filter_not _).symm
    rw [hcard, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall) hbig (by positivity) (by positivity)
  calc ∑ n ∈ Icc 1 N, ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4
      ≤ ∑ n ∈ Icc 1 N, 16 * ∑ d ∈ (2 * n).divisors.filter Squarefree,
          (15 : ℝ) ^ d.primeFactors.card / d :=
        sum_le_sum fun n hn => hpoint n (mem_Icc.mp hn).1
    _ = 16 * ∑ n ∈ Icc 1 N, ∑ d ∈ (Icc 1 (2 * N)).filter Squarefree,
          if d ∣ 2 * n then (15 : ℝ) ^ d.primeFactors.card / d else 0 := by
        rw [← mul_sum]
        congr 1
        refine sum_congr rfl fun n hn => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        have hnN : n ≤ N := (mem_Icc.mp hn).2
        constructor
        · rintro ⟨⟨hdvd, _⟩, hsq⟩
          exact ⟨⟨⟨Nat.pos_of_ne_zero hsq.ne_zero,
            (Nat.le_of_dvd (by omega) hdvd).trans (by omega)⟩, hsq⟩, hdvd⟩
        · rintro ⟨⟨⟨_, _⟩, hsq⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, hsq⟩
    _ = 16 * ∑ d ∈ (Icc 1 (2 * N)).filter Squarefree,
          ((Icc 1 N).filter (fun n => d ∣ 2 * n)).card * ((15 : ℝ) ^ d.primeFactors.card / d) := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 16 * ∑ d ∈ (Icc 1 (2 * N)).filter Squarefree,
          (4 * (N : ℝ) / d) * ((15 : ℝ) ^ 225 * Real.sqrt d / d) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine sum_le_sum fun d hd => ?_
        simp only [mem_filter, mem_Icc] at hd
        have hd_pos : 0 < d := hd.1.1
        have hcnt : (((Icc 1 N).filter (fun n => d ∣ 2 * n)).card : ℝ) ≤ 4 * (N : ℝ) / d := by
          have hsub : ((Icc 1 N).filter (fun n => d ∣ 2 * n)).card ≤ (2 * N) / d := by
            have hinj : ((Icc 1 N).filter (fun n => d ∣ 2 * n)).card ≤ (Icc 1 ((2 * N) / d)).card := by
              refine Finset.card_le_card_of_injOn (fun n => (2 * n) / d) ?_ ?_
              · intro n hn
                simp only [mem_coe, mem_filter, mem_Icc] at hn ⊢
                refine ⟨?_, Nat.div_le_div_right (by omega)⟩
                have : d ≤ 2 * n := Nat.le_of_dvd (by omega) hn.2
                exact (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
              · intro n₁ hn₁ n₂ hn₂ heq
                dsimp only at heq
                simp only [mem_coe, mem_filter] at hn₁ hn₂
                have h1 : 2 * n₁ = 2 * n₂ := by
                  rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
                omega
            simpa [Nat.card_Icc] using hinj
          calc (((Icc 1 N).filter (fun n => d ∣ 2 * n)).card : ℝ)
              ≤ ((2 * N / d : ℕ) : ℝ) := by exact_mod_cast hsub
            _ ≤ (2 * (N : ℝ)) / d := by
                rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
                exact_mod_cast Nat.div_mul_le_self (2 * N) d
            _ ≤ 4 * (N : ℝ) / d := by gcongr; linarith
        refine mul_le_mul hcnt ?_ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (h15_bound d hd.2) (by positivity)
    _ ≤ 16 * ((4 * (15 : ℝ) ^ 225 * N) * ∑ d ∈ Icc 1 (2 * N), (1 : ℝ) / ((d : ℝ) * Real.sqrt d)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [mul_sum]
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
        refine sum_le_sum fun d hd => ?_
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
        have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        have heq : (4 * (N : ℝ) / d) * ((15 : ℝ) ^ 225 * Real.sqrt d / d) =
            4 * (15 : ℝ) ^ 225 * N * (1 / ((d : ℝ) * Real.sqrt d)) := by
          field_simp [hd_pos.ne', hsd_pos.ne']
          nlinarith [hsq]
        exact le_of_eq heq
    _ ≤ 16 * ((4 * (15 : ℝ) ^ 225 * N) * 3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three (2 * N)) (by positivity)
    _ = (192 * (15 : ℝ) ^ 225) * N := by ring

/-! ### Part 3: Instantiating the Selberg Sieve for Goldbach Representations -/

/-- Number of solutions `x ∈ ZMod d` to `x * (n - x) = 0` for odd squarefree `d`. -/
private lemma card_quad_roots_zmod {n : ℕ} :
    ∀ (d : ℕ) [NeZero d], Squarefree d → Odd d →
      ((univ : Finset (ZMod d)).filter (fun x => x * ((n : ZMod d) - x) = 0)).card =
        ∏ p ∈ d.primeFactors, if p ∣ 2 * n then 1 else 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro _ hd_sq hd_odd
    by_cases hd1 : d = 1
    · subst hd1
      have h1 : (univ : Finset (ZMod 1)).filter (fun x => x * ((n : ZMod 1) - x) = 0) = univ :=
        filter_true_of_mem fun x _ => Subsingleton.elim _ _
      rw [h1, Finset.card_univ, ZMod.card]; simp
    · let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      obtain ⟨q, hq⟩ := hpd
      have hcop : p.Coprime q := (Nat.squarefree_mul_iff.mp (hq ▸ hd_sq)).1
      have hq_sq : Squarefree q := (Nat.squarefree_mul_iff.mp (hq ▸ hd_sq)).2.2
      have hq_odd : Odd q := by
        obtain ⟨k, hk⟩ := hd_odd
        rw [hq] at hk
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        obtain ⟨m, hm⟩ := hnot
        have : 2 ∣ p * q := ⟨p * m, by rw [hm]; ring⟩
        omega
      have hp_ne2 : p ≠ 2 := by
        intro hp2
        obtain ⟨k, hk⟩ := hd_odd
        rw [hq, hp2] at hk
        omega
      have hq_lt : q < d := by
        rw [hq]
        have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_sq.ne_zero
        have hp_gt1 : 1 < p := hp.one_lt
        nlinarith
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero q := ⟨hq_sq.ne_zero⟩
      have hcrt : ((univ : Finset (ZMod d)).filter (fun x => x * ((n : ZMod d) - x) = 0)).card =
          ((univ : Finset (ZMod p)).filter (fun x => x * ((n : ZMod p) - x) = 0)).card *
          ((univ : Finset (ZMod q)).filter (fun x => x * ((n : ZMod q) - x) = 0)).card := by
        have hcrt' : ∀ (a b : ℕ) [NeZero a] [NeZero b], a.Coprime b →
            ((univ : Finset (ZMod (a * b))).filter (fun x => x * ((n : ZMod (a * b)) - x) = 0)).card =
            ((univ : Finset (ZMod a)).filter (fun x => x * ((n : ZMod a) - x) = 0)).card *
            ((univ : Finset (ZMod b)).filter (fun x => x * ((n : ZMod b) - x) = 0)).card := by
          intro a b _ _ hab
          let e := ZMod.chineseRemainder hab
          rw [← Finset.card_product]
          refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
          · intro x hx
            simp only [mem_filter, mem_univ, true_and, mem_product] at hx ⊢
            have hmap : e (x * ((n : ZMod (a * b)) - x)) = 0 := by rw [hx, _root_.map_zero]
            rw [map_mul, map_sub, map_natCast] at hmap
            exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
          · intro x₁ _ x₂ _ heq
            exact e.injective heq
          · intro y hy
            simp only [mem_product, mem_filter, mem_univ, true_and] at hy
            refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
            simp only [mem_filter, mem_univ, true_and]
            apply e.injective
            rw [map_mul, map_sub, map_natCast, _root_.map_zero, e.apply_symm_apply]
            exact Prod.ext hy.1 hy.2
        have hEq : ∀ (d₁ d₂ : ℕ) [NeZero d₁] [NeZero d₂], d₁ = d₂ →
            ((univ : Finset (ZMod d₁)).filter (fun x => x * ((n : ZMod d₁) - x) = 0)).card =
            ((univ : Finset (ZMod d₂)).filter (fun x => x * ((n : ZMod d₂) - x) = 0)).card := by
          rintro d₁ _ _ _ rfl; rfl
        rw [hEq d (p * q) hq]
        exact hcrt' p q hcop
      have hmodp : ((univ : Finset (ZMod p)).filter (fun x => x * ((n : ZMod p) - x) = 0)).card =
          if p ∣ 2 * n then 1 else 2 := by
        have : Fact p.Prime := ⟨hp⟩
        have hset : (univ : Finset (ZMod p)).filter (fun x => x * ((n : ZMod p) - x) = 0) =
            {0, (n : ZMod p)} := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
            _root_.mul_eq_zero, sub_eq_zero, eq_comm (a := (n : ZMod p)) (b := x)]
        rw [hset]
        have hp_dvd_iff : p ∣ 2 * n ↔ p ∣ n := by
          constructor
          · intro h
            rcases hp.dvd_mul.mp h with h2 | hn
            · exfalso; have := Nat.le_of_dvd (by norm_num) h2; have := hp.two_le; omega
            · exact hn
          · exact fun h => dvd_mul_of_dvd_right h 2
        simp only [hp_dvd_iff]
        by_cases hpn : p ∣ n
        · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
          simp [hpn, hn0]
        · have hn0 : (n : ZMod p) ≠ 0 := fun h => hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
          rw [if_neg hpn, Finset.card_pair hn0.symm]
      rw [hcrt, hmodp, ih q hq_lt hq_sq hq_odd]
      have hpf_eq : d.primeFactors = insert p q.primeFactors := by
        rw [hq, Nat.primeFactors_mul hp.ne_zero hq_sq.ne_zero, hp.primeFactors]
        simp
      have hp_not_q : p ∉ q.primeFactors := by
        intro hpq
        have h1 : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
        have h2 : p ∣ Nat.gcd p q := Nat.dvd_gcd (dvd_refl p) h1
        rw [hcop.gcd_eq_one] at h2
        have := hp.one_lt; have := Nat.le_of_dvd (by norm_num) h2; omega
      rw [hpf_eq, prod_insert hp_not_q]

/-- For squarefree `q`, `∑_{a, b ∣ q, lcm a b = q} 1 / (a * b) = ∏_{p ∣ q} (2/p + 1/p^2)`. -/
private lemma sum_lcm_eq_prod {q : ℕ} (hq : Squarefree q) :
    ∑ ab ∈ (q.divisors ×ˢ q.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = q),
      (1 : ℝ) / ((ab.1 : ℝ) * ab.2) =
      ∏ p ∈ q.primeFactors, (2 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hq0 : q ≠ 0 := hq.ne_zero
    by_cases hq1 : q = 1
    · subst hq1
      have hset : ((1 : ℕ).divisors ×ˢ (1 : ℕ).divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = 1) =
          {(1, 1)} := by decide
      rw [hset]; norm_num
    · let p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      obtain ⟨r, hr⟩ := Nat.minFac_dvd q
      have hcop : p.Coprime r := (Nat.squarefree_mul_iff.mp (hr ▸ hq)).1
      have hr_sq : Squarefree r := (Nat.squarefree_mul_iff.mp (hr ▸ hq)).2.2
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sq.ne_zero
      have hr_lt : r < q := by rw [hr]; have := hp.one_lt; nlinarith
      have hp_not_r : p ∉ r.primeFactors := by
        intro hpr
        have h2 : p ∣ Nat.gcd p r := Nat.dvd_gcd (dvd_refl p) (Nat.dvd_of_mem_primeFactors hpr)
        rw [hcop.gcd_eq_one] at h2
        have := hp.one_lt; have := Nat.le_of_dvd (by norm_num) h2; omega
      have hpf : q.primeFactors = insert p r.primeFactors := by
        rw [hr, Nat.primeFactors_mul hp.ne_zero hr_sq.ne_zero, hp.primeFactors]; simp
      rw [hpf, prod_insert hp_not_r, ← ih r hr_lt hr_sq]
      set S_r := (r.divisors ×ˢ r.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = r)
      set S_q := (q.divisors ×ˢ q.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = q)
      let f1 : ℕ × ℕ → ℕ × ℕ := fun ab => (p * ab.1, ab.2)
      let f2 : ℕ × ℕ → ℕ × ℕ := fun ab => (ab.1, p * ab.2)
      let f3 : ℕ × ℕ → ℕ × ℕ := fun ab => (p * ab.1, p * ab.2)
      have hp_not_dvd_r_div : ∀ a ∈ r.divisors, ¬ p ∣ a := fun a ha hpa => by
        have : p ∣ r := dvd_trans hpa (Nat.dvd_of_mem_divisors ha)
        exact hp_not_r (Nat.mem_primeFactors.mpr ⟨hp, this, hr_sq.ne_zero⟩)
      have hpart : S_q = S_r.image f1 ∪ S_r.image f2 ∪ S_r.image f3 := by
        ext ⟨a, b⟩
        simp only [S_q, S_r, mem_union, mem_image, mem_filter, mem_product, Nat.mem_divisors,
          f1, f2, f3]
        constructor
        · rintro ⟨⟨⟨haq, _⟩, ⟨hbq, _⟩⟩, hlcm⟩
          have hpa_or_pb : p ∣ a ∨ p ∣ b := by
            have hp_lcm : p ∣ Nat.lcm a b := hlcm.symm ▸ (hr ▸ dvd_mul_right p r)
            have hp_mul : p ∣ a * b := dvd_trans hp_lcm (Nat.lcm_dvd_mul a b)
            exact hp.dvd_mul.mp hp_mul
          have hdiv_r : ∀ x, x ∣ q → ¬ p ∣ x → x ∣ r := fun x hxq hnpx => by
            rw [hr] at hxq
            exact (hp.coprime_iff_not_dvd.mpr hnpx).symm.dvd_of_dvd_mul_left hxq
          have hdiv_pr : ∀ x, x ∣ q → p ∣ x → x / p ∣ r := fun x hxq hpx => by
            obtain ⟨y, hy⟩ := hpx
            rw [hy, Nat.mul_div_cancel_left y hp.pos]
            rw [hy, hr] at hxq
            exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hxq
          by_cases hpa : p ∣ a
          · by_cases hpb : p ∣ b
            · right
              refine ⟨(a / p, b / p), ⟨⟨⟨hdiv_pr a haq hpa, hr_sq.ne_zero⟩,
                ⟨hdiv_pr b hbq hpb, hr_sq.ne_zero⟩⟩, ?_⟩,
                Prod.ext (Nat.mul_div_cancel' hpa) (Nat.mul_div_cancel' hpb)⟩
              have h1 : p * Nat.lcm (a / p) (b / p) = p * r := by
                rw [← Nat.lcm_mul_left, Nat.mul_div_cancel' hpa, Nat.mul_div_cancel' hpb, hlcm, hr]
              exact Nat.eq_of_mul_eq_mul_left hp.pos h1
            · left; left
              refine ⟨(a / p, b), ⟨⟨⟨hdiv_pr a haq hpa, hr_sq.ne_zero⟩,
                ⟨hdiv_r b hbq hpb, hr_sq.ne_zero⟩⟩, ?_⟩,
                Prod.ext (Nat.mul_div_cancel' hpa) rfl⟩
              have hcop_pb : p.Coprime b := hp.coprime_iff_not_dvd.mpr hpb
              have h1 : p * Nat.lcm (a / p) b = p * r := by
                rw [← lcm_mul_left_of_coprime hcop_pb, Nat.mul_div_cancel' hpa, hlcm, hr]
              exact Nat.eq_of_mul_eq_mul_left hp.pos h1
          · have hpb : p ∣ b := hpa_or_pb.resolve_left hpa
            left; right
            refine ⟨(a, b / p), ⟨⟨⟨hdiv_r a haq hpa, hr_sq.ne_zero⟩,
              ⟨hdiv_pr b hbq hpb, hr_sq.ne_zero⟩⟩, ?_⟩,
              Prod.ext rfl (Nat.mul_div_cancel' hpb)⟩
            have hcop_pa : p.Coprime a := hp.coprime_iff_not_dvd.mpr hpa
            have h1 : p * Nat.lcm a (b / p) = p * r := by
              rw [Nat.lcm_comm a (b / p), ← lcm_mul_left_of_coprime hcop_pa,
                Nat.mul_div_cancel' hpb, Nat.lcm_comm, hlcm, hr]
            exact Nat.eq_of_mul_eq_mul_left hp.pos h1
        · rintro ((⟨⟨a', b'⟩, ⟨⟨⟨ha', _⟩, ⟨hb', _⟩⟩, hlcm'⟩, hEq⟩ |
            ⟨⟨a', b'⟩, ⟨⟨⟨ha', _⟩, ⟨hb', _⟩⟩, hlcm'⟩, hEq⟩) |
            ⟨⟨a', b'⟩, ⟨⟨⟨ha', _⟩, ⟨hb', _⟩⟩, hlcm'⟩, hEq⟩)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            refine ⟨⟨⟨hr ▸ mul_dvd_mul_left p ha', hq0⟩, ⟨hr ▸ dvd_mul_of_dvd_right hb' p, hq0⟩⟩, ?_⟩
            rw [lcm_mul_left_of_coprime (hcop.coprime_dvd_right hb'), hlcm', hr]
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            refine ⟨⟨⟨hr ▸ dvd_mul_of_dvd_right ha' p, hq0⟩, ⟨hr ▸ mul_dvd_mul_left p hb', hq0⟩⟩, ?_⟩
            rw [Nat.lcm_comm, lcm_mul_left_of_coprime (hcop.coprime_dvd_right ha'),
              Nat.lcm_comm, hlcm', hr]
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            refine ⟨⟨⟨hr ▸ mul_dvd_mul_left p ha', hq0⟩, ⟨hr ▸ mul_dvd_mul_left p hb', hq0⟩⟩, ?_⟩
            rw [Nat.lcm_mul_left, hlcm', hr]
      have hd12 : Disjoint (S_r.image f1) (S_r.image f2) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rw [mem_image] at h1 h2
        obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := h1
        obtain ⟨⟨a₂, b₂⟩, h₂, heq⟩ := h2
        dsimp only [f1, f2] at heq
        have hpa2 : p ∣ a₂ := ⟨a₁, (Prod.mk.inj heq).1⟩
        exact hp_not_dvd_r_div a₂ (mem_product.mp (mem_filter.mp h₂).1).1 hpa2
      have hd12_3 : Disjoint (S_r.image f1 ∪ S_r.image f2) (S_r.image f3) := by
        rw [Finset.disjoint_left]
        intro x h12 h3
        rw [mem_union, mem_image, mem_image] at h12
        rw [mem_image] at h3
        obtain ⟨⟨a₃, b₃⟩, _, rfl⟩ := h3
        rcases h12 with ⟨⟨a₁, b₁⟩, h₁, heq⟩ | ⟨⟨a₂, b₂⟩, h₂, heq⟩
        · dsimp only [f1, f3] at heq
          have hpb1 : p ∣ b₁ := ⟨b₃, (Prod.mk.inj heq).2⟩
          exact hp_not_dvd_r_div b₁ (mem_product.mp (mem_filter.mp h₁).1).2 hpb1
        · dsimp only [f2, f3] at heq
          have hpa2 : p ∣ a₂ := ⟨a₃, (Prod.mk.inj heq).1⟩
          exact hp_not_dvd_r_div a₂ (mem_product.mp (mem_filter.mp h₂).1).1 hpa2
      rw [hpart, sum_union hd12_3, sum_union hd12]
      have hinj1 : Function.Injective f1 := fun _ _ h =>
        Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).1) (Prod.mk.inj h).2
      have hinj2 : Function.Injective f2 := fun _ _ h =>
        Prod.ext (Prod.mk.inj h).1 (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).2)
      have hinj3 : Function.Injective f3 := fun _ _ h =>
        Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).1)
          (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).2)
      rw [sum_image (fun _ _ _ _ h => hinj1 h),
          sum_image (fun _ _ _ _ h => hinj2 h),
          sum_image (fun _ _ _ _ h => hinj3 h)]
      simp only [f1, f2, f3, Nat.cast_mul]
      have hs1 : ∑ x ∈ S_r, (1 : ℝ) / ((p : ℝ) * x.1 * x.2) =
          (1 / (p : ℝ)) * ∑ x ∈ S_r, (1 : ℝ) / ((x.1 : ℝ) * x.2) := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      have hs2 : ∑ x ∈ S_r, (1 : ℝ) / ((x.1 : ℝ) * ((p : ℝ) * x.2)) =
          (1 / (p : ℝ)) * ∑ x ∈ S_r, (1 : ℝ) / ((x.1 : ℝ) * x.2) := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      have hs3 : ∑ x ∈ S_r, (1 : ℝ) / ((p : ℝ) * x.1 * ((p : ℝ) * x.2)) =
          (1 / (p : ℝ) ^ 2) * ∑ x ∈ S_r, (1 : ℝ) / ((x.1 : ℝ) * x.2) := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      rw [hs1, hs2, hs3]
      ring

/-- Lower bound on `∑_{a ≤ R, sqfree, coprime 2n} 1/a` via unique factorization into
`(squarefree coprime to 2n) * square * (2n-smooth part)`. -/
private lemma sum_inv_sqfree_coprime_ge (n R : ℕ) (hn : 0 < n) (hR : 1 ≤ R) :
    Real.log R ≤ (∑ a ∈ (Icc 1 R).filter (fun a => Squarefree a ∧ a.Coprime (2 * n)), (1 : ℝ) / a) *
      2 * ((2 * n : ℝ) / Nat.totient (2 * n)) := by
  set A_R := (Icc 1 R).filter (fun a => Squarefree a ∧ a.Coprime (2 * n))
  set pf := (2 * n).primeFactors
  have hlog_le : Real.log R ≤ ∑ m ∈ Icc 1 R, (1 : ℝ) / m := by
    have h1 := log_add_one_le_harmonic R
    have h2 : Real.log R ≤ Real.log ((R + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hR) (by push_cast; linarith)
    have h3 : (harmonic R : ℝ) = ∑ m ∈ Icc 1 R, (1 : ℝ) / m := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine sum_congr rfl fun i _ => by rw [one_div]
    linarith
  let uPart : ℕ → ℕ := fun m => ∏ p ∈ pf, p ^ (m.factorization p)
  let mRem : ℕ → ℕ := fun m => m / uPart m
  let aPart : ℕ → ℕ := fun m => ∏ p ∈ (mRem m).primeFactors, if Odd ((mRem m).factorization p) then p else 1
  let sPart : ℕ → ℕ := fun m => ∏ p ∈ (mRem m).primeFactors, p ^ ((mRem m).factorization p / 2)
  have hfactor : ∀ m ∈ Icc 1 R,
      m = aPart m * (sPart m) ^ 2 * uPart m ∧
      aPart m ∈ A_R ∧ sPart m ∈ Icc 1 R ∧
      (∀ p ∈ pf, m.factorization p ≤ R) := by
    intro m hm
    have hm_pos : 0 < m := (mem_Icc.mp hm).1
    have hm_le : m ≤ R := (mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hu_dvd : uPart m ∣ m := by
      have h1 : uPart m = ∏ p ∈ pf ∩ m.primeFactors, p ^ (m.factorization p) := by
        symm
        refine Finset.prod_subset inter_subset_left fun p hppf hpnot => ?_
        have hnotm : p ∉ m.primeFactors := fun h => hpnot (mem_inter.mpr ⟨hppf, h⟩)
        have hzero : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hnotm
        simp [hzero]
      rw [h1]
      calc ∏ p ∈ pf ∩ m.primeFactors, p ^ (m.factorization p)
          ∣ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
            Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
        _ = m := by
            rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hm0]
    have hu_pos : 0 < uPart m := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hm'_pos : 0 < mRem m := Nat.div_pos (Nat.le_of_dvd hm_pos hu_dvd) hu_pos
    have hm'_ne : mRem m ≠ 0 := hm'_pos.ne'
    have hm'_eq : mRem m = aPart m * (sPart m) ^ 2 := by
      rw [← Nat.prod_factorization_pow_eq_self hm'_ne, Nat.prod_factorization_eq_prod_primeFactors]
      dsimp only [aPart, sPart]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [← pow_mul]
      rcases Nat.even_or_odd ((mRem m).factorization p) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hnotodd : ¬ Odd ((mRem m).factorization p) := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
        simp only [hnotodd, ↓reduceIte, one_mul]
        congr 1; omega
      · have hodd : Odd ((mRem m).factorization p) := ⟨k, hk⟩
        simp only [hodd, ↓reduceIte]
        rw [← pow_succ']
        congr 1; omega
    have hmul_eq : m = aPart m * (sPart m) ^ 2 * uPart m := by
      rw [← hm'_eq, Nat.div_mul_cancel hu_dvd]
    have hm'_cop : (mRem m).Coprime (2 * n) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd (mRem m) (2 * n)).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp_m' : p ∣ mRem m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp_2n : p ∣ 2 * n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hppf : p ∈ pf := Nat.mem_primeFactors.mpr ⟨hp, hp_2n, by omega⟩
      have hpm : p ^ (m.factorization p + 1) ∣ m := by
        have h1 : p ^ (m.factorization p) ∣ uPart m := dvd_prod_of_mem (fun q => q ^ m.factorization q) hppf
        have h2 : p ^ (m.factorization p + 1) ∣ uPart m * mRem m := by
          rw [pow_succ]; exact mul_dvd_mul h1 hp_m'
        rwa [Nat.mul_div_cancel' hu_dvd] at h2
      have hle := (hp.pow_dvd_iff_le_factorization hm0).mp hpm
      omega
    have ha_sq : Squarefree (aPart m) := by
      dsimp only [aPart]
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
      · dsimp only [Function.onFun]
        split_ifs
        · rw [← Nat.coprime_iff_isRelPrime]
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hpq
        · exact isRelPrime_one_right
        · exact isRelPrime_one_left
        · exact isRelPrime_one_left
      · split_ifs
        · exact (Nat.prime_of_mem_primeFactors hp).squarefree
        · exact squarefree_one
    have ha_dvd_m' : aPart m ∣ mRem m := ⟨(sPart m) ^ 2, hm'_eq⟩
    have ha_cop : (aPart m).Coprime (2 * n) := hm'_cop.coprime_dvd_left ha_dvd_m'
    have ha_pos : 0 < aPart m := Nat.pos_of_ne_zero ha_sq.ne_zero
    have hs_pos : 0 < sPart m := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have ha_le : aPart m ≤ R := (Nat.le_of_dvd hm_pos (dvd_trans ha_dvd_m' (Nat.div_dvd_of_dvd hu_dvd))).trans hm_le
    have hs_le : sPart m ≤ R := by
      have hs_dvd : sPart m ∣ mRem m := dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) ⟨aPart m, by linarith⟩
      exact (Nat.le_of_dvd hm_pos (dvd_trans hs_dvd (Nat.div_dvd_of_dvd hu_dvd))).trans hm_le
    have hfac_le : ∀ p ∈ pf, m.factorization p ≤ R := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpow_le : p ^ (m.factorization p) ≤ m :=
        Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p)
      have hlt : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
      have h2p : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      omega
    exact ⟨hmul_eq, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_sq, ha_cop⟩,
      mem_Icc.mpr ⟨hs_pos, hs_le⟩, hfac_le⟩
  let T_exp : Finset (∀ _ : {p // p ∈ pf}, ℕ) :=
    Fintype.piFinset fun _ => range (R + 1)
  let phi : ℕ → (ℕ × ℕ) × (∀ _ : {p // p ∈ pf}, ℕ) :=
    fun m => ((aPart m, sPart m), fun p => m.factorization p.1)
  have hinj : Set.InjOn phi (Icc 1 R) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (hfactor m₁ hm₁).1
    have h2 := (hfactor m₂ hm₂).1
    have hp1 : aPart m₁ = aPart m₂ := congrArg (fun x => x.1.1) heq
    have hp2 : sPart m₁ = sPart m₂ := congrArg (fun x => x.1.2) heq
    have hp3 : ∀ p : {p // p ∈ pf}, m₁.factorization p.1 = m₂.factorization p.1 :=
      fun p => congrFun (congrArg Prod.snd heq) p
    have hu : uPart m₁ = uPart m₂ := by
      dsimp only [uPart]
      refine prod_congr rfl fun p hp => ?_
      rw [hp3 ⟨p, hp⟩]
    rw [h1, h2, hp1, hp2, hu]
  have hmaps : (Icc 1 R).image phi ⊆ (A_R ×ˢ Icc 1 R) ×ˢ T_exp := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have hf := hfactor m hm
    simp only [mem_product, T_exp, Fintype.mem_piFinset, mem_range, phi]
    exact ⟨⟨hf.2.1, hf.2.2.1⟩, fun p => Nat.lt_succ_of_le (hf.2.2.2 p.1 p.2)⟩
  let val : (ℕ × ℕ) × (∀ _ : {p // p ∈ pf}, ℕ) → ℝ :=
    fun x => ((1 : ℝ) / x.1.1) * ((1 : ℝ) / (x.1.2 : ℝ) ^ 2) *
      ∏ p : {p // p ∈ pf}, (1 / (p.1 : ℝ)) ^ (x.2 p)
  have hsum_le : ∑ m ∈ Icc 1 R, (1 : ℝ) / m ≤
      ∑ x ∈ (A_R ×ˢ Icc 1 R) ×ˢ T_exp, val x := by
    calc ∑ m ∈ Icc 1 R, (1 : ℝ) / m
        = ∑ m ∈ Icc 1 R, val (phi m) := by
          refine sum_congr rfl fun m hm => ?_
          have hfac := (hfactor m hm).1
          dsimp only [val, phi]
          have hu_inv : ∏ p : {p // p ∈ pf}, (1 / (p.1 : ℝ)) ^ (m.factorization p.1) =
              (1 : ℝ) / (uPart m : ℝ) := by
            dsimp only [uPart]
            have h1 : ∏ p : {p // p ∈ pf}, (1 / (p.1 : ℝ)) ^ (m.factorization p.1) =
                ∏ p ∈ pf, (1 / (p : ℝ)) ^ (m.factorization p) :=
              Finset.prod_coe_sort pf (fun p => (1 / (p : ℝ)) ^ (m.factorization p))
            rw [h1]
            simp only [one_div, inv_pow, Finset.prod_inv_distrib, Nat.cast_prod, Nat.cast_pow]
          rw [hu_inv]
          conv_lhs => rw [hfac]
          push_cast
          ring
      _ = ∑ x ∈ (Icc 1 R).image phi, val x := (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ (A_R ×ˢ Icc 1 R) ×ˢ T_exp, val x :=
          sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by dsimp only [val]; positivity
  have hrhs_eq : ∑ x ∈ (A_R ×ˢ Icc 1 R) ×ˢ T_exp, val x =
      (∑ a ∈ A_R, (1 : ℝ) / a) * (∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 2) *
      ∏ p : {p // p ∈ pf}, ∑ k ∈ range (R + 1), (1 / (p.1 : ℝ)) ^ k := by
    have hprod_sum : ∑ f ∈ T_exp, ∏ p : {p // p ∈ pf}, (1 / (p.1 : ℝ)) ^ (f p) =
        ∏ p : {p // p ∈ pf}, ∑ k ∈ range (R + 1), (1 / (p.1 : ℝ)) ^ k := by
      dsimp only [T_exp]
      exact (Finset.prod_univ_sum (t := fun _ : {p // p ∈ pf} => range (R + 1))
        (f := fun (p : {p // p ∈ pf}) (k : ℕ) => (1 / (p.1 : ℝ)) ^ k)).symm
    dsimp only [val]
    rw [Finset.sum_product, ← hprod_sum]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hgeom : ∏ p : {p // p ∈ pf}, ∑ k ∈ range (R + 1), (1 / (p.1 : ℝ)) ^ k ≤
      (2 * n : ℝ) / Nat.totient (2 * n) := by
    have h2n_pos : 0 < 2 * n := by omega
    have hphi := nat_div_totient_eq_prod h2n_pos
    rw [show ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) by push_cast; rfl] at hphi
    rw [hphi, ← Finset.prod_coe_sort pf (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    refine prod_le_prod (fun p _ => sum_nonneg fun _ _ => by positivity) fun p _ => ?_
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
    have hr_lt : (1 / (p.1 : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    rw [geom_sum_eq hr_lt.ne (R + 1)]
    have h1 : ((1 / (p.1 : ℝ)) ^ (R + 1) - 1) / ((1 / (p.1 : ℝ)) - 1) =
        (1 - (1 / (p.1 : ℝ)) ^ (R + 1)) / (1 - 1 / (p.1 : ℝ)) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [h1]
    have hpow_nn : 0 ≤ (1 / (p.1 : ℝ)) ^ (R + 1) := by positivity
    have h2 : (1 - (1 / (p.1 : ℝ)) ^ (R + 1)) / (1 - 1 / (p.1 : ℝ)) ≤
        1 / (1 - 1 / (p.1 : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    refine h2.trans (le_of_eq ?_)
    have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
    have hp1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  have hsq2 : ∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := sum_inv_sq_le_two R
  have hAR_nonneg : 0 ≤ ∑ a ∈ A_R, (1 : ℝ) / a := sum_nonneg fun _ _ => by positivity
  calc Real.log R
      ≤ ∑ m ∈ Icc 1 R, (1 : ℝ) / m := hlog_le
    _ ≤ ∑ x ∈ (A_R ×ˢ Icc 1 R) ×ˢ T_exp, val x := hsum_le
    _ = (∑ a ∈ A_R, (1 : ℝ) / a) * (∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 2) *
        ∏ p : {p // p ∈ pf}, ∑ k ∈ range (R + 1), (1 / (p.1 : ℝ)) ^ k := hrhs_eq
    _ ≤ (∑ a ∈ A_R, (1 : ℝ) / a) * 2 * ((2 * n : ℝ) / Nat.totient (2 * n)) := by
        have hstep1 : (∑ a ∈ A_R, (1 : ℝ) / a) * (∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 2) ≤
            (∑ a ∈ A_R, (1 : ℝ) / a) * 2 :=
          mul_le_mul_of_nonneg_left hsq2 hAR_nonneg
        exact mul_le_mul hstep1 hgeom (by positivity) (by positivity)

/-- Periodicity count: for odd squarefree `d` and `N ≤ n`, the number of `m ∈ [1, N]` with
`d ∣ m * (n - m)` lies in `[(N / d) * ω(d), (N / d + 1) * ω(d)]`. -/
private lemma card_quad_dvd_Icc_bounds {n N d : ℕ} (hNn : N ≤ n)
    (hd_sq : Squarefree d) (hd_odd : Odd d) :
    let ωd : ℕ := ∏ p ∈ d.primeFactors, if p ∣ 2 * n then 1 else 2
    (N / d) * ωd ≤ ((Icc 1 N).filter (fun m => d ∣ m * (n - m))).card ∧
    ((Icc 1 N).filter (fun m => d ∣ m * (n - m))).card ≤ (N / d + 1) * ωd := by
  intro ωd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
  have : NeZero d := ⟨hd_pos.ne'⟩
  set sols := (univ : Finset (ZMod d)).filter (fun x => x * ((n : ZMod d) - x) = 0)
  have hsols_card : sols.card = ωd := card_quad_roots_zmod d hd_sq hd_odd
  have hdvd_iff : ∀ m ∈ Icc 1 N, d ∣ m * (n - m) ↔ (m : ZMod d) ∈ sols := by
    intro m hm
    have hmn : m ≤ n := (mem_Icc.mp hm).2.trans hNn
    simp only [sols, mem_filter, mem_univ, true_and]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hmn]
  have hblock : ∀ j < N / d,
      ((Icc (j * d + 1) ((j + 1) * d)).filter (fun m => d ∣ m * (n - m))).card = ωd := by
    intro j hj
    have hjd : (j + 1) * d = j * d + d := by ring
    rw [← hsols_card]
    refine Finset.card_bij (fun m _ => (m : ZMod d)) ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      have hmN : m ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by
        have hmul : (j + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hj
        have hle : (N / d) * d ≤ N := Nat.div_mul_le_self N d
        omega⟩
      exact (hdvd_iff m hmN).mp hm.2
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [mem_filter, mem_Icc] at hm₁ hm₂
      have hmod : m₁ ≡ m₂ [MOD d] := (ZMod.natCast_eq_natCast_iff m₁ m₂ d).mp heq
      rcases le_total m₁ m₂ with hle | hle
      · have hd_sub : d ∣ m₂ - m₁ := (Nat.modEq_iff_dvd' hle).mp hmod
        rcases eq_or_ne (m₂ - m₁) 0 with h0 | hne
        · omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd_sub; omega
      · have hd_sub : d ∣ m₁ - m₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        rcases eq_or_ne (m₁ - m₂) 0 with h0 | hne
        · omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd_sub; omega
    · intro x hx
      let r : ℕ := ((x - ((j * d + 1 : ℕ) : ZMod d)).val)
      have hr_lt : r < d := ZMod.val_lt _
      let m := j * d + 1 + r
      have hm_mem : m ∈ Icc (j * d + 1) ((j + 1) * d) := by
        rw [mem_Icc]; constructor <;> omega
      have hm_cast : (m : ZMod d) = x := by
        dsimp only [m, r]
        push_cast
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have hmN : m ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by
        have hmul : (j + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hj
        have hle : (N / d) * d ≤ N := Nat.div_mul_le_self N d
        omega⟩
      exact ⟨m, mem_filter.mpr ⟨hm_mem, (hdvd_iff m hmN).mpr (hm_cast.symm ▸ hx)⟩, hm_cast⟩
  have hrem_blk : ((Icc ((N / d) * d + 1) N).filter (fun m => d ∣ m * (n - m))).card ≤ ωd := by
    rw [← hsols_card]
    refine Finset.card_le_card_of_injOn (fun m => (m : ZMod d)) ?_ ?_
    · intro m hm
      simp only [mem_coe, mem_filter, mem_Icc] at hm ⊢
      exact (hdvd_iff m (mem_Icc.mpr ⟨by omega, hm.1.2⟩)).mp hm.2
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [mem_coe, mem_filter, mem_Icc] at hm₁ hm₂
      have hmod : m₁ ≡ m₂ [MOD d] := (ZMod.natCast_eq_natCast_iff m₁ m₂ d).mp heq
      have hN_lt : N < (N / d) * d + d := by
        have := Nat.div_add_mod N d
        have := Nat.mod_lt N hd_pos
        nlinarith
      rcases le_total m₁ m₂ with hle | hle
      · have hd_sub : d ∣ m₂ - m₁ := (Nat.modEq_iff_dvd' hle).mp hmod
        rcases eq_or_ne (m₂ - m₁) 0 with h0 | hne
        · omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd_sub; omega
      · have hd_sub : d ∣ m₁ - m₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        rcases eq_or_ne (m₁ - m₂) 0 with h0 | hne
        · omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd_sub; omega
  have hdecomp : Icc 1 N =
      (range (N / d)).biUnion (fun j => Icc (j * d + 1) ((j + 1) * d)) ∪
      Icc ((N / d) * d + 1) N := by
    ext m
    simp only [mem_union, mem_biUnion, mem_range, mem_Icc]
    constructor
    · rintro ⟨hm1, hmN⟩
      by_cases hbig : (N / d) * d + 1 ≤ m
      · exact Or.inr ⟨hbig, hmN⟩
      · left
        refine ⟨(m - 1) / d, ?_, ?_, ?_⟩
        · have : m - 1 < (N / d) * d := by omega
          exact (Nat.div_lt_iff_lt_mul hd_pos).mpr this
        · have := Nat.div_mul_le_self (m - 1) d; omega
        · have h1 := Nat.div_add_mod (m - 1) d
          have h2 := Nat.mod_lt (m - 1) hd_pos
          have h3 : ((m - 1) / d + 1) * d = d * ((m - 1) / d) + d := by ring
          omega
    · rintro (⟨j, hj, hm1, hm2⟩ | ⟨hm1, hm2⟩)
      · have hmul : (j + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hj
        have hle : (N / d) * d ≤ N := Nat.div_mul_le_self N d
        exact ⟨by omega, by omega⟩
      · exact ⟨by omega, hm2⟩
  have hdisj_rem : Disjoint ((range (N / d)).biUnion (fun j => Icc (j * d + 1) ((j + 1) * d)))
      (Icc ((N / d) * d + 1) N) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [mem_biUnion, mem_range, mem_Icc] at h1 h2
    obtain ⟨j, hj, _, hm2⟩ := h1
    have hmul : (j + 1) * d ≤ (N / d) * d := Nat.mul_le_mul_right d hj
    omega
  have hpair : Set.PairwiseDisjoint (range (N / d) : Set ℕ)
      (fun j => Icc (j * d + 1) ((j + 1) * d)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [mem_Icc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * d ≤ j₂ * d := Nat.mul_le_mul_right d hlt; omega
    · have : (j₂ + 1) * d ≤ j₁ * d := Nat.mul_le_mul_right d hgt; omega
  have hcard_eq : ((Icc 1 N).filter (fun m => d ∣ m * (n - m))).card =
      (N / d) * ωd + ((Icc ((N / d) * d + 1) N).filter (fun m => d ∣ m * (n - m))).card := by
    rw [hdecomp, filter_union, card_union_of_disjoint (hdisj_rem.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    rw [filter_biUnion, card_biUnion]
    · calc ∑ j ∈ range (N / d), ((Icc (j * d + 1) ((j + 1) * d)).filter (fun m => d ∣ m * (n - m))).card
          = ∑ _j ∈ range (N / d), ωd := sum_congr rfl fun j hj => hblock j (mem_range.mp hj)
        _ = (N / d) * ωd := by simp
    · exact fun j₁ hj₁ j₂ hj₂ hne =>
        (hpair hj₁ hj₂ hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [hcard_eq]
  exact ⟨Nat.le_add_right _ _, by nlinarith⟩

/-- Lower bound on the Selberg sieve denominator `Sz = ∑_{l ∣ P, l ≤ z} g(l)` for Goldbach. -/
private lemma goldbach_sz_lower {n z : ℕ} (s : BoundingSieve)
    (hn : 10000 ≤ n) (hz4 : 4 ≤ z) (hz_gt : n < (z + 1) ^ 5)
    (hP_prime_dvd : ∀ p : ℕ, p.Prime → (p ∣ s.prodPrimes ↔ 3 ≤ p ∧ p ≤ z))
    (hnu_odd : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → ¬ p ∣ 2 * n → s.nu p = 2 / (p : ℝ)) :
    (Real.log n / (40 * ((2 * n : ℝ) / Nat.totient (2 * n)))) ^ 2 ≤
      ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l := by
  set P := s.prodPrimes
  have hP_sq : Squarefree P := s.prodPrimes_squarefree
  set D := P.divisors.filter (· ≤ z)
  set Sz := ∑ l ∈ D, s.selbergTerms l
  set R := Nat.sqrt z
  have hR_ge2 : 2 ≤ R := Nat.le_sqrt.mpr (by omega)
  set A_R := (Icc 1 R).filter (fun a => Squarefree a ∧ a.Coprime (2 * n))
  have hSz_ge_sq : (∑ a ∈ A_R, (1 : ℝ) / a) ^ 2 ≤ Sz := by
    rw [sq, sum_mul_sum, ← Finset.sum_product']
    set D_cop := D.filter (fun q => q.Coprime (2 * n))
    have hD_sub : D_cop ⊆ D := filter_subset _ _
    have hSz_ge_cop : ∑ q ∈ D_cop, s.selbergTerms q ≤ Sz :=
      sum_le_sum_of_subset_of_nonneg hD_sub fun q hq _ =>
        le_of_lt (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1))
    have hpair_mem : ∀ ab ∈ A_R ×ˢ A_R, Nat.lcm ab.1 ab.2 ∈ D_cop := by
      intro ⟨a, b⟩ hab
      simp only [mem_product, A_R, mem_filter, mem_Icc] at hab
      simp only [D_cop, D, mem_filter, Nat.mem_divisors]
      have hlcm_sq : Squarefree (Nat.lcm a b) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        have ha0 : a ≠ 0 := by omega
        have hb0 : b ≠ 0 := by omega
        have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
        have hfac : 2 ≤ (Nat.lcm a b).factorization p :=
          (hp.pow_dvd_iff_le_factorization hlcm0).mp (by rwa [sq])
        rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply] at hfac
        have hfa : a.factorization p ≤ 1 := by
          by_contra hgt
          have : p ^ 2 ∣ a := (hp.pow_dvd_iff_le_factorization ha0).mpr (by omega)
          exact Nat.squarefree_iff_prime_squarefree.mp hab.1.2.1 p hp (by rwa [← sq])
        have hfb : b.factorization p ≤ 1 := by
          by_contra hgt
          have : p ^ 2 ∣ b := (hp.pow_dvd_iff_le_factorization hb0).mpr (by omega)
          exact Nat.squarefree_iff_prime_squarefree.mp hab.2.2.1 p hp (by rwa [← sq])
        omega
      have hlcm_cop : (Nat.lcm a b).Coprime (2 * n) := by
        have hmul : (a * b).Coprime (2 * n) := hab.1.2.2.mul_left hab.2.2.2
        exact hmul.coprime_dvd_left (Nat.lcm_dvd_mul a b)
      have hlcm_le : Nat.lcm a b ≤ z := by
        calc Nat.lcm a b ≤ a * b := lcm_le_mul' hab.1.1.1 hab.2.1.1
          _ ≤ R * R := Nat.mul_le_mul hab.1.1.2 hab.2.1.2
          _ ≤ z := Nat.sqrt_le z
      have hlcm_dvd_P : Nat.lcm a b ∣ P := by
        rw [← Nat.prod_primeFactors_of_squarefree hlcm_sq]
        have hsub_pf : (Nat.lcm a b).primeFactors ⊆ P.primeFactors := by
          intro p hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hp_dvd : p ∣ Nat.lcm a b := Nat.dvd_of_mem_primeFactors hp
          have hp_le : p ≤ z := (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) hp_dvd).trans hlcm_le
          have hp_ne2 : p ≠ 2 := by
            rintro rfl
            have h2dvd : 2 ∣ Nat.gcd (Nat.lcm a b) (2 * n) :=
              Nat.dvd_gcd hp_dvd (dvd_mul_right 2 n)
            rw [hlcm_cop.gcd_eq_one] at h2dvd
            omega
          have hpP : p ∣ P := (hP_prime_dvd p hp_prime).mpr ⟨by have := hp_prime.two_le; omega, hp_le⟩
          exact Nat.mem_primeFactors.mpr ⟨hp_prime, hpP, hP_sq.ne_zero⟩
        calc ∏ p ∈ (Nat.lcm a b).primeFactors, p ∣ ∏ p ∈ P.primeFactors, p :=
              Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf
          _ = P := Nat.prod_primeFactors_of_squarefree hP_sq
      exact ⟨⟨⟨hlcm_dvd_P, hP_sq.ne_zero⟩, hlcm_le⟩, hlcm_cop⟩
    have hgroup : ∑ ab ∈ A_R ×ˢ A_R, ((1 : ℝ) / ab.1) * ((1 : ℝ) / ab.2) ≤
        ∑ q ∈ D_cop, s.selbergTerms q := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := A_R ×ˢ A_R) (t := D_cop)
        (g := fun ab : ℕ × ℕ => Nat.lcm ab.1 ab.2)
        (f := fun ab : ℕ × ℕ => ((1 : ℝ) / ab.1) * ((1 : ℝ) / ab.2)) hpair_mem
      rw [← hfib]
      refine sum_le_sum fun q hq => ?_
      simp only [D_cop, D, mem_filter, Nat.mem_divisors] at hq
      have hqP : q ∣ P := hq.1.1.1
      have hq_sq : Squarefree q := hP_sq.squarefree_of_dvd hqP
      have hq_cop : q.Coprime (2 * n) := hq.2
      have hsub_fib : (A_R ×ˢ A_R).filter (fun ab => Nat.lcm ab.1 ab.2 = q) ⊆
          (q.divisors ×ˢ q.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = q) := by
        intro ⟨a, b⟩ hab
        simp only [mem_filter, mem_product, Nat.mem_divisors] at hab ⊢
        exact ⟨⟨⟨hab.2 ▸ Nat.dvd_lcm_left a b, hq_sq.ne_zero⟩,
          ⟨hab.2 ▸ Nat.dvd_lcm_right a b, hq_sq.ne_zero⟩⟩, hab.2⟩
      calc ∑ ab ∈ (A_R ×ˢ A_R).filter (fun ab => Nat.lcm ab.1 ab.2 = q),
            ((1 : ℝ) / ab.1) * ((1 : ℝ) / ab.2)
          ≤ ∑ ab ∈ (q.divisors ×ˢ q.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = q),
            (1 : ℝ) / ((ab.1 : ℝ) * ab.2) := by
              have heq_fn : ∀ ab : ℕ × ℕ, ((1 : ℝ) / ab.1) * ((1 : ℝ) / ab.2) =
                  (1 : ℝ) / ((ab.1 : ℝ) * ab.2) := fun _ => by ring
              simp_rw [heq_fn]
              exact sum_le_sum_of_subset_of_nonneg hsub_fib fun _ _ _ => by positivity
        _ = ∏ p ∈ q.primeFactors, (2 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := sum_lcm_eq_prod hq_sq
        _ ≤ ∏ p ∈ q.primeFactors, s.selbergTerms p := by
              refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
              have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
              have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors hp
              have hp_not_2n : ¬ p ∣ 2 * n := by
                intro h2n
                have hd1 : p ∣ Nat.gcd q (2 * n) := Nat.dvd_gcd hp_dvd_q h2n
                rw [hq_cop.gcd_eq_one] at hd1
                have := hp_prime.one_lt; have := Nat.le_of_dvd (by norm_num) hd1; omega
              have hpP : p ∣ P := dvd_trans hp_dvd_q hqP
              have hp3 : 3 ≤ p := ((hP_prime_dvd p hp_prime).mp hpP).1
              have hgp : s.selbergTerms p = 2 / ((p : ℝ) - 2) := by
                have hnup : s.nu p = 2 / (p : ℝ) := hnu_odd p hp_prime hpP hp_not_2n
                rw [BoundingSieve.selbergTerms_apply, hp_prime.primeFactors, prod_singleton, hnup]
                have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
                have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
                have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
                field_simp [hp0, hp2]
              rw [hgp]
              have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
              have h1 : 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 = (2 * (p : ℝ) + 1) / (p : ℝ) ^ 2 := by
                field_simp
              rw [h1, div_le_div_iff₀ (by positivity) (by linarith)]
              nlinarith
        _ = s.selbergTerms q := by
              rw [← s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
                Nat.prod_primeFactors_of_squarefree hq_sq]
    exact hgroup.trans hSz_ge_cop
  have hlogR_ge : Real.log n / 20 ≤ Real.log R := by
    have hz6 : 6 ≤ z := by
      by_contra hlt
      have hz5 : z + 1 ≤ 6 := by omega
      have : (z + 1) ^ 5 ≤ 6 ^ 5 := Nat.pow_le_pow_left hz5 5
      omega
    have hz_lt : z < (R + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt z
      rwa [sq]
    have h3R : z + 1 ≤ 3 * R ^ 2 := by nlinarith
    have hn_le_R20 : (n : ℝ) ≤ (R : ℝ) ^ 20 := by
      have h1 : n ≤ (3 * R ^ 2) ^ 5 := (le_of_lt hz_gt).trans (Nat.pow_le_pow_left h3R 5)
      have h2 : (3 * R ^ 2) ^ 5 = 243 * R ^ 10 := by ring
      have h3 : 243 ≤ R ^ 10 := by
        calc 243 ≤ 2 ^ 10 := by norm_num
          _ ≤ R ^ 10 := Nat.pow_le_pow_left hR_ge2 10
      have h4 : n ≤ R ^ 20 := by
        calc n ≤ 243 * R ^ 10 := h2 ▸ h1
          _ ≤ R ^ 10 * R ^ 10 := Nat.mul_le_mul_right _ h3
          _ = R ^ 20 := by ring
      exact_mod_cast h4
    have hlog := Real.log_le_log (by positivity) hn_le_R20
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hAR_ge := sum_inv_sqfree_coprime_ge n R (by omega) (by omega)
  have hphi_pos : (0 : ℝ) < (2 * n : ℝ) / Nat.totient (2 * n) := by
    have : 0 < Nat.totient (2 * n) := Nat.totient_pos.mpr (by omega)
    positivity
  have hA_ge : Real.log n / (40 * ((2 * n : ℝ) / Nat.totient (2 * n))) ≤ ∑ a ∈ A_R, (1 : ℝ) / a := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc (Real.log n / (40 * ((2 * n : ℝ) / Nat.totient (2 * n)))) ^ 2
      ≤ (∑ a ∈ A_R, (1 : ℝ) / a) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_ge 2
    _ ≤ Sz := hSz_ge_sq

/-- Pointwise Selberg upper bound for Goldbach representations `goldbachCount X n`
when `n ≥ 10000` and `z ≥ 4`, `z ^ 5 ≤ n < (z + 1) ^ 5`. -/
private lemma goldbach_pointwise_bound {X n z : ℕ}
    (hn : 10000 ≤ n) (hz4 : 4 ≤ z) (hz_gt : n < (z + 1) ^ 5) :
    (goldbachCount X n : ℝ) ≤
      1600 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2 +
      4 * (z : ℝ) ^ 4 := by
  set halfSet := (Icc 1 (n / 2)).filter (fun m => m.Prime ∧ (n - m).Prime)
  have hhalf : goldbachCount X n ≤ 2 * halfSet.card := by
    let S := (Nat.primesLE X).filter (fun p => p < n ∧ (n - p).Prime ∧ n - p ≤ X)
    have h1 : (S.filter (· ≤ n / 2)).card ≤ halfSet.card := by
      refine card_le_card fun p hp => ?_
      simp only [S, halfSet, mem_filter, Nat.mem_primesLE, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.2.one_le, hp.2⟩, hp.1.1.2, hp.1.2.2.1⟩
    have h2 : (S.filter (fun p => ¬ p ≤ n / 2)).card ≤ halfSet.card := by
      refine Finset.card_le_card_of_injOn (fun p => n - p) ?_ ?_
      · intro p hp
        simp only [S, halfSet, mem_coe, mem_filter, Nat.mem_primesLE, mem_Icc] at hp ⊢
        have hlt : p < n := hp.1.2.1
        have hnp_le : n - p ≤ n / 2 := by omega
        have hsub : n - (n - p) = p := Nat.sub_sub_self (le_of_lt hlt)
        refine ⟨⟨hp.1.2.2.1.one_le, hnp_le⟩, hp.1.2.2.1, ?_⟩
        rw [hsub]
        exact hp.1.1.2
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        simp only [S, mem_coe, mem_filter] at hp₁ hp₂
        omega
    have hcard_eq : S.card = (S.filter (· ≤ n / 2)).card + (S.filter (fun p => ¬ p ≤ n / 2)).card :=
      (card_filter_add_card_filter_not _).symm
    calc goldbachCount X n = S.card := rfl
      _ = (S.filter (· ≤ n / 2)).card + (S.filter (fun p => ¬ p ≤ n / 2)).card := hcard_eq
      _ ≤ halfSet.card + halfSet.card := Nat.add_le_add h1 h2
      _ = 2 * halfSet.card := by ring
  have h2_dvd_prim : 2 ∣ primorial z :=
    Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  set P : ℕ := primorial z / 2
  have h2P : 2 * P = primorial z := Nat.mul_div_cancel' h2_dvd_prim
  have hP_sq : Squarefree P := (Nat.squarefree_mul_iff.mp (h2P ▸ squarefree_primorial z)).2.2
  have hP_odd : Odd P := by
    have hcop : (2 : ℕ).Coprime P := (Nat.squarefree_mul_iff.mp (h2P ▸ squarefree_primorial z)).1
    exact Nat.odd_iff.mpr (by
      have := hcop.gcd_eq_one
      by_contra h
      have h2dvd : 2 ∣ P := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ Nat.gcd 2 P := Nat.dvd_gcd (dvd_refl 2) h2dvd
      omega)
  have hP_prime_dvd : ∀ p : ℕ, p.Prime → (p ∣ P ↔ 3 ≤ p ∧ p ≤ z) := by
    intro p hp
    constructor
    · intro hpP
      have hp_prim : p ∣ primorial z := dvd_trans hpP (h2P ▸ dvd_mul_left P 2)
      have hpz : p ≤ z := hp.dvd_primorial_iff.mp hp_prim
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hP_odd
        obtain ⟨m, hm⟩ := hpP
        omega
      have := hp.two_le; omega
    · rintro ⟨hp3, hpz⟩
      have hp_prim : p ∣ 2 * P := h2P ▸ hp.dvd_primorial_iff.mpr hpz
      rcases hp.dvd_mul.mp hp_prim with h2 | hP
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · exact hP
  have hquad_inj : Set.InjOn (fun m => m * (n - m)) (Icc 1 (n / 2)) := by
    intro a ha b hb heq
    dsimp only at heq
    simp only [mem_coe, mem_Icc] at ha hb
    have han : a + (n - a) = n := by omega
    have hbn : b + (n - b) = n := by omega
    have h2a : 2 * a ≤ n := by omega
    have h2b : 2 * b ≤ n := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a * (n - a) < b * (n - b) := by nlinarith
      omega
    · have : b * (n - b) < a * (n - a) := by nlinarith
      omega
  let nu_fn : ArithmeticFunction ℝ :=
    ArithmeticFunction.prodPrimeFactors fun p => if p ∣ 2 * n then (1 : ℝ) / p else 2 / p
  have hnu_mult : nu_fn.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · simp [nu_fn, ArithmeticFunction.prodPrimeFactors_apply]
    · intro a b hab
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [nu_fn]
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [nu_fn]
      simp only [nu_fn, ArithmeticFunction.prodPrimeFactors_apply (mul_ne_zero ha0 hb0),
        ArithmeticFunction.prodPrimeFactors_apply ha0, ArithmeticFunction.prodPrimeFactors_apply hb0,
        Nat.primeFactors_mul ha0 hb0]
      refine Finset.prod_union ?_
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hab.gcd_eq_one] at h1
      have := (Nat.prime_of_mem_primeFactors hpa).one_lt
      have := Nat.le_of_dvd (by norm_num) h1
      omega
  let s : BoundingSieve := {
    support := (Icc 1 (n / 2)).image (fun m => m * (n - m))
    prodPrimes := P
    prodPrimes_squarefree := hP_sq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := (n / 2 : ℕ)
    nu := nu_fn
    nu_mult := hnu_mult
    nu_pos_of_prime := fun p hp hpP => by
      have hp3 : 3 ≤ p := ((hP_prime_dvd p hp).mp hpP).1
      dsimp only [nu_fn]
      rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
      split_ifs <;> positivity
    nu_lt_one_of_prime := fun p hp hpP => by
      have hp3 : 3 ≤ p := ((hP_prime_dvd p hp).mp hpP).1
      dsimp only [nu_fn]
      rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
      have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      split_ifs
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one (by linarith)]; linarith
  }
  have hhalf_le_sift : (halfSet.card : ℝ) ≤ s.siftedSum + z := by
    have hsift_eq : s.siftedSum =
        (((Icc 1 (n / 2)).filter (fun m => P.Coprime (m * (n - m)))).card : ℝ) := by
      dsimp only [BoundingSieve.siftedSum, s]
      rw [Finset.sum_image (fun a ha b hb h => hquad_inj ha hb h)]
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsift_eq]
    have hnat : halfSet.card ≤
        ((Icc 1 (n / 2)).filter (fun m => P.Coprime (m * (n - m)))).card + z := by
      have hsmall : (halfSet.filter (· ≤ z)).card ≤ z := by
        calc (halfSet.filter (· ≤ z)).card ≤ (Icc 1 z).card :=
              card_le_card fun m hm => by
                simp only [halfSet, mem_filter, mem_Icc] at hm ⊢
                exact ⟨hm.1.1.1, hm.2⟩
          _ = z := by simp
      have hbig : (halfSet.filter (fun m => ¬ m ≤ z)).card ≤
          ((Icc 1 (n / 2)).filter (fun m => P.Coprime (m * (n - m)))).card := by
        refine card_le_card fun m hm => ?_
        simp only [halfSet, mem_filter, mem_Icc] at hm ⊢
        refine ⟨hm.1.1, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let q := (Nat.gcd P (m * (n - m))).minFac
        have hq : q.Prime := Nat.minFac_prime hne
        have hqP : q ∣ P := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hq_prod : q ∣ m * (n - m) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hqz : q ≤ z := ((hP_prime_dvd q hq).mp hqP).2
        rcases hq.dvd_mul.mp hq_prod with hqm | hqnm
        · rcases hm.1.2.1.eq_one_or_self_of_dvd q hqm with h1 | hself
          · exact hq.ne_one h1
          · omega
        · rcases hm.1.2.2.eq_one_or_self_of_dvd q hqnm with h1 | hself
          · exact hq.ne_one h1
          · have : z < n - m := by omega
            omega
      have hcard_eq : halfSet.card = (halfSet.filter (· ≤ z)).card + (halfSet.filter (fun m => ¬ m ≤ z)).card :=
        (card_filter_add_card_filter_not _).symm
      calc halfSet.card = (halfSet.filter (· ≤ z)).card + (halfSet.filter (fun m => ¬ m ≤ z)).card := hcard_eq
        _ ≤ z + ((Icc 1 (n / 2)).filter (fun m => P.Coprime (m * (n - m)))).card := Nat.add_le_add hsmall hbig
        _ = ((Icc 1 (n / 2)).filter (fun m => P.Coprime (m * (n - m)))).card + z := Nat.add_comm _ _
    exact_mod_cast hnat
  have hrem_le : ∀ d : ℕ, d ∣ P → |s.rem d| ≤ (d : ℝ) := by
    intro d hdP
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hdP
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hd_odd : Odd d := by
      obtain ⟨k, hk⟩ := hdP
      obtain ⟨t, ht⟩ := hP_odd
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨m, hm⟩ := hnot
      have : 2 ∣ P := ⟨m * k, by rw [hk, hm]; ring⟩
      omega
    set N := n / 2
    set ωd : ℕ := ∏ p ∈ d.primeFactors, if p ∣ 2 * n then 1 else 2
    have hω_le : ωd ≤ d := by
      calc ωd ≤ ∏ p ∈ d.primeFactors, p := by
            refine prod_le_prod' fun p hp => ?_
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            split_ifs <;> omega
        _ = d := Nat.prod_primeFactors_of_squarefree hd_sq
    have hnu_eq : s.nu d = (ωd : ℝ) / d := by
      dsimp only [s, nu_fn]
      rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
      have h1 : ∏ p ∈ d.primeFactors, (if p ∣ 2 * n then (1 : ℝ) / p else 2 / p) =
          (∏ p ∈ d.primeFactors, if p ∣ 2 * n then (1 : ℝ) else 2) / ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Finset.prod_div_distrib]
        refine prod_congr rfl fun p _ => by split_ifs <;> rfl
      rw [h1]
      congr 1
      · push_cast [ωd]; refine prod_congr rfl fun p _ => by split_ifs <;> simp
      · rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
    have hmult_eq : s.multSum d = (((Icc 1 N).filter (fun m => d ∣ m * (n - m))).card : ℝ) := by
      dsimp only [BoundingSieve.multSum, s]
      rw [Finset.sum_image (fun a ha b hb h => hquad_inj ha hb h)]
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcnt_bounds := card_quad_dvd_Icc_bounds (n := n) (N := N) (d := d) (by omega) hd_sq hd_odd
    rw [BoundingSieve.rem, hmult_eq, hnu_eq]
    have hlow1 : ((N / d : ℕ) : ℝ) * (ωd : ℝ) ≤ (((Icc 1 N).filter (fun m => d ∣ m * (n - m))).card : ℝ) := by
      exact_mod_cast hcnt_bounds.1
    have hhi1 : (((Icc 1 N).filter (fun m => d ∣ m * (n - m))).card : ℝ) ≤
        ((N / d : ℕ) : ℝ) * (ωd : ℝ) + (ωd : ℝ) := by
      have : ((N / d + 1) * ωd : ℕ) = (N / d) * ωd + ωd := by ring
      have h2 := hcnt_bounds.2; rw [this] at h2
      exact_mod_cast h2
    have hlow2 : ((N / d : ℕ) : ℝ) * (ωd : ℝ) ≤ ((ωd : ℝ) / d) * (N : ℝ) := by
      have h1 : (N / d : ℕ) * d ≤ N := Nat.div_mul_le_self N d
      have h1R : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hd_pos)]
      nlinarith
    have hhi2 : ((ωd : ℝ) / d) * (N : ℝ) ≤ ((N / d : ℕ) : ℝ) * (ωd : ℝ) + (ωd : ℝ) := by
      have h1 : N ≤ (N / d + 1) * d := by
        have := Nat.div_add_mod N d; have := Nat.mod_lt N hd_pos; nlinarith
      have h1R : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast h1
      rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd_pos)]
      nlinarith
    have hωR : (ωd : ℝ) ≤ d := by exact_mod_cast hω_le
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨_, hsift_bound⟩ := selberg_upper_bound s z (by omega)
  set D := P.divisors.filter (· ≤ z)
  set Sz := ∑ l ∈ D, s.selbergTerms l
  have herr_le : ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| ≤ (z : ℝ) ^ 4 := by
    have hD_card : D.card ≤ z := by
      calc D.card ≤ (Icc 1 z).card := card_le_card fun d hd => by
            simp only [D, mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
            exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP_sq.ne_zero hd.1.1), hd.2⟩
        _ = z := by simp
    calc ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)|
        ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (z : ℝ) ^ 2 := by
          refine sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => ?_
          have h1P : d1 ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1
          have h2P : d2 ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1
          have hlcmP : Nat.lcm d1 d2 ∣ P := Nat.lcm_dvd h1P h2P
          have h1pos : 0 < d1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP_sq.ne_zero h1P)
          have h2pos : 0 < d2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP_sq.ne_zero h2P)
          have h1z : d1 ≤ z := (mem_filter.mp hd1).2
          have h2z : d2 ≤ z := (mem_filter.mp hd2).2
          have hlcm_le : Nat.lcm d1 d2 ≤ z ^ 2 := by
            calc Nat.lcm d1 d2 ≤ d1 * d2 := lcm_le_mul' h1pos h2pos
              _ ≤ z * z := Nat.mul_le_mul h1z h2z
              _ = z ^ 2 := (sq z).symm
          exact (hrem_le (Nat.lcm d1 d2) hlcmP).trans (by exact_mod_cast hlcm_le)
      _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by simp [sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
          have hDc : (D.card : ℝ) ≤ z := by exact_mod_cast hD_card
          gcongr
      _ = (z : ℝ) ^ 4 := by ring
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hphi_pos : (0 : ℝ) < (2 * n : ℝ) / Nat.totient (2 * n) := by
    have : 0 < Nat.totient (2 * n) := Nat.totient_pos.mpr (by omega)
    positivity
  have hSz_lower : (Real.log n / (40 * ((2 * n : ℝ) / Nat.totient (2 * n)))) ^ 2 ≤ Sz :=
    goldbach_sz_lower s hn hz4 hz_gt hP_prime_dvd fun p hp _ hp_not_2n => by
      change nu_fn p = 2 / (p : ℝ)
      dsimp only [nu_fn]
      rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton,
        if_neg hp_not_2n]
  have hmain_le : (s.totalMass : ℝ) / Sz ≤
      800 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2 := by
    have htm_le : s.totalMass ≤ (n : ℝ) / 2 := by
      dsimp only [s]
      have : (n / 2 : ℕ) * 2 ≤ n := Nat.div_mul_le_self n 2
      have hR : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast this
      linarith
    have hlow_pos : 0 < (Real.log n / (40 * ((2 * n : ℝ) / Nat.totient (2 * n)))) ^ 2 := by
      positivity
    calc s.totalMass / Sz
        ≤ ((n : ℝ) / 2) / (Real.log n / (40 * ((2 * n : ℝ) / Nat.totient (2 * n)))) ^ 2 := by
          exact div_le_div₀ (by positivity) htm_le hlow_pos hSz_lower
      _ = 800 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2 := by
          field_simp [hlogn_pos.ne', hphi_pos.ne']; ring
  have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (z : ℝ) ^ 4 := pow_le_pow_right₀ hz1 (by norm_num)
  calc (goldbachCount X n : ℝ)
      ≤ 2 * (halfSet.card : ℝ) := by exact_mod_cast hhalf
    _ ≤ 2 * (s.siftedSum + z) := by linarith
    _ ≤ 2 * (s.totalMass / Sz + (z : ℝ) ^ 4 + z) := by linarith [hsift_bound, herr_le]
    _ ≤ 2 * (800 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2 + 2 * (z : ℝ) ^ 4) := by
        linarith [hmain_le, hz_le_z4]
    _ = 1600 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2 + 4 * (z : ℝ) ^ 4 := by
        ring

/-- Existence of an integer fifth root `z` with `z ^ 5 ≤ n < (z + 1) ^ 5`. -/
private lemma exists_fifth_root (n : ℕ) : ∃ z : ℕ, z ^ 5 ≤ n ∧ n < (z + 1) ^ 5 := by
  induction n with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨z, h1, h2⟩ := ih
    by_cases h : (z + 1) ^ 5 ≤ k + 1
    · refine ⟨z + 1, h, ?_⟩
      have hlt : (z + 1) ^ 5 < (z + 2) ^ 5 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have heq : (z + 1 + 1) ^ 5 = (z + 2) ^ 5 := by ring
      omega
    · exact ⟨z, by omega, by omega⟩

/-- Goldbach second-moment bound: there exists an absolute constant `C > 0` and threshold `X₀`
such that for all `X ≥ X₀`, `∑_{n=1}^{2X} r_{P_X + P_X}(n)^2 ≤ C * X^3 / (log X)^4`. -/
theorem goldbach_second_moment :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∑ n ∈ Icc 1 (2 * X), (goldbachCount X n : ℝ) ^ 2 ≤ C * (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by
  let Cphi : ℝ := 192 * (15 : ℝ) ^ 225
  let C : ℝ := 2 * (12800 ^ 2 * 2 * Cphi + 100)
  refine ⟨C, by positivity, ?_⟩
  have hlog_pow : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ 4 ≤ x ^ (1 / 5 : ℝ) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
    filter_upwards [(h1.bound (show (0 : ℝ) < 1 by norm_num)), Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    calc Real.log x ^ 4 ≤ (x ^ (1 / 20 : ℝ)) ^ 4 := pow_le_pow_left₀ (Real.log_nonneg hx1.le) hx 4
      _ = x ^ ((1 / 20 : ℝ) * 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ = x ^ (1 / 5 : ℝ) := by norm_num
  rw [Filter.eventually_atTop] at hlog_pow
  obtain ⟨X_r, hX_r⟩ := hlog_pow
  let X₀ : ℕ := max (Nat.ceil X_r + 1) (10 ^ 10)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_ge : 10 ^ 10 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_bound : Real.log X ^ 4 ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
    apply hX_r (X : ℝ)
    have h1 : Nat.ceil X_r + 1 ≤ X := (le_max_left _ _).trans hX
    have h2 : X_r ≤ Nat.ceil X_r := Nat.le_ceil X_r
    have h3 : (Nat.ceil X_r : ℝ) ≤ X := by exact_mod_cast (by omega : Nat.ceil X_r ≤ X)
    linarith
  set M := Nat.sqrt X
  have hM_ge : 10000 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hM_le : M ≤ 2 * X := (Nat.sqrt_le_self X).trans (by omega)
  have hsplit : ∑ n ∈ Icc 1 (2 * X), (goldbachCount X n : ℝ) ^ 2 =
      (∑ n ∈ Icc 1 M, (goldbachCount X n : ℝ) ^ 2) +
      (∑ n ∈ Icc (M + 1) (2 * X), (goldbachCount X n : ℝ) ^ 2) := by
    have hunion : Icc 1 (2 * X) = Icc 1 M ∪ Icc (M + 1) (2 * X) := by
      ext n; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) (2 * X)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hunion, sum_union hdisj]
  rw [hsplit]
  have hpartA : ∑ n ∈ Icc 1 M, (goldbachCount X n : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by
    have htriv : ∀ n ∈ Icc 1 M, (goldbachCount X n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      intro n hn
      have hcnt : goldbachCount X n ≤ n := by
        calc goldbachCount X n ≤ (range n).card := card_le_card fun p hp => by
              simp only [mem_filter, mem_range] at hp ⊢; exact hp.2.1
          _ = n := card_range n
      have hle : (goldbachCount X n : ℝ) ≤ M := by
        exact_mod_cast hcnt.trans (mem_Icc.mp hn).2
      exact pow_le_pow_left₀ (by positivity) hle 2
    have hsumA : ∑ n ∈ Icc 1 M, (goldbachCount X n : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
      calc ∑ n ∈ Icc 1 M, (goldbachCount X n : ℝ) ^ 2
          ≤ ∑ _n ∈ Icc 1 M, (M : ℝ) ^ 2 := sum_le_sum htriv
        _ = (M : ℝ) ^ 3 := by simp [Nat.card_Icc]; ring
    have hM3_le : (M : ℝ) ^ 3 ≤ (X : ℝ) ^ 2 := by
      have hM2 : M * M ≤ X := Nat.sqrt_le X
      have hM2R : (M : ℝ) ^ 2 ≤ X := by rw [sq]; exact_mod_cast hM2
      have hMR : (M : ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le_self X
      nlinarith
    have hX2_le : (X : ℝ) ^ 2 * (Real.log X) ^ 4 ≤ (X : ℝ) ^ 3 := by
      have h1 : (X : ℝ) ^ (1 / 5 : ℝ) ≤ X := by
        calc (X : ℝ) ^ (1 / 5 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
          _ = X := Real.rpow_one _
      nlinarith [hlogX_bound]
    rw [le_div_iff₀ (pow_pos hlogX_pos 4)]
    have hmul : (∑ n ∈ Icc 1 M, (goldbachCount X n : ℝ) ^ 2) * (Real.log X) ^ 4 ≤
        (X : ℝ) ^ 2 * (Real.log X) ^ 4 :=
      mul_le_mul_of_nonneg_right (hsumA.trans hM3_le) (by positivity)
    linarith
  have hpartB : ∑ n ∈ Icc (M + 1) (2 * X), (goldbachCount X n : ℝ) ^ 2 ≤
      (2 * 12800 ^ 2 * 2 * Cphi + 64) * (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by
    have hterm : ∀ n ∈ Icc (M + 1) (2 * X),
        (goldbachCount X n : ℝ) ^ 2 ≤
          2 * (12800 : ℝ) ^ 2 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4 * ((X : ℝ) ^ 2 / (Real.log X) ^ 4) +
          32 * (2 * (X : ℝ)) ^ (8 / 5 : ℝ) := by
      intro n hn
      have hn_lo : M + 1 ≤ n := (mem_Icc.mp hn).1
      have hn_hi : n ≤ 2 * X := (mem_Icc.mp hn).2
      have hn_ge : 10000 ≤ n := by omega
      obtain ⟨z, hz_le, hz_gt⟩ := exists_fifth_root n
      have hz4 : 4 ≤ z := by
        by_contra hlt
        have : (z + 1) ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      have hpt := goldbach_pointwise_bound (X := X) hn_ge hz4 hz_gt
      have hlogn_ge : Real.log X / 2 ≤ Real.log n := by
        have hX_lt_n2 : (X : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 : X < (M + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
          have h2 : (M + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_lo 2
          exact_mod_cast le_of_lt (lt_of_lt_of_le h1 h2)
        have hlog := Real.log_le_log hX_pos hX_lt_n2
        rw [Real.log_pow] at hlog
        push_cast at hlog
        linarith
      have hmain_step :
          1600 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2 ≤
          12800 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (X : ℝ) / (Real.log X) ^ 2 := by
        have hn_le_2X : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn_hi
        have hlog2 : (Real.log X) ^ 2 / 4 ≤ (Real.log n) ^ 2 := by nlinarith
        have hphi_nn : 0 ≤ ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 := by positivity
        calc 1600 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (n : ℝ) / (Real.log n) ^ 2
            ≤ 1600 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (2 * X) / ((Real.log X) ^ 2 / 4) :=
              div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog2
          _ = 12800 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (X : ℝ) / (Real.log X) ^ 2 := by
              field_simp [hlogX_pos.ne']; ring
      have hz4_le : (z : ℝ) ^ 4 ≤ (2 * (X : ℝ)) ^ (4 / 5 : ℝ) := by
        have hz5_le : (z : ℝ) ^ 5 ≤ 2 * (X : ℝ) := by
          exact_mod_cast hz_le.trans hn_hi
        calc (z : ℝ) ^ 4 = ((z : ℝ) ^ 5) ^ (4 / 5 : ℝ) := by
              rw [← Real.rpow_natCast (z : ℝ) 5, ← Real.rpow_mul (by positivity)]
              norm_num
          _ ≤ (2 * (X : ℝ)) ^ (4 / 5 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hz5_le (by norm_num)
      have hcomb : (goldbachCount X n : ℝ) ≤
          12800 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 2 * (X : ℝ) / (Real.log X) ^ 2 +
          4 * (2 * (X : ℝ)) ^ (4 / 5 : ℝ) := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hcomb 2
      have hab2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
        nlinarith [sq_nonneg (a - b)]
      refine hsq.trans ((hab2 _ _).trans (le_of_eq ?_))
      have hrpow_sq : ((2 * (X : ℝ)) ^ (4 / 5 : ℝ)) ^ 2 = (2 * (X : ℝ)) ^ (8 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      rw [mul_pow, hrpow_sq]
      ring
    calc ∑ n ∈ Icc (M + 1) (2 * X), (goldbachCount X n : ℝ) ^ 2
        ≤ ∑ n ∈ Icc (M + 1) (2 * X),
            (2 * (12800 : ℝ) ^ 2 * ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4 * ((X : ℝ) ^ 2 / (Real.log X) ^ 4) +
            32 * (2 * (X : ℝ)) ^ (8 / 5 : ℝ)) := sum_le_sum hterm
      _ = (2 * (12800 : ℝ) ^ 2 * ((X : ℝ) ^ 2 / (Real.log X) ^ 4)) *
            (∑ n ∈ Icc (M + 1) (2 * X), ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4) +
          ((Icc (M + 1) (2 * X)).card : ℝ) * (32 * (2 * (X : ℝ)) ^ (8 / 5 : ℝ)) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
            congr 1
            refine sum_congr rfl fun n _ => by ring
      _ ≤ (2 * (12800 : ℝ) ^ 2 * ((X : ℝ) ^ 2 / (Real.log X) ^ 4)) * (Cphi * (2 * X : ℕ)) +
          (2 * X : ℝ) * (32 * (2 * (X : ℝ)) ^ (8 / 5 : ℝ)) := by
            have hsub_tot : ∑ n ∈ Icc (M + 1) (2 * X), ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4 ≤
                Cphi * (2 * X : ℕ) := by
              calc ∑ n ∈ Icc (M + 1) (2 * X), ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4
                  ≤ ∑ n ∈ Icc 1 (2 * X), ((2 * n : ℝ) / Nat.totient (2 * n)) ^ 4 :=
                    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl) fun _ _ _ => by positivity
                _ ≤ Cphi * (2 * X : ℕ) := totient_ratio_fourth_moment (2 * X)
            have hcard_le : ((Icc (M + 1) (2 * X)).card : ℝ) ≤ 2 * X := by
              have : (Icc (M + 1) (2 * X)).card ≤ 2 * X := by
                simp only [Nat.card_Icc]; omega
              exact_mod_cast this
            gcongr
      _ ≤ (2 * 12800 ^ 2 * 2 * Cphi) * (X : ℝ) ^ 3 / (Real.log X) ^ 4 +
          64 * (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by
            gcongr
            · push_cast; exact le_of_eq (by ring)
            · rw [le_div_iff₀ (pow_pos hlogX_pos 4)]
              have h2X_pow : (2 * (X : ℝ)) ^ (8 / 5 : ℝ) ≤ 4 * (X : ℝ) ^ (8 / 5 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) hX_pos.le]
                have h2_le : (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 4 := by
                  calc (2 : ℝ) ^ (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 4 := by norm_num
                gcongr
              have hX_13_5 : (X : ℝ) * (X : ℝ) ^ (8 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (14 / 5 : ℝ) := by
                calc (X : ℝ) * (X : ℝ) ^ (8 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)
                    = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (8 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) := by
                      rw [Real.rpow_one]
                  _ = (X : ℝ) ^ ((1 : ℝ) + (8 / 5 : ℝ) + (1 / 5 : ℝ)) := by
                      rw [Real.rpow_add hX_pos, Real.rpow_add hX_pos]
                  _ = (X : ℝ) ^ (14 / 5 : ℝ) := by norm_num
              have hX_14_5 : 8 * (X : ℝ) ^ (14 / 5 : ℝ) ≤ (X : ℝ) ^ 3 := by
                have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
                  have h85 : (8 : ℝ) ^ 5 ≤ (X : ℝ) := by
                    exact_mod_cast (show 8 ^ 5 ≤ X by omega)
                  calc (8 : ℝ) = ((8 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by
                        rw [← Real.rpow_natCast (8 : ℝ) 5, ← Real.rpow_mul (by norm_num)]; norm_num
                    _ ≤ (X : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) h85 (by norm_num)
                have hmul : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (14 / 5 : ℝ) = (X : ℝ) ^ 3 := by
                  rw [← Real.rpow_add hX_pos]; norm_num
                nlinarith [Real.rpow_nonneg hX_pos.le (14 / 5 : ℝ)]
              have hX3_pos : 0 < (X : ℝ) ^ 3 := by positivity
              calc (2 * (X : ℝ)) * (32 * (2 * (X : ℝ)) ^ (8 / 5 : ℝ)) * (Real.log X) ^ 4
                  ≤ (2 * (X : ℝ)) * (32 * (4 * (X : ℝ) ^ (8 / 5 : ℝ))) * (X : ℝ) ^ (1 / 5 : ℝ) := by
                    gcongr
                _ = 32 * (8 * ((X : ℝ) * (X : ℝ) ^ (8 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ))) := by ring
                _ = 32 * (8 * (X : ℝ) ^ (14 / 5 : ℝ)) := by rw [hX_13_5]
                _ ≤ 32 * (X : ℝ) ^ 3 := by linarith [hX_14_5]
                _ ≤ 64 * (X : ℝ) ^ 3 := by linarith
      _ = (2 * 12800 ^ 2 * 2 * Cphi + 64) * (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by ring
  have hfinal : (X : ℝ) ^ 3 / (Real.log X) ^ 4 +
      (2 * 12800 ^ 2 * 2 * Cphi + 64) * (X : ℝ) ^ 3 / (Real.log X) ^ 4 ≤
      C * (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by
    have hcoeff : 1 + (2 * 12800 ^ 2 * 2 * Cphi + 64) ≤ C := by
      dsimp only [C]; linarith
    have hpos_rat : 0 ≤ (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by positivity
    calc (X : ℝ) ^ 3 / (Real.log X) ^ 4 +
          (2 * 12800 ^ 2 * 2 * Cphi + 64) * (X : ℝ) ^ 3 / (Real.log X) ^ 4
        = (1 + (2 * 12800 ^ 2 * 2 * Cphi + 64)) * ((X : ℝ) ^ 3 / (Real.log X) ^ 4) := by ring
      _ ≤ C * ((X : ℝ) ^ 3 / (Real.log X) ^ 4) := mul_le_mul_of_nonneg_right hcoeff hpos_rat
      _ = C * (X : ℝ) ^ 3 / (Real.log X) ^ 4 := by ring
  linarith

end Erdos293
