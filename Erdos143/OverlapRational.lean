import Erdos143.OverlapBasic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Rational Overlap Estimates (Section 3, Lemmas 2.9, 2.11, 3.1, 3.3 of KLL25)

Proves:
- `fejer_sum_all`, `fejer_sum_coprime`, `fejer_sum_weighted` (Lemma 3.3 / `lem:fejer`)
- Exact CRT periodicity limit for rational overlaps `PT T (NSet α ∩ NSet β)` (`eq:intersection asymptotic - almost there`)
- `overlap_rational_asymptotic` & `overlap_rational_crude` (Lemma 3.1 / `lem:overlap estimate for rational ratios`, `y = ∞`)
- `overlap_rational_large_R` (Lemma 2.9 / `lem:overlap estimate for ratios with large R`)
- `overlap_rational_typical` (Lemma 2.11 / `lem:overlap estimate for rational ratios of typical rationals`)
-/

namespace Erdos143

open Finset Nat Real MeasureTheory Filter Topology
open scoped Classical

/-! ### Part 1: Fejér Sums (Lemma 3.3 / `lem:fejer`) -/

/-- **Lemma 3.3(a) (`lem:fejer` part a)**: For all `t ≥ 0`,
`|2 * ∑_{1 ≤ j ≤ ⌊t⌋₊} (1 - j/t) - t| ≤ 1`. -/
lemma fejer_sum_all {t : ℝ} (ht : 0 ≤ t) :
    |2 * ∑ j ∈ Icc 1 ⌊t⌋₊, (1 - (j : ℝ) / t) - t| ≤ 1 := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht1
    rw [hfl, Icc_eq_empty (by norm_num), sum_empty, mul_zero, zero_sub, abs_neg, abs_of_nonneg ht]
    exact ht1.le
  · set M : ℕ := ⌊t⌋₊
    have hM_le : (M : ℝ) ≤ t := Nat.floor_le ht
    have hM_gt : t < (M : ℝ) + 1 := Nat.lt_floor_add_one t
    have hsum_j : ∑ j ∈ Icc 1 M, (j : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; push_cast; ring
    have heval : 2 * ∑ j ∈ Icc 1 M, (1 - (j : ℝ) / t) =
        t - 1 + (t - (M : ℝ)) * (1 - (t - (M : ℝ))) / t := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
          ← sum_div, hsum_j]
      have ht0 : t ≠ 0 := by linarith
      field_simp; ring
    rw [heval]
    set δ : ℝ := t - (M : ℝ)
    have hδ0 : 0 ≤ δ := by linarith
    have hδ1 : δ ≤ 1 := by linarith
    have hfrac_nn : 0 ≤ δ * (1 - δ) / t := div_nonneg (mul_nonneg hδ0 (by linarith)) (by linarith)
    have hfrac_le1 : δ * (1 - δ) / t ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    rw [abs_le]; constructor <;> linarith

/-- **Lemma 3.3(b) (`lem:fejer` part b)**: For all `t ≥ 0` and `q ≥ 1`,
`|2 * ∑_{1 ≤ j ≤ ⌊t⌋₊, gcd(j, q) = 1} (1 - j/t) - t * ∏_{p∣q} (1 - 1/p)| ≤ 2^{ω(q)}`. -/
lemma fejer_sum_coprime {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : 1 ≤ q) :
    |2 * ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => j.Coprime q), (1 - (j : ℝ) / t) -
      t * ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / p)| ≤ (2 : ℝ) ^ q.primeFactors.card := by
  set S := q.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  let d : Finset ℕ → ℕ := fun D => ∏ p ∈ D, p
  have hd_pos : ∀ D ∈ S.powerset, 1 ≤ d D := fun D hD =>
    prod_pos fun p hp => (hS p (mem_powerset.mp hD hp)).pos
  -- Inclusion-exclusion: `1_{j.Coprime q} = ∑_{D ⊆ S, d D ∣ j} (-1)^|D|`
  have hcop_ind : ∀ j : ℕ, (if j.Coprime q then (1 : ℝ) else 0) =
      ∑ D ∈ S.powerset.filter (fun D => d D ∣ j), (-1 : ℝ) ^ D.card := fun j => by
    rw [sum_powerset_neg_one_pow_dvd hS j]
    congr 1; apply propext
    constructor
    · intro hcop p hp hdvd
      have hpp := hS p hp
      have hpq := (Nat.mem_primeFactors.mp hp).2.1
      exact hpp.not_dvd_one (Nat.dvd_gcd hdvd hpq |>.trans (by rw [hcop.gcd_eq_one]))
    · intro hnd
      refine Nat.coprime_of_dvd fun p hpp hpj hpq => ?_
      exact hnd p (Nat.mem_primeFactors.mpr ⟨hpp, hpq, by omega⟩) hpj
  have hie : 2 * ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => j.Coprime q), (1 - (j : ℝ) / t) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (2 * ∑ i ∈ Icc 1 ⌊t / (d D : ℝ)⌋₊, (1 - (i : ℝ) / (t / (d D : ℝ)))) := by
    have h1 : ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => j.Coprime q), (1 - (j : ℝ) / t) =
        ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => d D ∣ j), (1 - (j : ℝ) / t) := by
      rw [sum_filter]
      have hstep : ∀ j : ℕ, (if j.Coprime q then 1 - (j : ℝ) / t else 0) =
          ∑ D ∈ S.powerset, if d D ∣ j then (-1 : ℝ) ^ D.card * (1 - (j : ℝ) / t) else 0 := fun j => by
        have h2 : (if j.Coprime q then 1 - (j : ℝ) / t else 0) =
            (if j.Coprime q then (1 : ℝ) else 0) * (1 - (j : ℝ) / t) := by split_ifs <;> ring
        rw [h2, hcop_ind j, sum_mul, sum_filter]
      simp_rw [hstep]
      rw [sum_comm]
      refine sum_congr rfl fun D _ => ?_
      rw [mul_sum, sum_filter]
    rw [h1, mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have hd1 : 1 ≤ d D := hd_pos D hD
    have hd_posR : (0 : ℝ) < d D := by exact_mod_cast hd1
    have hbij : ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => d D ∣ j), (1 - (j : ℝ) / t) =
        ∑ i ∈ Icc 1 ⌊t / (d D : ℝ)⌋₊, (1 - (i : ℝ) / (t / (d D : ℝ))) := by
      refine (sum_nbij (fun i => d D * i)
        (fun i hi => by
          rw [mem_Icc] at hi
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩, dvd_mul_right _ _⟩
          have hle : (i : ℝ) ≤ t / (d D : ℝ) := (Nat.cast_le.mpr hi.2).trans (Nat.floor_le (by positivity))
          have := (le_div_iff₀ hd_posR).mp hle
          push_cast; linarith)
        (fun a _ b _ h => Nat.mul_left_cancel (by omega) h)
        (fun j hj => by
          rw [mem_coe, mem_filter, mem_Icc] at hj
          obtain ⟨i, rfl⟩ := hj.2
          refine ⟨i, mem_coe.mpr (mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩), rfl⟩
          rw [le_div_iff₀ hd_posR]
          have hle : ((d D * i : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hj.1.2).trans (Nat.floor_le ht)
          push_cast at hle; linarith)
        (fun i _ => by push_cast; field_simp)).symm
    rw [hbij]; ring
  have hmain : t * ∏ p ∈ S, (1 - (1 : ℝ) / p) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (t / (d D : ℝ)) := by
    rw [← sum_powerset_neg_one_div_prod S, mul_sum]
    refine sum_congr rfl fun D _ => by ring
  rw [hie, hmain, ← sum_sub_distrib]
  calc |∑ D ∈ S.powerset, ((-1 : ℝ) ^ D.card * (2 * ∑ i ∈ Icc 1 ⌊t / (d D : ℝ)⌋₊, (1 - (i : ℝ) / (t / (d D : ℝ)))) -
          (-1 : ℝ) ^ D.card * (t / (d D : ℝ)))|
      ≤ ∑ D ∈ S.powerset, |(-1 : ℝ) ^ D.card * (2 * ∑ i ∈ Icc 1 ⌊t / (d D : ℝ)⌋₊, (1 - (i : ℝ) / (t / (d D : ℝ))) -
          t / (d D : ℝ))| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D _ => ?_)
        exact le_of_eq (congrArg abs (by ring))
    _ ≤ ∑ _D ∈ S.powerset, (1 : ℝ) := by
        refine sum_le_sum fun D hD => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact fejer_sum_all (div_nonneg ht (by positivity))
    _ = (2 : ℝ) ^ S.card := by simp [card_powerset]

/-- **Lemma 3.3(c) (`lem:fejer` part c)**: Uniformly for `t ≥ 1` and `q ≥ 1`,
`∑_{1 ≤ j ≤ ⌊t⌋₊, gcd(j, q) = 1} ∏_{p ∣ j, p > 2} (p - 1)/(p - 2) ≪ t * ∏_{p ∣ q, p ≤ t} (1 - 1/p)`. -/
theorem fejer_sum_weighted :
    ∃ C > 0, ∀ (t : ℝ) (q : ℕ), 1 ≤ t → 1 ≤ q →
      ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => j.Coprime q),
          (∏ p ∈ j.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        C * t * ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 - (1 : ℝ) / p) := by
  obtain ⟨C₁, hC₁pos, hms⟩ := mult_sum_le_exp_sub 2 (by norm_num)
  refine ⟨max 1 (C₁ * Real.exp 5), by positivity, fun t q ht hq => ?_⟩
  rcases lt_or_ge t 2 with ht2 | ht2
  · have hfl : ⌊t⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hq_empty : q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t) = ∅ := by
      ext p; simp only [mem_filter, Nat.mem_primeFactors, notMem_empty, iff_false, not_and]
      intro hp hle
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
      linarith
    rw [hfl, hq_empty, prod_empty, mul_one]
    have hle1 : ∑ j ∈ (Icc (1 : ℕ) 1).filter (fun j => j.Coprime q),
        (∏ p ∈ j.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 := by
      have hset : (Icc (1 : ℕ) 1).filter (fun j => j.Coprime q) = {1} := by
        ext j; simp only [mem_filter, mem_Icc, mem_singleton]
        exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left q⟩⟩
      rw [hset]; simp
    have h1 : (1 : ℝ) ≤ max 1 (C₁ * Real.exp 5) := le_max_left _ _
    nlinarith
  · -- Define multiplicative `f(n) = 1_{n.Coprime q} * ∏_{p ∣ n, p > 2} (p - 1)/(p - 2)`
    let f : ℕ → ℝ := fun n =>
      if n = 0 then 0 else if n.Coprime q then
        ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      else 0
    have hf : IsBoundedMult f 2 := {
      map_zero := by simp [f]
      map_one := by simp [f]
      nonneg := fun n => by
        dsimp [f]; split_ifs
        · rfl
        · exact prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
            exact div_nonneg (by linarith) (by linarith)
        · rfl
      map_mul_coprime := fun a b hcop => by
        dsimp [f]
        rcases eq_or_ne a 0 with rfl | ha0
        · simp
        rcases eq_or_ne b 0 with rfl | hb0
        · simp
        have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
        rw [if_neg hab0, if_neg ha0, if_neg hb0]
        by_cases haq : a.Coprime q <;> by_cases hbq : b.Coprime q
        · rw [if_pos (haq.mul_left hbq), if_pos haq, if_pos hbq]
          have hdisj : Disjoint (a.primeFactors.filter (fun p => 2 < p)) (b.primeFactors.filter (fun p => 2 < p)) := by
            refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
            have hpp := (Nat.mem_primeFactors.mp (mem_filter.mp hp1).1).1
            exact hpp.not_dvd_one (Nat.dvd_gcd (Nat.mem_primeFactors.mp (mem_filter.mp hp1).1).2.1
              (Nat.mem_primeFactors.mp (mem_filter.mp hp2).1).2.1 |>.trans (by rw [hcop.gcd_eq_one]))
          rw [Nat.primeFactors_mul ha0 hb0, filter_union, prod_union hdisj]
        · have hnot : ¬ (a * b).Coprime q := fun h => hbq (Nat.coprime_mul_iff_left.mp h).2
          rw [if_neg hnot, if_pos haq, if_neg hbq, mul_zero]
        · have hnot : ¬ (a * b).Coprime q := fun h => haq (Nat.coprime_mul_iff_left.mp h).1
          rw [if_neg hnot, if_neg haq, zero_mul]
        · have hnot : ¬ (a * b).Coprime q := fun h => haq (Nat.coprime_mul_iff_left.mp h).1
          rw [if_neg hnot, if_neg haq, zero_mul]
      prime_pow_le := fun p a hpp ha => by
        dsimp [f]
        rw [if_neg (pow_ne_zero a hpp.ne_zero)]
        split_ifs with hcop
        · rw [Nat.primeFactors_pow p (by omega), hpp.primeFactors]
          by_cases hp2 : 2 < p
          · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = {p} := by ext r; simp; rintro rfl; exact hp2
            rw [this, prod_singleton]
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
            rw [div_le_iff₀ (by linarith)]; linarith
          · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = ∅ := by ext r; simp; rintro rfl; omega
            rw [this, prod_empty]; norm_num
        · norm_num
    }
    have hsum_eq : ∑ j ∈ (Icc 1 ⌊t⌋₊).filter (fun j => j.Coprime q),
        (∏ p ∈ j.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∑ j ∈ Icc 1 ⌊t⌋₊, f j := by
      rw [sum_filter]
      refine sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      dsimp [f]; rw [if_neg hj0]
    rw [hsum_eq]
    have h1 := hms f hf t ht2
    -- Bound `∑_{p ≤ t} (f(p) - 1)/p ≤ 3 - ∑_{p ∣ q, p ≤ t} 1/p`
    have hexp_le : ∑ p ∈ primesLE ⌊t⌋₊, (f p - 1) / p ≤
        3 - ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 : ℝ) / p := by
      have hsub_q : q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t) ⊆ primesLE ⌊t⌋₊ := fun p hp => by
        rw [mem_filter, Nat.mem_primeFactors] at hp
        exact mem_primesLE.mpr ⟨Nat.le_floor hp.2, hp.1.1⟩
      have hsplit : ∑ p ∈ primesLE ⌊t⌋₊, (f p - 1) / p =
          ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (f p - 1) / p +
          ∑ p ∈ primesLE ⌊t⌋₊ \ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (f p - 1) / p :=
        (sum_sdiff hsub_q).symm.trans (add_comm _ _)
      rw [hsplit]
      have hpart1 : ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (f p - 1) / p =
          -(∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 : ℝ) / p) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun p hp => ?_
        have hpq := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1)
        have hnc : ¬ p.Coprime q := fun h => hpq.1.not_dvd_one (Nat.dvd_gcd dvd_rfl hpq.2.1 |>.trans (by rw [h.gcd_eq_one]))
        simp only [f, if_neg hpq.1.ne_zero, if_neg hnc]; ring
      have hpart2 : ∑ p ∈ primesLE ⌊t⌋₊ \ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (f p - 1) / p ≤ 3 := by
        calc _ ≤ ∑ p ∈ primesLE ⌊t⌋₊ \ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), 3 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              refine sum_le_sum fun p hp => ?_
              have hpp := (mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
              have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
              dsimp [f]; rw [if_neg hpp.ne_zero]
              split_ifs with hcop
              · rw [hpp.primeFactors]
                by_cases hp2 : 2 < p
                · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = {p} := by ext r; simp; rintro rfl; exact hp2
                  rw [this, prod_singleton]
                  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
                  have hsub1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1 = 1 / ((p : ℝ) - 2) := by
                    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
                  rw [hsub1, div_div, mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
                  nlinarith
                · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = ∅ := by ext r; simp; rintro rfl; omega
                  rw [this, prod_empty, sub_self, zero_div]; positivity
              · have : (0 - 1 : ℝ) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_pos.le
                linarith [show (0 : ℝ) ≤ 3 * (1 / (p : ℝ) ^ 2) by positivity]
          _ = 3 * ∑ p ∈ primesLE ⌊t⌋₊ \ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 : ℝ) / (p : ℝ) ^ 2 := (mul_sum _ _ _).symm
          _ ≤ 3 * ∑ p ∈ primesLE ⌊t⌋₊, (1 : ℝ) / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity) (by norm_num)
          _ ≤ 3 * 1 := by gcongr; exact sum_prime_inv_sq_le _
          _ = 3 := mul_one 3
      linarith
    -- Relate `exp(-∑_{p ∣ q, p ≤ t} 1/p)` to `∏_{p ∣ q, p ≤ t} (1 - 1/p)`
    have hprod_ge : Real.exp (-(∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 : ℝ) / p)) ≤
        Real.exp 2 * ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 - (1 : ℝ) / p) := by
      set Q := q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t)
      have hpos : 0 < ∏ p ∈ Q, (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2]
      rw [← Real.exp_log hpos, ← Real.exp_add, Real.log_prod fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2]]
      refine Real.exp_le_exp.mpr ?_
      have hlog : ∑ p ∈ Q, (-((1 : ℝ) / p) - 2 * ((1 : ℝ) / p) ^ 2) ≤ ∑ p ∈ Q, Real.log (1 - 1 / p) :=
        sum_le_sum fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
          exact (log_one_sub_bounds (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)).1
      rw [sum_sub_distrib, sum_neg_distrib] at hlog
      have hsq : ∑ p ∈ Q, 2 * ((1 : ℝ) / p) ^ 2 ≤ 2 := by
        have hsub : Q ⊆ primesLE ⌊t⌋₊ := fun p hp =>
          mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hp).2, (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1⟩
        calc ∑ p ∈ Q, 2 * ((1 : ℝ) / p) ^ 2
            = 2 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [mul_sum]; refine sum_congr rfl fun p _ => by rw [one_div_pow]
          _ ≤ 2 * ∑ p ∈ primesLE ⌊t⌋₊, (1 : ℝ) / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
          _ ≤ 2 * 1 := by gcongr; exact sum_prime_inv_sq_le _
          _ = 2 := mul_one 2
      linarith
    calc ∑ j ∈ Icc 1 ⌊t⌋₊, f j
        ≤ C₁ * t * Real.exp (∑ p ∈ primesLE ⌊t⌋₊, (f p - 1) / p) := h1
      _ ≤ C₁ * t * Real.exp (3 - ∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 : ℝ) / p) := by gcongr
      _ = C₁ * t * Real.exp 3 * Real.exp (-(∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 : ℝ) / p)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ C₁ * t * Real.exp 3 * (Real.exp 2 * ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 - (1 : ℝ) / p)) := by gcongr
      _ = (C₁ * Real.exp 5) * t * ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 - (1 : ℝ) / p) := by
          rw [show (5 : ℝ) = 3 + 2 by norm_num, Real.exp_add]; ring
      _ ≤ max 1 (C₁ * Real.exp 5) * t * ∏ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t), (1 - (1 : ℝ) / p) := by
          gcongr
          · exact prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
              linarith [one_div_le_one_div_of_le (by norm_num) hp2]
          · exact le_max_right _ _

/-! ### Part 2: CRT Counting of Linear Congruences Modulo a Primorial -/

/-- Count of `y ∈ {0, ..., p-1}` satisfying `P (y : ZMod p)` (avoids `NeZero p` in products). -/
noncomputable def zmodCard (p : ℕ) (P : ZMod p → Prop) : ℕ :=
  ((Finset.range p).filter (fun y : ℕ => P (y : ZMod p))).card

lemma zmodCard_eq_univ_card {p : ℕ} [NeZero p] (P : ZMod p → Prop) :
    zmodCard p P = ((Finset.univ : Finset (ZMod p)).filter P).card := by
  refine Finset.card_bij (fun y _ => (y : ZMod p))
    (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
    (fun a ha b hb hab => by
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this)
    (fun z hz => ⟨z.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z), by
      rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hz).2⟩, ZMod.natCast_zmod_val z⟩)

/-- Exact CRT product formula: for a finite set `S` of primes with product `P = ∏ p ∈ S, p`
and per-prime predicates `cond p : ZMod p → Prop`, the number of `x ∈ {0, ..., P-1}` satisfying
`∀ p ∈ S, cond p (x : ZMod p)` equals `∏ p ∈ S, zmodCard p (cond p)`. -/
lemma card_crt_primorial (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (cond : ∀ p : ℕ, ZMod p → Prop) :
    zmodCard (∏ p ∈ S, p) (fun x => ∀ p ∈ S, cond p ((x.val : ℕ) : ZMod p)) =
    ∏ p ∈ S, zmodCard p (cond p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [zmodCard]
  | insert a s ha ih =>
    have hap : a.Prime := hS a (mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hPs_pos : 1 ≤ ∏ p ∈ s, p := prod_pos fun p hp => (hs p hp).pos
    have : NeZero (∏ p ∈ s, p) := ⟨by omega⟩
    have : NeZero a := ⟨hap.ne_zero⟩
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hap (hs p hp)).mpr fun h => ha (h ▸ hp)
    rw [prod_insert ha, prod_insert ha]
    set P_s := ∏ p ∈ s, p
    have : NeZero (a * P_s) := ⟨mul_ne_zero hap.ne_zero (by omega)⟩
    rw [zmodCard_eq_univ_card, zmodCard_eq_univ_card, ← ih hs, zmodCard_eq_univ_card]
    let e : ZMod (a * P_s) ≃+* ZMod a × ZMod P_s := ZMod.chineseRemainder hcop
    have he_val : ∀ x : ZMod (a * P_s),
        (e x).1 = ((x.val : ℕ) : ZMod a) ∧
        ∀ p ∈ s, (((e x).2.val : ℕ) : ZMod p) = ((x.val : ℕ) : ZMod p) := by
      intro x
      have hx_cast : ((x.val : ℕ) : ZMod (a * P_s)) = x := ZMod.natCast_zmod_val x
      have he_eq : e x = (((x.val : ℕ) : ZMod a), ((x.val : ℕ) : ZMod P_s)) := by
        conv_lhs => rw [← hx_cast]
        rw [map_natCast]; rfl
      refine ⟨by rw [he_eq], fun p hp => ?_⟩
      have he2 : (e x).2 = ((x.val : ℕ) : ZMod P_s) := by rw [he_eq]
      have hmod : (e x).2.val = x.val % P_s := by rw [he2, ZMod.val_natCast]
      have hp_dvd : p ∣ P_s := dvd_prod_of_mem _ hp
      rw [hmod]
      have hcong : x.val % P_s ≡ x.val [MOD p] := (Nat.mod_modEq x.val P_s).of_dvd hp_dvd
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hcong
    set A := (Finset.univ : Finset (ZMod a)).filter (fun y => cond a y)
    set B := (Finset.univ : Finset (ZMod P_s)).filter (fun z => ∀ p ∈ s, cond p ((z.val : ℕ) : ZMod p))
    have hbij : ((Finset.univ : Finset (ZMod (a * P_s))).filter
        (fun x => ∀ p ∈ insert a s, cond p ((x.val : ℕ) : ZMod p))).card = (A ×ˢ B).card := by
      refine Finset.card_bij (fun x _ => e x)
        (fun x hx => by
          have hall := (mem_filter.mp hx).2
          have hv := he_val x
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · rw [hv.1]; exact hall a (mem_insert_self a s)
          · intro p hp; rw [hv.2 p hp]; exact hall p (mem_insert_of_mem hp))
        (fun x _ y _ h => e.injective h)
        (fun ⟨y, z⟩ hyz => by
          rw [mem_product, mem_filter, mem_filter] at hyz
          refine ⟨e.symm (y, z), mem_filter.mpr ⟨mem_univ _, fun p hp => ?_⟩, e.apply_symm_apply _⟩
          have hv := he_val (e.symm (y, z))
          rw [e.apply_symm_apply] at hv
          rcases mem_insert.mp hp with rfl | hps
          · rw [← hv.1]; exact hyz.1.2
          · rw [← hv.2 p hps]; exact hyz.2.2 p hps)
    convert hbij.trans (card_product A B)

/-- Exact periodicity count for `k ∈ ℤ` in a shifted interval `(A, B]` satisfying a `P`-periodic predicate:
for `P ≥ 1`, `R ⊆ ZMod P`, and `A ≤ B`,
`|#{k ∈ ℤ : A < k ≤ B ∧ (k : ZMod P) ∈ R} - ((B - A) / P) * #R| ≤ P + 2`. -/
lemma card_periodic_Ioc_int {P : ℕ} (hP : 1 ≤ P) (R : Finset (ZMod P)) {A B : ℝ} (hAB : A ≤ B) :
    let K := (Icc (⌊A⌋ + 1) ⌊B⌋).filter (fun k : ℤ => (k : ZMod P) ∈ R)
    |(K.card : ℝ) - ((B - A) / P) * (R.card : ℝ)| ≤ (P : ℝ) + 2 := by
  intro K
  have : NeZero P := ⟨by omega⟩
  set lo : ℤ := ⌊A⌋ + 1
  set hi : ℤ := ⌊B⌋
  -- Shift by `lo - 1` so `k = (lo - 1) + n` with `n ∈ Icc 1 N` (`N = (hi - lo + 1).toNat`)
  let R' : Finset (ZMod P) := R.image (fun z => z - ((lo - 1 : ℤ) : ZMod P))
  have hR'_card : R'.card = R.card := card_image_of_injective R (fun a b h => sub_left_inj.mp h)
  set N : ℕ := (hi + 1 - lo).toNat
  have hK_eq : K.card = ((Icc 1 N).filter (fun n : ℕ => (n : ZMod P) ∈ R')).card := by
    refine Finset.card_bij (fun k _ => (k - (lo - 1)).toNat)
      (fun k hk => by
        rw [mem_filter, mem_Icc] at hk
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        refine mem_image.mpr ⟨(k : ZMod P), hk.2, ?_⟩
        have hpos : (0 : ℤ) ≤ k - (lo - 1) := by omega
        have hcast : (((k - (lo - 1)).toNat : ℕ) : ZMod P) = ((k - (lo - 1) : ℤ) : ZMod P) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
        rw [hcast]; push_cast; ring)
      (fun a ha b hb hab => by
        rw [mem_filter, mem_Icc] at ha hb; omega)
      (fun n hn => by
        rw [mem_filter, mem_Icc] at hn
        obtain ⟨z, hzR, hz_eq⟩ := mem_image.mp hn.2
        refine ⟨(lo - 1) + (n : ℤ), mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hcast : (((lo - 1) + (n : ℤ) : ℤ) : ZMod P) = z := by
          rw [Int.cast_add, Int.cast_natCast, ← hz_eq]; ring
        rwa [hcast])
  have hper := card_periodic_Icc hP R' N
  rw [← hK_eq, hR'_card] at hper
  have hN_err : |(N : ℝ) - (B - A)| ≤ 2 := by
    have hA1 : (⌊A⌋ : ℝ) ≤ A ∧ A < (⌊A⌋ : ℝ) + 1 := ⟨Int.floor_le A, Int.lt_floor_add_one A⟩
    have hB1 : (⌊B⌋ : ℝ) ≤ B ∧ B < (⌊B⌋ : ℝ) + 1 := ⟨Int.floor_le B, Int.lt_floor_add_one B⟩
    have hlo_hi : lo - 1 ≤ hi := by
      simp only [lo, hi]; linarith [Int.floor_mono hAB]
    have hN_eq : (N : ℝ) = (hi : ℝ) - (⌊A⌋ : ℝ) := by
      have : (0 : ℤ) ≤ hi + 1 - lo := by omega
      have h1 : ((N : ℕ) : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg this
      have h2 : (N : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by exact_mod_cast h1
      rw [h2]; simp only [lo]; push_cast; ring
    rw [hN_eq, abs_le]; constructor <;> linarith
  have hR_le : (R.card : ℝ) / P ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : R.card ≤ Fintype.card (ZMod P) := Finset.card_le_univ R
    rw [ZMod.card P] at this; exact_mod_cast this
  have hR_nn : 0 ≤ (R.card : ℝ) / P := by positivity
  have h1 := abs_le.mp hper
  have h2 : |((N : ℝ) - (B - A)) * ((R.card : ℝ) / P)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hR_nn]
    nlinarith [abs_nonneg ((N : ℝ) - (B - A))]
  have h3 := abs_le.mp h2
  have hrew1 : ((N : ℝ) / P) * (R.card : ℝ) = (N : ℝ) * ((R.card : ℝ) / P) := by ring
  have hrew2 : ((B - A) / P) * (R.card : ℝ) = (B - A) * ((R.card : ℝ) / P) := by ring
  rw [hrew1] at h1; rw [hrew2, abs_le]
  constructor <;> linarith

/-! ### Part 3: Local Congruence Counts `ν₁(p)` and `ν₂(p)` in `ZMod p` -/

set_option maxHeartbeats 800000 in
/-- For a prime `p` and integers `s, t, u, v, j` with `u * t - v * s = 1` and `j ≠ 0`:
count of `x : ZMod p` with `(x * s + u * j) ≠ 0 ∧ (x * t + v * j) ≠ 0`. -/
lemma card_zmod_both_ne_zero {p : ℕ} (hp : p.Prime) {s t u v j : ℤ}
    (hbez : u * t - v * s = 1) :
    letI : Fact p.Prime := ⟨hp⟩
    let c := ((Finset.univ : Finset (ZMod p)).filter
      (fun x : ZMod p => (x * (s : ZMod p) + (u * j : ℤ) ≠ 0) ∧ (x * (t : ZMod p) + (v * j : ℤ) ≠ 0))).card
    (p ∣ j.natAbs ∧ (p ∣ s.natAbs ∨ p ∣ t.natAbs) → c = 0) ∧
    (p = 2 → ¬ (2 ∣ j.natAbs ∨ 2 ∣ s.natAbs ∨ 2 ∣ t.natAbs) → c = 0) ∧
    (¬ (p ∣ j.natAbs ∧ (p ∣ s.natAbs ∨ p ∣ t.natAbs)) →
      (p = 2 → 2 ∣ j.natAbs ∨ 2 ∣ s.natAbs ∨ 2 ∣ t.natAbs) →
      c = if (p ∣ j.natAbs ∨ p ∣ s.natAbs ∨ p ∣ t.natAbs) then p - 1 else p - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro c
  have hbezZ : (u : ZMod p) * (t : ZMod p) - (v : ZMod p) * (s : ZMod p) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hbez
    simpa using this
  have hzero_iff : ∀ a : ℤ, (a : ZMod p) = 0 ↔ p ∣ a.natAbs := fun a => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  -- Count roots of `x * s + u * j = 0` and `x * t + v * j = 0` in the field `ZMod p`!
  set A : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x * (s : ZMod p) + (u * j : ℤ) = 0)
  set B : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x * (t : ZMod p) + (v * j : ℤ) = 0)
  have hc_compl : c + (A ∪ B).card = p := by
    have hdisj : Disjoint ((Finset.univ : Finset (ZMod p)).filter
        (fun x => x * (s : ZMod p) + (u * j : ℤ) ≠ 0 ∧ x * (t : ZMod p) + (v * j : ℤ) ≠ 0)) (A ∪ B) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      rw [mem_filter] at h1
      rcases mem_union.mp h2 with hA | hB
      · exact h1.2.1 (mem_filter.mp hA).2
      · exact h1.2.2 (mem_filter.mp hB).2
    have hunion : ((Finset.univ : Finset (ZMod p)).filter
        (fun x => x * (s : ZMod p) + (u * j : ℤ) ≠ 0 ∧ x * (t : ZMod p) + (v * j : ℤ) ≠ 0)) ∪ (A ∪ B) = Finset.univ := by
      ext x; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h1 : x * (s : ZMod p) + (u * j : ℤ) = 0
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : x * (t : ZMod p) + (v * j : ℤ) = 0
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h1, h2⟩
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, Finset.card_univ, ZMod.card p] at hcard
    exact hcard
  -- Helper: linear equation `x * a + b = 0` in field `ZMod p` has `1` root if `a ≠ 0`, `p` roots if `a = 0 ∧ b = 0`, `0` roots if `a = 0 ∧ b ≠ 0`
  have hlin : ∀ a b : ZMod p,
      ((Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x * a + b = 0)).card =
      if a ≠ 0 then 1 else if b = 0 then p else 0 := by
    intro a b
    by_cases ha : a ≠ 0
    · rw [if_pos ha]
      have hsing : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x * a + b = 0) = {-b * a⁻¹} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          have : x * a = -b := eq_neg_of_add_eq_zero_left h
          calc x = (x * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
            _ = -b * a⁻¹ := by rw [this]
        · intro h; rw [h, mul_assoc, inv_mul_cancel₀ ha, mul_one, neg_add_cancel]
      rw [hsing, card_singleton]
    · push Not at ha; subst ha
      rw [if_neg (not_not.mpr rfl)]
      by_cases hb : b = 0
      · subst hb; simp [ZMod.card p]
      · rw [if_neg hb]
        have hemp : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x * 0 + b = 0) = ∅ := by
          ext x; simp [hb]
        rw [hemp, card_empty]
  have hA_card : A.card = if (s : ZMod p) ≠ 0 then 1 else if (u * j : ZMod p) = 0 then p else 0 := by
    simpa [A, Int.cast_mul] using hlin (s : ZMod p) (u * j : ZMod p)
  have hB_card : B.card = if (t : ZMod p) ≠ 0 then 1 else if (v * j : ZMod p) = 0 then p else 0 := by
    simpa [B, Int.cast_mul] using hlin (t : ZMod p) (v * j : ZMod p)
  -- Check `A ∩ B`: `x * s + u * j = 0 ∧ x * t + v * j = 0` implies `j = 0` (by `u*t - v*s = 1`)!
  -- Specifically: `t * (x * s + u * j) - s * (x * t + v * j) = j * (u * t - v * s) = j`!
  have hAB_inter : ∀ x : ZMod p, x ∈ A ∩ B → (j : ZMod p) = 0 := by
    intro x hx
    rw [mem_inter, mem_filter, mem_filter] at hx
    have h1 : x * (s : ZMod p) + (u : ZMod p) * (j : ZMod p) = 0 := by simpa [Int.cast_mul] using hx.1.2
    have h2 : x * (t : ZMod p) + (v : ZMod p) * (j : ZMod p) = 0 := by simpa [Int.cast_mul] using hx.2.2
    have h3 : (t : ZMod p) * (x * (s : ZMod p) + (u : ZMod p) * (j : ZMod p)) -
        (s : ZMod p) * (x * (t : ZMod p) + (v : ZMod p) * (j : ZMod p)) =
        (j : ZMod p) * ((u : ZMod p) * (t : ZMod p) - (v : ZMod p) * (s : ZMod p)) := by ring
    rw [h1, h2, mul_zero, mul_zero, sub_self, hbezZ, mul_one] at h3
    exact h3.symm
  -- Notice also: `s = 0` and `t = 0` cannot both hold (since `u*t - v*s = 1 ≠ 0`!)
  have hst_not_both : ¬ ((s : ZMod p) = 0 ∧ (t : ZMod p) = 0) := by
    rintro ⟨hs0, ht0⟩
    rw [hs0, ht0, mul_zero, mul_zero, sub_self] at hbezZ
    exact zero_ne_one hbezZ
  have hsu_not_both : (s : ZMod p) = 0 → (u : ZMod p) ≠ 0 := by
    intro hs0 hu0; rw [hs0, hu0, zero_mul, mul_zero, sub_self] at hbezZ; exact zero_ne_one hbezZ
  have htv_not_both : (t : ZMod p) = 0 → (v : ZMod p) ≠ 0 := by
    intro ht0 hv0; rw [ht0, hv0, mul_zero, zero_mul, sub_self] at hbezZ; exact zero_ne_one hbezZ
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: `p ∣ j` and (`p ∣ s` or `p ∣ t`) → `A = univ` or `B = univ` → `c = 0`
    rintro ⟨hj, hs | ht⟩
    · have hj0 : (j : ZMod p) = 0 := (hzero_iff j).mpr hj
      have hs0 : (s : ZMod p) = 0 := (hzero_iff s).mpr hs
      rw [if_neg (not_not.mpr hs0), if_pos (by rw [hj0, mul_zero])] at hA_card
      have hAB_le : (A ∪ B).card ≤ p := by
        have := Finset.card_le_univ (A ∪ B); rwa [ZMod.card p] at this
      have hAB_ge : p ≤ (A ∪ B).card := by have := card_le_card (subset_union_left (s₁ := A) (s₂ := B)); omega
      omega
    · have hj0 : (j : ZMod p) = 0 := (hzero_iff j).mpr hj
      have ht0 : (t : ZMod p) = 0 := (hzero_iff t).mpr ht
      rw [if_neg (not_not.mpr ht0), if_pos (by rw [hj0, mul_zero])] at hB_card
      have hAB_le : (A ∪ B).card ≤ p := by
        have := Finset.card_le_univ (A ∪ B); rwa [ZMod.card p] at this
      have hAB_ge : p ≤ (A ∪ B).card := by have := card_le_card (subset_union_right (s₁ := A) (s₂ := B)); omega
      omega
  · -- Case 2: `p = 2` and `2 ∤ j, 2 ∤ s, 2 ∤ t` → `A.card = 1, B.card = 1, A ∩ B = ∅` → `(A ∪ B).card = 2` → `c = 0`
    intro hp2 hnot
    push Not at hnot
    have hj0 : (j : ZMod p) ≠ 0 := fun h => hnot.1 (hp2 ▸ (hzero_iff j).mp h)
    have hs0 : (s : ZMod p) ≠ 0 := fun h => hnot.2.1 (hp2 ▸ (hzero_iff s).mp h)
    have ht0 : (t : ZMod p) ≠ 0 := fun h => hnot.2.2 (hp2 ▸ (hzero_iff t).mp h)
    rw [if_pos hs0] at hA_card; rw [if_pos ht0] at hB_card
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x h1 h2 => hj0 (hAB_inter x (mem_inter.mpr ⟨h1, h2⟩))
    have hcard_u : (A ∪ B).card = 2 := by rw [card_union_of_disjoint hdisj, hA_card, hB_card]
    omega
  · -- Case 3: Remaining cases
    intro hno1 hno2
    by_cases hcond : p ∣ j.natAbs ∨ p ∣ s.natAbs ∨ p ∣ t.natAbs
    · rw [if_pos hcond]
      rcases hcond with hj | hs | ht
      · have hj0 : (j : ZMod p) = 0 := (hzero_iff j).mpr hj
        have hs0 : (s : ZMod p) ≠ 0 := fun h => hno1 ⟨hj, Or.inl ((hzero_iff s).mp h)⟩
        have ht0 : (t : ZMod p) ≠ 0 := fun h => hno1 ⟨hj, Or.inr ((hzero_iff t).mp h)⟩
        -- Both `A` and `B` are `{0}`!
        have hA0 : A = {0} := by
          ext x; simp only [A, mem_filter, mem_univ, true_and, mem_singleton, Int.cast_mul, hj0, mul_zero, add_zero]
          exact ⟨fun h => (mul_eq_zero.mp h).resolve_right hs0, fun h => by rw [h, zero_mul]⟩
        have hB0 : B = {0} := by
          ext x; simp only [B, mem_filter, mem_univ, true_and, mem_singleton, Int.cast_mul, hj0, mul_zero, add_zero]
          exact ⟨fun h => (mul_eq_zero.mp h).resolve_right ht0, fun h => by rw [h, zero_mul]⟩
        rw [hA0, hB0, union_idempotent, card_singleton] at hc_compl; omega
      · have hs0 : (s : ZMod p) = 0 := (hzero_iff s).mpr hs
        have hj0 : (j : ZMod p) ≠ 0 := fun h => hno1 ⟨(hzero_iff j).mp h, Or.inl hs⟩
        have ht0 : (t : ZMod p) ≠ 0 := fun h => hst_not_both ⟨hs0, h⟩
        have hu0 : (u : ZMod p) ≠ 0 := hsu_not_both hs0
        rw [if_neg (not_not.mpr hs0), if_neg (mul_ne_zero hu0 hj0)] at hA_card
        rw [if_pos ht0] at hB_card
        have hAe : A = ∅ := card_eq_zero.mp hA_card
        rw [hAe, empty_union, hB_card] at hc_compl; omega
      · have ht0 : (t : ZMod p) = 0 := (hzero_iff t).mpr ht
        have hj0 : (j : ZMod p) ≠ 0 := fun h => hno1 ⟨(hzero_iff j).mp h, Or.inr ht⟩
        have hs0 : (s : ZMod p) ≠ 0 := fun h => hst_not_both ⟨h, ht0⟩
        have hv0 : (v : ZMod p) ≠ 0 := htv_not_both ht0
        rw [if_pos hs0] at hA_card
        rw [if_neg (not_not.mpr ht0), if_neg (mul_ne_zero hv0 hj0)] at hB_card
        have hBe : B = ∅ := card_eq_zero.mp hB_card
        rw [hBe, union_empty, hA_card] at hc_compl; omega
    · rw [if_neg hcond]
      push Not at hcond
      have hj0 : (j : ZMod p) ≠ 0 := fun h => hcond.1 ((hzero_iff j).mp h)
      have hs0 : (s : ZMod p) ≠ 0 := fun h => hcond.2.1 ((hzero_iff s).mp h)
      have ht0 : (t : ZMod p) ≠ 0 := fun h => hcond.2.2 ((hzero_iff t).mp h)
      rw [if_pos hs0] at hA_card; rw [if_pos ht0] at hB_card
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x h1 h2 => hj0 (hAB_inter x (mem_inter.mpr ⟨h1, h2⟩))
      have hcard_u : (A ∪ B).card = 2 := by rw [card_union_of_disjoint hdisj, hA_card, hB_card]
      have hp2 : p ≠ 2 := fun h => by
        subst h
        rcases hno2 rfl with hj | hs | ht
        · exact hcond.1 hj
        · exact hcond.2.1 hs
        · exact hcond.2.2 ht
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      omega

/-- For a prime `p` and integers `s, t, u, v, j` with `u * t - v * s = 1`:
count of `x : ZMod p` with `x * t + v * j ≠ 0`. -/
lemma card_zmod_right_ne_zero {p : ℕ} (hp : p.Prime) {s t u v j : ℤ}
    (hbez : u * t - v * s = 1) :
    letI : Fact p.Prime := ⟨hp⟩
    let c := ((Finset.univ : Finset (ZMod p)).filter
      (fun x : ZMod p => x * (t : ZMod p) + (v * j : ℤ) ≠ 0)).card
    (p ∣ j.natAbs ∧ p ∣ t.natAbs → c = 0) ∧
    (¬ (p ∣ j.natAbs ∧ p ∣ t.natAbs) → c = if p ∣ t.natAbs then p else p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  intro c
  have hbezZ : (u : ZMod p) * (t : ZMod p) - (v : ZMod p) * (s : ZMod p) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hbez; simpa using this
  have hzero_iff : ∀ a : ℤ, (a : ZMod p) = 0 ↔ p ∣ a.natAbs := fun a => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  set B : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x * (t : ZMod p) + (v * j : ℤ) = 0)
  have hc_compl : c + B.card = p := by
    have h := card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun x : ZMod p => x * (t : ZMod p) + (v * j : ℤ) ≠ 0)
    simp only [not_not, Finset.card_univ, ZMod.card p] at h; exact h
  have htv : (t : ZMod p) = 0 → (v : ZMod p) ≠ 0 := by
    intro ht0 hv0; rw [ht0, hv0, mul_zero, zero_mul, sub_self] at hbezZ; exact zero_ne_one hbezZ
  constructor
  · rintro ⟨hj, ht⟩
    have hj0 : (j : ZMod p) = 0 := (hzero_iff j).mpr hj
    have ht0 : (t : ZMod p) = 0 := (hzero_iff t).mpr ht
    have hBu : B = Finset.univ := by ext x; simp [B, ht0, Int.cast_mul, hj0]
    rw [hBu, Finset.card_univ, ZMod.card p] at hc_compl; omega
  · intro hno
    by_cases ht : p ∣ t.natAbs
    · rw [if_pos ht]
      have ht0 : (t : ZMod p) = 0 := (hzero_iff t).mpr ht
      have hj0 : (j : ZMod p) ≠ 0 := fun h => hno ⟨(hzero_iff j).mp h, ht⟩
      have hv0 : (v : ZMod p) ≠ 0 := htv ht0
      have hBe : B = ∅ := by
        ext x; simp only [B, mem_filter, mem_univ, true_and, notMem_empty, iff_false, ht0, mul_zero, zero_add, Int.cast_mul]
        exact mul_ne_zero hv0 hj0
      rw [hBe, card_empty] at hc_compl; omega
    · rw [if_neg ht]
      have ht0 : (t : ZMod p) ≠ 0 := fun h => ht ((hzero_iff t).mp h)
      have hBs : B = {-(v * j : ZMod p) * (t : ZMod p)⁻¹} := by
        ext x; simp only [B, mem_filter, mem_univ, true_and, mem_singleton, Int.cast_mul]
        constructor
        · intro h
          have : x * (t : ZMod p) = -((v : ZMod p) * (j : ZMod p)) := eq_neg_of_add_eq_zero_left h
          calc x = (x * (t : ZMod p)) * (t : ZMod p)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ht0, mul_one]
            _ = -((v : ZMod p) * (j : ZMod p)) * (t : ZMod p)⁻¹ := by rw [this]
        · intro h; rw [h, mul_assoc, inv_mul_cancel₀ ht0, mul_one, neg_add_cancel]
      rw [hBs, card_singleton] at hc_compl
      have hp1 := hp.one_le; omega

/-! ### Part 4: Exact Rational Overlap Limit (`eq:intersection asymptotic - almost there`) -/

set_option maxHeartbeats 1600000 in
/-- Exact limit of `PT T (NSet α ∩ NSet β) / (kappa α * kappa β)` as `T → ∞` for rational `α/β ∈ ℚ \ ℕ`
with `α > β ≥ 2` and `R = [α, β] > 1`. -/
theorem PT_NSet_inter_rational_limit {α β : ℝ} (hβ : 2 ≤ β) (hβα : β < α)
    (hrat : RatioRat α β) (hnotN : ∀ k : ℕ, α ≠ (k : ℝ) * β) (hR1 : 1 < bracket α β) :
    ∃ (L : ℝ), Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds L) ∧
      ∃ (s t : ℕ), 0 < s ∧ 0 < t ∧ s.Coprime t ∧ α / β = (s : ℝ) / (t : ℝ) ∧
        let R := bracket α β
        let Q₁ := ∏ p ∈ (primesLE ⌊β⌋₊).filter (fun p => p ∣ s * t), p
        let Q₂ := ∏ p ∈ (primesLE ⌊α⌋₊ \ primesLE ⌊β⌋₊).filter (fun p => p ∣ t), p
        let C_prod := ∏ p ∈ (primesLE ⌊β⌋₊).filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2
        let S_sum := ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime (Q₁ * Q₂) ∧ 2 ∣ j * Q₁),
          2 * (1 - (j : ℝ) / R) * ∏ p ∈ (primesLE ⌊β⌋₊).filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        L / (kappa α * kappa β) ≤
          (2 * C_prod * S_sum / R) *
            (∏ p ∈ (primesLE ⌊β⌋₊).filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (primesLE ⌊α⌋₊ \ primesLE ⌊β⌋₊).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) +
          (if α / β < R then (1 / (α / β)) * (∏ p ∈ primesLE ⌊β⌋₊, (1 - (1 : ℝ) / p))⁻¹ else 0) := by
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hα2 : 2 ≤ α := by linarith
  obtain ⟨q, hq⟩ := hrat
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hα_pos hβ_pos
    exact_mod_cast this
  set s : ℕ := q.num.natAbs
  set t : ℕ := q.den
  have hs_pos : 0 < s := rat_num_pos_of_pos hq_pos
  have ht_pos : 0 < t := q.den_pos
  have hcop : s.Coprime t := q.reduced
  have hq_eq : α / β = (s : ℝ) / (t : ℝ) := by
    have h1 := congrArg (fun x : ℚ => (x : ℝ)) (rat_eq_div_num_den hq_pos)
    push_cast at h1; linarith
  set R : ℝ := bracket α β
  have hR_s : R = (s : ℝ) / α := (bracket_of_reduced hα_pos hβ_pos hs_pos ht_pos hcop hq_eq).1
  have hR_t : R = (t : ℝ) / β := (bracket_of_reduced hα_pos hβ_pos hs_pos ht_pos hcop hq_eq).2
  have hR_pos : 0 < R := by linarith
  -- Bézout integers `u * t - v * s = 1`
  set u : ℤ := Nat.gcdB s t
  set v : ℤ := -(Nat.gcdA s t)
  have hbez : u * (t : ℤ) - v * (s : ℤ) = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab s t
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    simp only [u, v]; linarith
  -- Primorial `P_α = ∏_{p ≤ α} p`
  set S_α := primesLE ⌊α⌋₊
  set S_β := primesLE ⌊β⌋₊
  have hS_β_sub : S_β ⊆ S_α := primesLE_mono (Nat.floor_mono hβα.le)
  have hS_α_pr : ∀ p ∈ S_α, p.Prime := fun p hp => (mem_primesLE.mp hp).2
  have hS_β_pr : ∀ p ∈ S_β, p.Prime := fun p hp => (mem_primesLE.mp hp).2
  set P_α := ∏ p ∈ S_α, p
  have hP_α_pos : 1 ≤ P_α := prod_pos fun p hp => (hS_α_pr p hp).pos
  have : NeZero P_α := ⟨by omega⟩
  -- For each `j ∈ ℤ`, define the admissible residue set `Res j ⊆ ZMod P_α`:
  let cond_p : ℤ → ∀ p : ℕ, ZMod p → Prop := fun j p x =>
    if p ∈ S_β then
      x * (s : ZMod p) + (u * j : ℤ) ≠ 0 ∧ x * (t : ZMod p) + (v * j : ℤ) ≠ 0
    else
      x * (t : ZMod p) + (v * j : ℤ) ≠ 0
  let Res : ℤ → Finset (ZMod P_α) := fun j =>
    Finset.univ.filter fun x : ZMod P_α => ∀ p ∈ S_α, cond_p j p ((x.val : ℕ) : ZMod p)
  -- For `j = 0`: `S_0` counts `k ≥ 1` with `IsRough α (k * t) ∧ IsRough β (k * s)` and `k ≤ T / (α * β * R)`.
  -- For `|j| < R`, `j ≠ 0`: `S_j` counts `k ∈ ℤ` with `1 ≤ k * s + u * j ≤ ⌊T / β⌋₊` and `k ∈ Res j` (mod `P_α`).
  -- Define the exact limiting value `L`:
  set J_set : Finset ℤ := Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ)
  let L_j : ℤ → ℝ := fun j =>
    if j = 0 then
      if α / β < R ∧ IsRough α t ∧ IsRough β s then
        (1 / (α * β * R)) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p)
      else 0
    else
      (1 - (j.natAbs : ℝ) / R) * (1 / (α * β * R)) * ((Res j).card : ℝ) / (P_α : ℝ)
  set L : ℝ := ∑ j ∈ J_set, L_j j
  -- Step 1: Prove `PT T (NSet α ∩ NSet β) → L` as `T → ∞`!
  have hTendsto : Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds L) := by
    -- Show `|PT T (NSet α ∩ NSet β) - L| ≤ C_err / T` for `T ≥ 2 * β * s`!
    set C_err : ℝ := 4 + (J_set.card : ℝ) * ((P_α : ℝ) + 4)
    have hbound : ∀ T : ℝ, 2 * β * (s : ℝ) ≤ T → |PT T (NSet α ∩ NSet β) - L| ≤ C_err / T := by
      intro T hT
      have hT1 : 1 ≤ T := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos
        nlinarith
      have hPT := PT_union_inter_eq_sum (α := α) (β := β) (T := T) (by linarith) (by linarith) hT1
        (IsRough α) (IsRough β) (fun _ h => h.1) (fun _ h => h.1)
      change |PT T (NSet α ∩ NSet β) - (1 / T) *
        ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter (IsRough β), ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α),
          max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|)| ≤ 4 / T at hPT
      -- Reindex `(n, m)` via the SL_2(ℤ) bijection `(j, k) = (n * t - m * s, m * u - n * v)`!
      -- Notice: `|m * α - n * β| = |j| / R`, so only `j ∈ J_set` with `|j| < R` contribute!
      let S_fin : ℤ → Finset ℤ := fun j =>
        (Icc (⌊((1 : ℝ) - (u : ℝ) * (j : ℝ)) / (s : ℝ)⌋ + 1) ⌊((⌊T / β⌋₊ : ℝ) - (u : ℝ) * (j : ℝ)) / (s : ℝ)⌋).filter
          (fun k : ℤ => IsRough α (k * (t : ℤ) + v * j).toNat ∧ IsRough β (k * (s : ℤ) + u * j).toNat)
      -- Wait: `1 ≤ k * s + u * j` is `((1 - u*j)/s) ≤ k`, NOT strict `<`, so include `⌊((1 - u*j)/s)⌋` too or use `(0 - u*j)/s < k`!
      -- YES! Since `k * s + u * j` is an integer, `1 ≤ k * s + u * j ↔ 0 < k * s + u * j ↔ (-(u*j)/s) < k`!!
      -- WHOA!! `1 ≤ k * s + u * j ↔ -(u * j : ℝ) / s < k`!! That matches `Icc (⌊A⌋ + 1) ⌊B⌋` with `A = -(u * j : ℝ) / s`, `B = (⌊T / β⌋₊ - u * j) / s` EXACTLY!
      let A_j : ℤ → ℝ := fun j => -((u : ℝ) * (j : ℝ)) / (s : ℝ)
      let B_j : ℤ → ℝ := fun j => ((⌊T / β⌋₊ : ℝ) - (u : ℝ) * (j : ℝ)) / (s : ℝ)
      let K_j : ℤ → Finset ℤ := fun j =>
        (Icc (⌊A_j j⌋ + 1) ⌊B_j j⌋).filter
          (fun k : ℤ => IsRough α (k * (t : ℤ) + v * j).toNat ∧ IsRough β (k * (s : ℤ) + u * j).toNat)
      have hdouble_eq :
          ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter (IsRough β), ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α),
            max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) =
          ∑ j ∈ J_set, max 0 (1 - (j.natAbs : ℝ) / R) * ((K_j j).card : ℝ) := by
        -- Keep only pairs `(n, m)` with `|m * α - n * β| < 1`
        set Pairs := (((Icc 1 ⌊T / β⌋₊).filter (IsRough β)) ×ˢ ((Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α))).filter
          (fun nm => |(nm.2 : ℝ) * α - (nm.1 : ℝ) * β| < 1)
        have hLHS : ∑ n ∈ (Icc 1 ⌊T / β⌋₊).filter (IsRough β), ∑ m ∈ (Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α),
              max 0 (1 - |(m : ℝ) * α - (n : ℝ) * β|) =
            ∑ nm ∈ Pairs, (1 - |(nm.2 : ℝ) * α - (nm.1 : ℝ) * β|) := by
          rw [← sum_product']
          have h1 : ∀ nm ∈ ((Icc 1 ⌊T / β⌋₊).filter (IsRough β)) ×ˢ ((Icc 1 ⌊(T + 1) / α⌋₊).filter (IsRough α)),
              max 0 (1 - |(nm.2 : ℝ) * α - (nm.1 : ℝ) * β|) =
              if |(nm.2 : ℝ) * α - (nm.1 : ℝ) * β| < 1 then 1 - |(nm.2 : ℝ) * α - (nm.1 : ℝ) * β| else 0 := fun nm _ => by
            split_ifs with h
            · exact max_eq_right (by linarith)
            · exact max_eq_left (by linarith)
          rw [sum_congr rfl h1, ← sum_filter]
        rw [hLHS]
        -- Group `Pairs` by `j = n * t - m * s ∈ J_set`:
        have hdist_eq : ∀ n m : ℕ, |(m : ℝ) * α - (n : ℝ) * β| =
            ((((n : ℤ) * (t : ℤ) - (m : ℤ) * (s : ℤ)).natAbs : ℝ)) / R := fun n m => by
          have hα_eq : α = β * ((s : ℝ) / (t : ℝ)) := by rw [← hq_eq]; field_simp
          rw [hR_t, hα_eq]
          have h1 : (m : ℝ) * (β * ((s : ℝ) / (t : ℝ))) - (n : ℝ) * β =
              -((((n : ℤ) * (t : ℤ) - (m : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((t : ℝ) / β)) := by
            push_cast; field_simp [show (t : ℝ) ≠ 0 by positivity, hβ_pos.ne']; ring
          rw [h1, abs_neg, abs_div, abs_of_pos (div_pos (by positivity) hβ_pos)]
          congr 1; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hmap : ∀ nm ∈ Pairs, ((nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ)) ∈ J_set := by
          intro nm hnm
          have hlt := (mem_filter.mp hnm).2
          rw [hdist_eq] at hlt
          have habs_lt : (((nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ)).natAbs : ℝ) < R :=
            (div_lt_one hR_pos).mp hlt
          have hle_fl : ((nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ)).natAbs ≤ ⌊R⌋₊ :=
            Nat.le_floor habs_lt.le
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← sum_fiberwise_of_maps_to hmap]
        refine sum_congr rfl fun j hj => ?_
        by_cases hj_lt : (j.natAbs : ℝ) < R
        · rw [max_eq_right (by have := (div_lt_one hR_pos).mpr hj_lt; linarith)]
          have hconst : ∀ nm ∈ Pairs.filter (fun nm => (nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ) = j),
              1 - |(nm.2 : ℝ) * α - (nm.1 : ℝ) * β| = 1 - (j.natAbs : ℝ) / R := fun nm hnm => by
            rw [hdist_eq, (mem_filter.mp hnm).2]
          rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          exact_mod_cast Finset.card_bij (fun (nm : ℕ × ℕ) _ => (nm.2 : ℤ) * u - (nm.1 : ℤ) * v)
            (fun nm hnm => by
              rw [mem_filter, mem_filter, mem_product, mem_filter, mem_filter, mem_Icc, mem_Icc] at hnm
              have hjeq : (nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ) = j := by
                rw [← hnm.2, Int.subNatNat_eq_coe]; push_cast; rfl
              set k : ℤ := (nm.2 : ℤ) * u - (nm.1 : ℤ) * v
              have hn_eq : k * (s : ℤ) + u * j = (nm.1 : ℤ) := by
                calc k * (s : ℤ) + u * j = ((nm.2 : ℤ) * u - (nm.1 : ℤ) * v) * (s : ℤ) + u * ((nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ)) := by rw [← hjeq]
                  _ = (nm.1 : ℤ) * (u * (t : ℤ) - v * (s : ℤ)) := by ring
                  _ = (nm.1 : ℤ) := by rw [hbez, mul_one]
              have hm_eq : k * (t : ℤ) + v * j = (nm.2 : ℤ) := by
                calc k * (t : ℤ) + v * j = ((nm.2 : ℤ) * u - (nm.1 : ℤ) * v) * (t : ℤ) + v * ((nm.1 : ℤ) * (t : ℤ) - (nm.2 : ℤ) * (s : ℤ)) := by rw [← hjeq]
                  _ = (nm.2 : ℤ) * (u * (t : ℤ) - v * (s : ℤ)) := by ring
                  _ = (nm.2 : ℤ) := by rw [hbez, mul_one]
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
              · -- `⌊A_j j⌋ + 1 ≤ k ↔ A_j j < k`
                have hgt : A_j j < (k : ℝ) := by
                  simp only [A_j]
                  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < s)]
                  have hn1 : (1 : ℝ) ≤ nm.1 := by exact_mod_cast hnm.1.1.1.1.1
                  have h1 : (k : ℝ) * (s : ℝ) + (u : ℝ) * (j : ℝ) = (nm.1 : ℝ) := by exact_mod_cast hn_eq
                  linarith
                have := Int.floor_lt.mpr hgt; omega
              · -- `k ≤ ⌊B_j j⌋ ↔ k ≤ B_j j`
                refine Int.le_floor.mpr ?_
                simp only [B_j]
                rw [le_div_iff₀ (by positivity : (0 : ℝ) < s)]
                have hn2 : (nm.1 : ℝ) ≤ (⌊T / β⌋₊ : ℝ) := by exact_mod_cast hnm.1.1.1.1.2
                have h1 : (k : ℝ) * (s : ℝ) + (u : ℝ) * (j : ℝ) = (nm.1 : ℝ) := by exact_mod_cast hn_eq
                linarith
              · rw [hm_eq, Int.toNat_natCast]; exact hnm.1.1.2.2
              · rw [hn_eq, Int.toNat_natCast]; exact hnm.1.1.1.2)
            (fun a ha b hb hab => by
              have hja := (mem_filter.mp ha).2
              have hjb := (mem_filter.mp hb).2
              rw [Int.subNatNat_eq_coe] at hja hjb
              push_cast at hja hjb
              have ha1 : (a.1 : ℤ) = ((a.2 : ℤ) * u - (a.1 : ℤ) * v) * (s : ℤ) + u * j := by
                rw [← hja]; calc (a.1 : ℤ) = (a.1 : ℤ) * (u * (t : ℤ) - v * (s : ℤ)) := by rw [hbez, mul_one]
                  _ = _ := by ring
              have hb1 : (b.1 : ℤ) = ((b.2 : ℤ) * u - (b.1 : ℤ) * v) * (s : ℤ) + u * j := by
                rw [← hjb]; calc (b.1 : ℤ) = (b.1 : ℤ) * (u * (t : ℤ) - v * (s : ℤ)) := by rw [hbez, mul_one]
                  _ = _ := by ring
              have ha2 : (a.2 : ℤ) = ((a.2 : ℤ) * u - (a.1 : ℤ) * v) * (t : ℤ) + v * j := by
                rw [← hja]; calc (a.2 : ℤ) = (a.2 : ℤ) * (u * (t : ℤ) - v * (s : ℤ)) := by rw [hbez, mul_one]
                  _ = _ := by ring
              have hb2 : (b.2 : ℤ) = ((b.2 : ℤ) * u - (b.1 : ℤ) * v) * (t : ℤ) + v * j := by
                rw [← hjb]; calc (b.2 : ℤ) = (b.2 : ℤ) * (u * (t : ℤ) - v * (s : ℤ)) := by rw [hbez, mul_one]
                  _ = _ := by ring
              rw [hab] at ha1 ha2
              exact Prod.ext (by omega) (by omega))
            (fun k hk => by
              rw [mem_filter, mem_Icc] at hk
              have hk_gt : A_j j < (k : ℝ) := Int.floor_lt.mp (by omega)
              have hk_le : (k : ℝ) ≤ B_j j := Int.le_floor.mp hk.1.2
              have hn_posZ : (0 : ℤ) < k * (s : ℤ) + u * j := by
                have h1 : (0 : ℝ) < (k : ℝ) * (s : ℝ) + (u : ℝ) * (j : ℝ) := by
                  simp only [A_j] at hk_gt
                  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < s)).mp hk_gt
                  linarith
                exact_mod_cast h1
              have hn_leZ : k * (s : ℤ) + u * j ≤ (⌊T / β⌋₊ : ℤ) := by
                have h1 : (k : ℝ) * (s : ℝ) + (u : ℝ) * (j : ℝ) ≤ (⌊T / β⌋₊ : ℝ) := by
                  simp only [B_j] at hk_le
                  have := (le_div_iff₀ (by positivity : (0 : ℝ) < s)).mp hk_le
                  linarith
                exact_mod_cast h1
              set n := (k * (s : ℤ) + u * j).toNat
              set m := (k * (t : ℤ) + v * j).toNat
              have hn_cast : (n : ℤ) = k * (s : ℤ) + u * j := Int.toNat_of_nonneg (by omega)
              have hm_pos : 1 ≤ m := hk.2.1.1
              have hm_nonneg : (0 : ℤ) ≤ k * (t : ℤ) + v * j := by
                by_contra hneg; push Not at hneg
                have : m = 0 := Int.toNat_of_nonpos hneg.le
                omega
              have hm_cast : (m : ℤ) = k * (t : ℤ) + v * j := Int.toNat_of_nonneg hm_nonneg
              have hjeq : (n : ℤ) * (t : ℤ) - (m : ℤ) * (s : ℤ) = j := by
                rw [hn_cast, hm_cast]
                calc (k * (s : ℤ) + u * j) * (t : ℤ) - (k * (t : ℤ) + v * j) * (s : ℤ)
                    = j * (u * (t : ℤ) - v * (s : ℤ)) := by ring
                  _ = j := by rw [hbez, mul_one]
              have hdist_lt1 : |(m : ℝ) * α - (n : ℝ) * β| < 1 := by
                rw [hdist_eq, hjeq, div_lt_one hR_pos]; exact hj_lt
              have hm_le : m ≤ ⌊(T + 1) / α⌋₊ := by
                refine Nat.le_floor ?_
                rw [le_div_iff₀ hα_pos]
                have hn_leT : (n : ℝ) * β ≤ T := by
                  have h1 : (n : ℝ) ≤ (⌊T / β⌋₊ : ℝ) := by exact_mod_cast (by omega : (n : ℤ) ≤ ⌊T / β⌋₊)
                  exact (le_div_iff₀ hβ_pos).mp (h1.trans (Nat.floor_le (by positivity)))
                have h2 := (abs_lt.mp hdist_lt1).2
                linarith
              refine ⟨(n, m), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hk.2.2⟩,
                 mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_pos, hm_le⟩, hk.2.1⟩⟩, hdist_lt1⟩,
                 Int.subNatNat_eq_coe.trans (by push_cast; exact hjeq)⟩, ?_⟩
              dsimp; rw [hm_cast, hn_cast]
              calc (k * (t : ℤ) + v * j) * u - (k * (s : ℤ) + u * j) * v
                  = k * (u * (t : ℤ) - v * (s : ℤ)) := by ring
                _ = k := by rw [hbez, mul_one])
        · -- `|j| ≥ R`, so `max 0 (1 - |j|/R) = 0` and fiber is empty!
          push Not at hj_lt
          rw [max_eq_left (by have : 1 ≤ (j.natAbs : ℝ) / R := (one_le_div hR_pos).mpr hj_lt; linarith), zero_mul]
          refine sum_eq_zero fun nm hnm => ?_
          exfalso
          have h1 := (mem_filter.mp (mem_filter.mp hnm).1).2
          rw [hdist_eq, (mem_filter.mp hnm).2, div_lt_one hR_pos] at h1
          linarith
      -- Now bound `|(1 / T) * max 0 (1 - |j|/R) * (K_j j).card - L_j j| ≤ (P_α + 4) / T` for every `j ∈ J_set`!
      have hterm_err : ∀ j ∈ J_set,
          |(1 / T) * (max 0 (1 - (j.natAbs : ℝ) / R) * ((K_j j).card : ℝ)) - L_j j| ≤ ((P_α : ℝ) + 4) / T := by
        intro j hj
        have hAB : A_j j ≤ B_j j := by
          simp only [A_j, B_j]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ (⌊T / β⌋₊ : ℝ) by positivity]
        have hBA : B_j j - A_j j = (⌊T / β⌋₊ : ℝ) / (s : ℝ) := by simp only [A_j, B_j]; ring
        have hBA_err : |(B_j j - A_j j) - T / (α * β * R)| ≤ 1 := by
          rw [hBA]
          have hαR : α * β * R = β * (s : ℝ) := by rw [hR_s]; field_simp
          rw [hαR, show T / (β * (s : ℝ)) = (T / β) / (s : ℝ) by ring, ← sub_div, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < s)]
          have hfl : |(⌊T / β⌋₊ : ℝ) - T / β| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [Nat.floor_le (show 0 ≤ T / β by positivity), Nat.lt_floor_add_one (T / β)]
          calc |(⌊T / β⌋₊ : ℝ) - T / β| / (s : ℝ) ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_right hfl (by positivity)
            _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hs_pos)
        by_cases hj0 : j = 0
        · -- `j = 0`: compare `(K_j 0).card` with `L_j 0 * T`
          subst hj0
          simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), one_mul]
          by_cases hcond0 : α / β < R ∧ IsRough α t ∧ IsRough β s
          · -- `K_j 0 = {k ∈ [1, ⌊⌊T/β⌋₊ / s⌋] : IsRough α k}`!
            have hL0 : L_j 0 = (1 / (α * β * R)) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p) := by simp [L_j, hcond0]
            rw [hL0]
            set R0 : Finset (ZMod P_α) := Finset.univ.filter fun x : ZMod P_α => Nat.Coprime x.val P_α
            have hR0_card : (R0.card : ℝ) = (P_α : ℝ) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p) := card_coprime_primorial S_α hS_α_pr
            have hK0_eq : K_j 0 = (Icc (⌊A_j 0⌋ + 1) ⌊B_j 0⌋).filter (fun k : ℤ => (k : ZMod P_α) ∈ R0) := by
              ext k; simp only [K_j, mem_filter, mem_Icc, mul_zero, add_zero, R0, mem_univ, true_and]
              refine and_congr_right fun hk => ?_
              have hA0 : A_j 0 = 0 := by simp [A_j]
              have hk1 : 1 ≤ k := by rw [hA0, Int.floor_zero] at hk; omega
              have hk_pos : 1 ≤ k.toNat := by omega
              have hkt : (k * (t : ℤ)).toNat = k.toNat * t := by
                have hk0 : (0 : ℤ) ≤ k := by omega
                conv_lhs => rw [← Int.toNat_of_nonneg hk0]
                rw [← Int.natCast_mul, Int.toNat_natCast]
              have hks : (k * (s : ℤ)).toNat = k.toNat * s := by
                have hk0 : (0 : ℤ) ≤ k := by omega
                conv_lhs => rw [← Int.toNat_of_nonneg hk0]
                rw [← Int.natCast_mul, Int.toNat_natCast]
              rw [hkt, hks]
              have hcop_eq : (k : ZMod P_α).val.Coprime P_α ↔ k.toNat.Coprime P_α := by
                have hk_eq : (k : ZMod P_α) = (k.toNat : ZMod P_α) := by
                  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
                rw [hk_eq, ZMod.val_natCast]
                have hgcd : (k.toNat % P_α).gcd P_α = k.toNat.gcd P_α := by
                  rw [← Nat.gcd_rec, Nat.gcd_comm]
                simp only [Nat.Coprime, hgcd]
              rw [hcop_eq, ← isRough_iff_coprime_primorial (by linarith) hk_pos]
              constructor
              · intro ⟨h1, _⟩
                refine ⟨hk_pos, fun p hpp hpk => h1.2 p hpp (hpk.trans (dvd_mul_right _ _))⟩
              · intro hkR
                refine ⟨⟨by nlinarith, fun p hpp hpkt => ?_⟩, ⟨by nlinarith, fun p hpp hpks => ?_⟩⟩
                · rcases hpp.dvd_mul.mp hpkt with h | h
                  · exact hkR.2 p hpp h
                  · exact hcond0.2.1.2 p hpp h
                · rcases hpp.dvd_mul.mp hpks with h | h
                  · exact lt_trans hβα (hkR.2 p hpp h)
                  · exact hcond0.2.2.2 p hpp h
            have hper := card_periodic_Ioc_int hP_α_pos R0 hAB
            rw [← hK0_eq, hR0_card] at hper
            have hrew : ((B_j 0 - A_j 0) / P_α) * ((P_α : ℝ) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p)) =
                (B_j 0 - A_j 0) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p) := by field_simp
            rw [hrew] at hper
            have hprod_le1 : ∏ p ∈ S_α, (1 - (1 : ℝ) / p) ≤ 1 := prod_le_one
              (fun p hp => by linarith [one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hS_α_pr p hp).two_le : (2 : ℝ) ≤ p)])
              (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
            have hprod_nn : 0 ≤ ∏ p ∈ S_α, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
              linarith [one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hS_α_pr p hp).two_le : (2 : ℝ) ≤ p)]
            have h1 := abs_le.mp hper
            have h2 := abs_le.mp hBA_err
            have h3 : |((B_j 0 - A_j 0) - T / (α * β * R)) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p)| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hprod_nn]; nlinarith
            have h4 := abs_le.mp h3
            have hT_pos : 0 < T := by linarith
            rw [show (1 / T) * ((K_j 0).card : ℝ) - (1 / (α * β * R)) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p) =
                (((K_j 0).card : ℝ) - (T / (α * β * R)) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p)) / T by field_simp,
                abs_div, abs_of_pos hT_pos]
            refine div_le_div_of_nonneg_right ?_ hT_pos.le
            rw [abs_le]; constructor <;> linarith
          · -- `K_j 0 = ∅` and `L_j 0 = 0`!
            have hL0 : L_j 0 = 0 := by simp [L_j, hcond0]
            have hK0 : K_j 0 = ∅ := by
              ext k; simp only [K_j, mem_filter, mem_Icc, mul_zero, add_zero, notMem_empty, iff_false, not_and]
              intro hk h1 h2
              apply hcond0
              have hA0 : A_j 0 = 0 := by simp [A_j]
              have hk1 : 1 ≤ k := by rw [hA0, Int.floor_zero] at hk; omega
              have hkt : (k * (t : ℤ)).toNat = k.toNat * t := by
                have hk0 : (0 : ℤ) ≤ k := by omega
                conv_lhs => rw [← Int.toNat_of_nonneg hk0]
                rw [← Int.natCast_mul, Int.toNat_natCast]
              have hks : (k * (s : ℤ)).toNat = k.toNat * s := by
                have hk0 : (0 : ℤ) ≤ k := by omega
                conv_lhs => rw [← Int.toNat_of_nonneg hk0]
                rw [← Int.natCast_mul, Int.toNat_natCast]
              rw [hkt] at h1; rw [hks] at h2
              have hR_gt : α / β < R := by
                by_contra hle; push Not at hle
                have hdiag := no_diagonal_rough (by linarith) hβα hnotN hle h1 h2.1
                apply hdiag
                have hα_eq : α = β * ((s : ℝ) / (t : ℝ)) := by rw [← hq_eq]; field_simp
                rw [hα_eq]; push_cast; field_simp [show (t : ℝ) ≠ 0 by positivity]
              refine ⟨hR_gt, ⟨ht_pos, fun p hpp hpt => h1.2 p hpp (hpt.trans (dvd_mul_left _ _))⟩,
                ⟨hs_pos, fun p hpp hps => h2.2 p hpp (hps.trans (dvd_mul_left _ _))⟩⟩
            rw [hL0, hK0, card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
            positivity
        · -- `j ≠ 0`: compare `(K_j j).card` with `((T / (α * β * R)) * (Res j).card / P_α)`!
          have hLj : L_j j = (1 - (j.natAbs : ℝ) / R) * (1 / (α * β * R)) * ((Res j).card : ℝ) / (P_α : ℝ) := by
            simp [L_j, hj0]
          by_cases hj_lt : (j.natAbs : ℝ) < R
          · have hw_nn : 0 ≤ 1 - (j.natAbs : ℝ) / R := by
              have := (div_lt_one hR_pos).mpr hj_lt; linarith
            have hw_le1 : 1 - (j.natAbs : ℝ) / R ≤ 1 := by linarith [show (0 : ℝ) ≤ (j.natAbs : ℝ) / R by positivity]
            rw [max_eq_right hw_nn, hLj]
            -- Key check: for `k ∈ Icc (⌊A_j j⌋ + 1) ⌊B_j j⌋` with `|j| < R`:
            -- `n = k*s + u*j ≥ 1`, and `m = k*t + v*j ≥ 1` (since `n*β ≥ 2` and `|m*α - n*β| = |j|/R < 1`!).
            -- Therefore `IsRough α m ∧ IsRough β n ↔ (k : ZMod P_α) ∈ Res j`!
            have hKj_eq : K_j j = (Icc (⌊A_j j⌋ + 1) ⌊B_j j⌋).filter (fun k : ℤ => (k : ZMod P_α) ∈ Res j) := by
              ext k; simp only [K_j, mem_filter, mem_Icc, Res, mem_univ, true_and]
              refine and_congr_right fun hk => ?_
              have hk_gt : A_j j < (k : ℝ) := Int.floor_lt.mp (by omega)
              have hn_posZ : (0 : ℤ) < k * (s : ℤ) + u * j := by
                have h1 : (0 : ℝ) < (k : ℝ) * (s : ℝ) + (u : ℝ) * (j : ℝ) := by
                  simp only [A_j] at hk_gt
                  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < s)).mp hk_gt; linarith
                exact_mod_cast h1
              have hm_posZ : (0 : ℤ) < k * (t : ℤ) + v * j := by
                have hα_eq : α = β * ((s : ℝ) / (t : ℝ)) := by rw [← hq_eq]; field_simp
                have hdiff : ((k * (t : ℤ) + v * j : ℤ) : ℝ) * α - ((k * (s : ℤ) + u * j : ℤ) : ℝ) * β =
                    -((j : ℝ) / R) := by
                  rw [hR_t, hα_eq]; push_cast
                  have hbezR : (u : ℝ) * (t : ℝ) - (v : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hbez
                  field_simp [show (t : ℝ) ≠ 0 by positivity, hβ_pos.ne']
                  have hlin : ((k : ℝ) * (t : ℝ) + (v : ℝ) * (j : ℝ)) * (s : ℝ) -
                      (t : ℝ) * ((k : ℝ) * (s : ℝ) + (j : ℝ) * (u : ℝ)) =
                      -(j : ℝ) * ((u : ℝ) * (t : ℝ) - (v : ℝ) * (s : ℝ)) := by ring
                  rw [hlin, hbezR, mul_one]
                have hn1 : (1 : ℝ) ≤ ((k * (s : ℤ) + u * j : ℤ) : ℝ) := by exact_mod_cast hn_posZ
                have hjR : |(j : ℝ) / R| < 1 := by
                  rw [abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]
                  simpa [Int.cast_abs] using hj_lt
                have hm_posR : (0 : ℝ) < ((k * (t : ℤ) + v * j : ℤ) : ℝ) * α := by
                  have := (abs_lt.mp hjR).2; nlinarith
                have : (0 : ℝ) < ((k * (t : ℤ) + v * j : ℤ) : ℝ) := pos_of_mul_pos_left hm_posR hα_pos.le
                exact_mod_cast this
              set n := (k * (s : ℤ) + u * j).toNat
              set m := (k * (t : ℤ) + v * j).toNat
              have hn_cast : (n : ℤ) = k * (s : ℤ) + u * j := Int.toNat_of_nonneg (by omega)
              have hm_cast : (m : ℤ) = k * (t : ℤ) + v * j := Int.toNat_of_nonneg (by omega)
              have hval_mod : ∀ p ∈ S_α, (((k : ZMod P_α).val : ℕ) : ZMod p) = (k : ZMod p) := fun p hp => by
                have hp_dvd : p ∣ P_α := dvd_prod_of_mem _ hp
                have h1 := congrArg (ZMod.castHom hp_dvd (ZMod p)) (ZMod.natCast_zmod_val (k : ZMod P_α))
                rw [map_natCast, map_intCast] at h1
                exact h1
              have hdvd_n : ∀ p ∈ S_α, (¬ p ∣ n) ↔ (((k : ZMod P_α).val : ℕ) : ZMod p) * (s : ZMod p) + (u * j : ℤ) ≠ 0 := by
                intro p hp
                rw [hval_mod p hp, ne_eq, ← Int.cast_natCast s, ← Int.cast_mul, ← Int.cast_add, ← hn_cast, Int.cast_natCast,
                    ZMod.natCast_eq_zero_iff]
              have hdvd_m : ∀ p ∈ S_α, (¬ p ∣ m) ↔ (((k : ZMod P_α).val : ℕ) : ZMod p) * (t : ZMod p) + (v * j : ℤ) ≠ 0 := by
                intro p hp
                rw [hval_mod p hp, ne_eq, ← Int.cast_natCast t, ← Int.cast_mul, ← Int.cast_add, ← hm_cast, Int.cast_natCast,
                    ZMod.natCast_eq_zero_iff]
              constructor
              · intro ⟨hmR, hnR⟩ p hp
                simp only [cond_p]
                split_ifs with hpβ
                · refine ⟨(hdvd_n p hp).mp fun h => ?_, (hdvd_m p hp).mp fun h => ?_⟩
                  · have hle : (p : ℝ) ≤ β := (Nat.cast_le.mpr (mem_primesLE.mp hpβ).1).trans (Nat.floor_le (by linarith))
                    linarith [hnR.2 p (hS_α_pr p hp) h]
                  · have hle : (p : ℝ) ≤ α := (Nat.cast_le.mpr (mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))
                    linarith [hmR.2 p (hS_α_pr p hp) h]
                · refine (hdvd_m p hp).mp fun h => ?_
                  have hle : (p : ℝ) ≤ α := (Nat.cast_le.mpr (mem_primesLE.mp hp).1).trans (Nat.floor_le (by linarith))
                  linarith [hmR.2 p (hS_α_pr p hp) h]
              · intro hall
                refine ⟨⟨by omega, fun p hpp hpm => ?_⟩, ⟨by omega, fun p hpp hpn => ?_⟩⟩
                · by_contra hle; push Not at hle
                  have hpα : p ∈ S_α := mem_primesLE.mpr ⟨Nat.le_floor hle, hpp⟩
                  have hcond := hall p hpα
                  simp only [cond_p] at hcond
                  split_ifs at hcond
                  · exact ((hdvd_m p hpα).mpr hcond.2) hpm
                  · exact ((hdvd_m p hpα).mpr hcond) hpm
                · by_contra hle; push Not at hle
                  have hpβ : p ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hle, hpp⟩
                  have hpα : p ∈ S_α := hS_β_sub hpβ
                  have hcond := hall p hpα
                  simp only [cond_p, if_pos hpβ] at hcond
                  exact ((hdvd_n p hpα).mpr hcond.1) hpn
            have hper := card_periodic_Ioc_int hP_α_pos (Res j) hAB
            rw [← hKj_eq] at hper
            have hRes_le : ((Res j).card : ℝ) / P_α ≤ 1 := by
              rw [div_le_one (by positivity)]
              have : (Res j).card ≤ Fintype.card (ZMod P_α) := Finset.card_le_univ _
              rw [ZMod.card P_α] at this; exact_mod_cast this
            have h1 := abs_le.mp hper
            have hRes_nn : 0 ≤ ((Res j).card : ℝ) / P_α := by positivity
            have h2 : |((B_j j - A_j j) - T / (α * β * R)) * (((Res j).card : ℝ) / P_α)| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg hRes_nn]
              have := abs_le.mp hBA_err
              nlinarith [abs_nonneg ((B_j j - A_j j) - T / (α * β * R))]
            have h3 := abs_le.mp h2
            have hK_err : |((K_j j).card : ℝ) - (T / (α * β * R)) * (((Res j).card : ℝ) / P_α)| ≤ (P_α : ℝ) + 3 := by
              have hrew1 : ((B_j j - A_j j) / P_α) * ((Res j).card : ℝ) = (B_j j - A_j j) * (((Res j).card : ℝ) / P_α) := by ring
              rw [hrew1] at h1
              rw [abs_le]; constructor <;> linarith
            have hT_pos : 0 < T := by linarith
            have hrew : (1 / T) * ((1 - (j.natAbs : ℝ) / R) * ((K_j j).card : ℝ)) -
                (1 - (j.natAbs : ℝ) / R) * (1 / (α * β * R)) * ((Res j).card : ℝ) / (P_α : ℝ) =
                (1 - (j.natAbs : ℝ) / R) * (((K_j j).card : ℝ) - (T / (α * β * R)) * (((Res j).card : ℝ) / P_α)) / T := by
              field_simp
            rw [hrew, abs_div, abs_mul, abs_of_pos hT_pos, abs_of_nonneg hw_nn]
            refine div_le_div_of_nonneg_right ?_ hT_pos.le
            calc (1 - (j.natAbs : ℝ) / R) * |((K_j j).card : ℝ) - (T / (α * β * R)) * (((Res j).card : ℝ) / P_α)|
                ≤ 1 * ((P_α : ℝ) + 3) := mul_le_mul hw_le1 hK_err (abs_nonneg _) (by norm_num)
              _ ≤ (P_α : ℝ) + 4 := by linarith
          · -- `|j| = R` (impossible unless `R ∈ ℕ`, in which case `1 - |j|/R = 0`, so BOTH sides are `0`!)
            push Not at hj_lt
            have hjeq_R : (j.natAbs : ℝ) = R := by
              have hle : j.natAbs ≤ ⌊R⌋₊ := by rw [mem_Icc] at hj; omega
              have hleR : (j.natAbs : ℝ) ≤ R := (Nat.cast_le.mpr hle).trans (Nat.floor_le hR_pos.le)
              linarith
            rw [hLj, hjeq_R, div_self hR_pos.ne', sub_self, max_self]
            simp; positivity
      -- Combine `hPT`, `hdouble_eq`, `hterm_err`!
      rw [hdouble_eq] at hPT
      have hsum_err : |(1 / T) * (∑ j ∈ J_set, max 0 (1 - (j.natAbs : ℝ) / R) * ((K_j j).card : ℝ)) - L| ≤
          (J_set.card : ℝ) * ((P_α : ℝ) + 4) / T := by
        simp only [L, mul_sum, ← sum_sub_distrib]
        calc |∑ j ∈ J_set, ((1 / T) * (max 0 (1 - (j.natAbs : ℝ) / R) * ((K_j j).card : ℝ)) - L_j j)|
            ≤ ∑ j ∈ J_set, |(1 / T) * (max 0 (1 - (j.natAbs : ℝ) / R) * ((K_j j).card : ℝ)) - L_j j| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ J_set, ((P_α : ℝ) + 4) / T := sum_le_sum hterm_err
          _ = (J_set.card : ℝ) * ((P_α : ℝ) + 4) / T := by simp [sum_const, nsmul_eq_mul, mul_div_assoc]
      have h1 := abs_le.mp hPT
      have h2 := abs_le.mp hsum_err
      simp only [C_err, add_div]
      rw [abs_le]; constructor <;> linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max (2 * β * (s : ℝ)) (C_err / ε + 1), fun T hT => ?_⟩
    rw [Real.dist_eq]
    have hT1 : 2 * β * (s : ℝ) ≤ T := (le_max_left _ _).trans hT
    have hT_big : C_err / ε < T := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hT)
    have hT_pos : 0 < T := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos
      nlinarith
    calc |PT T (NSet α ∩ NSet β) - L| ≤ C_err / T := hbound T hT1
      _ < ε := by rw [div_lt_iff₀ hT_pos]; rw [div_lt_iff₀ hε] at hT_big; linarith
  -- Step 2: Evaluate `L / (kappa α * kappa β)` using `card_crt_primorial` + `card_zmod_both_ne_zero` + `card_zmod_right_ne_zero`!
  refine ⟨L, hTendsto, s, t, hs_pos, ht_pos, hcop, hq_eq, ?_⟩
  intro R' Q₁ Q₂ C_prod S_sum
  have hR' : R' = R := rfl
  rw [hR']
  have hκ_pos : 0 < kappa α * kappa β := mul_pos (kappa_pos (by linarith)) (kappa_pos (by linarith))
  -- Split `L = L_j 0 + ∑_{j ∈ J_set.erase 0} L_j j`
  have h0_mem : (0 : ℤ) ∈ J_set := mem_Icc.mpr ⟨by omega, by omega⟩
  have hL_split : L = (∑ j ∈ J_set.erase 0, L_j j) + L_j 0 := by
    rw [add_comm, add_sum_erase J_set L_j h0_mem]
  rw [hL_split, add_div]
  refine add_le_add ?_ ?_
  · -- Non-zero `j` sum!
    -- Pair `+j` and `-j` for `j ∈ Icc 1 ⌊R⌋₊`:
    have hRes_eval : ∀ j : ℤ, j ≠ 0 →
        ((Res j).card : ℝ) / (P_α : ℝ) ≤
          if j.natAbs.Coprime (Q₁ * Q₂) ∧ 2 ∣ j.natAbs * Q₁ then
            (1 / 2) *
              (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p)) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j.natAbs), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))
          else 0 := by
      intro j hj0
      have hcrt := card_crt_primorial S_α hS_α_pr (cond_p j)
      have hRes_eq : ((Res j).card : ℝ) / (P_α : ℝ) =
          ∏ p ∈ S_α, (zmodCard p (cond_p j p) : ℝ) / (p : ℝ) := by
        have hcard_eq : (Res j).card = ∏ p ∈ S_α, zmodCard p (cond_p j p) := by
          rw [← hcrt]; dsimp only [Res]; convert (zmodCard_eq_univ_card _).symm
        rw [hcard_eq, show P_α = ∏ p ∈ S_α, p from rfl, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
      rw [hRes_eq]
      have hQ₁_dvd : ∀ p ∈ S_β, p ∣ Q₁ ↔ p ∣ s * t := fun p hp => by
        have hpp := hS_β_pr p hp
        constructor
        · intro hdvd
          obtain ⟨q, hq, hqp⟩ := (hpp.prime.dvd_finsetProd_iff (g := id)).mp hdvd
          have hq_pr := hS_β_pr q (mem_filter.mp hq).1
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_pr).mp hqp
          exact heq ▸ (mem_filter.mp hq).2
        · intro hdvd; exact dvd_prod_of_mem _ (mem_filter.mpr ⟨hp, hdvd⟩)
      have hQ₂_dvd : ∀ p ∈ S_α \ S_β, p ∣ Q₂ ↔ p ∣ t := fun p hp => by
        have hpp := hS_α_pr p (Finset.mem_sdiff.mp hp).1
        constructor
        · intro hdvd
          obtain ⟨q, hq, hqp⟩ := (hpp.prime.dvd_finsetProd_iff (g := id)).mp hdvd
          have hq_pr := hS_α_pr q (Finset.mem_sdiff.mp (mem_filter.mp hq).1).1
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_pr).mp hqp
          exact heq ▸ (mem_filter.mp hq).2
        · intro hdvd; exact dvd_prod_of_mem _ (mem_filter.mpr ⟨hp, hdvd⟩)
      have h2_mem_β : 2 ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩
      by_cases hgood : j.natAbs.Coprime (Q₁ * Q₂) ∧ 2 ∣ j.natAbs * Q₁
      · rw [if_pos hgood]
        -- Split `∏_{p ∈ S_α}` into `p = 2`, `p ∈ S_β, p > 2`, and `p ∈ S_α \ S_β`!
        have hsplit1 : ∏ p ∈ S_α, (zmodCard p (cond_p j p) : ℝ) / (p : ℝ) =
            (∏ p ∈ S_β, (zmodCard p (cond_p j p) : ℝ) / (p : ℝ)) *
            (∏ p ∈ S_α \ S_β, (zmodCard p (cond_p j p) : ℝ) / (p : ℝ)) := by
          rw [← prod_sdiff hS_β_sub, mul_comm]
        rw [hsplit1]
        have h2_eq : (zmodCard 2 (cond_p j 2) : ℝ) / (2 : ℝ) = 1 / 2 := by
          rw [zmodCard_eq_univ_card]
          have hno1 : ¬ (2 ∣ j.natAbs ∧ (2 ∣ s ∨ 2 ∣ t)) := by
            rintro ⟨h2j, h2st⟩
            have h2Q₁ : 2 ∣ Q₁ := (hQ₁_dvd 2 h2_mem_β).mpr (by rcases h2st with h | h; exact h.trans (dvd_mul_right _ _); exact h.trans (dvd_mul_left _ _))
            exact Nat.prime_two.not_dvd_one (Nat.dvd_gcd h2j (h2Q₁.trans (dvd_mul_right _ _)) |>.trans (by rw [hgood.1.gcd_eq_one]))
          have h2_or : 2 ∣ j.natAbs ∨ 2 ∣ s ∨ 2 ∣ t := by
            rcases Nat.prime_two.dvd_mul.mp hgood.2 with h2j | h2Q₁
            · exact Or.inl h2j
            · rcases Nat.prime_two.dvd_mul.mp ((hQ₁_dvd 2 h2_mem_β).mp h2Q₁) with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
          have hc := (card_zmod_both_ne_zero Nat.prime_two (j := j) hbez).2.2
            (by simpa using hno1) (fun _ => by simpa using h2_or)
          simp only [Int.cast_natCast] at hc
          simp only [cond_p, if_pos h2_mem_β]
          rw [hc, if_pos (by simpa using h2_or)]; norm_num
        have hSβ_split : S_β = insert 2 (S_β.filter (fun p => 2 < p)) := by
          ext p; simp only [mem_insert, mem_filter]
          constructor
          · intro hp
            have hp2 := (hS_β_pr p hp).two_le
            rcases eq_or_lt_of_le hp2 with rfl | hgt
            · exact Or.inl rfl
            · exact Or.inr ⟨hp, hgt⟩
          · rintro (rfl | ⟨hp, _⟩); exact h2_mem_β; exact hp
        have h2_not_gt : 2 ∉ S_β.filter (fun p => 2 < p) := by simp
        have hβ_prod : ∏ p ∈ S_β, (zmodCard p (cond_p j p) : ℝ) / (p : ℝ) =
            (1 / 2) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j.natAbs), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
          conv_lhs => rw [hSβ_split, prod_insert h2_not_gt, Nat.cast_ofNat, h2_eq]
          -- For every `p ∈ S_β` with `p > 2`, `¬ (p ∣ j ∧ p ∣ s*t)` since `gcd(j, Q₁) = 1`!
          have hterm : ∀ p ∈ S_β.filter (fun p => 2 < p),
              (zmodCard p (cond_p j p) : ℝ) / (p : ℝ) =
              (1 - (2 : ℝ) / p) *
                (if p ∣ j.natAbs then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) *
                (if p ∣ s * t then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
            intro p hp
            have hpβ := (mem_filter.mp hp).1
            have hp2 : 2 < p := (mem_filter.mp hp).2
            have hpp := hS_β_pr p hpβ
            have : NeZero p := ⟨hpp.ne_zero⟩
            rw [zmodCard_eq_univ_card]
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
            have hno1 : ¬ (p ∣ j.natAbs ∧ (p ∣ s ∨ p ∣ t)) := by
              rintro ⟨hpj, hpst⟩
              have hpQ₁ : p ∣ Q₁ := (hQ₁_dvd p hpβ).mpr (by rcases hpst with h | h; exact h.trans (dvd_mul_right _ _); exact h.trans (dvd_mul_left _ _))
              exact hpp.not_dvd_one (Nat.dvd_gcd hpj (hpQ₁.trans (dvd_mul_right _ _)) |>.trans (by rw [hgood.1.gcd_eq_one]))
            have hc := (card_zmod_both_ne_zero hpp (j := j) hbez).2.2
              (by simpa using hno1) (fun h => by omega)
            simp only [Int.cast_natCast] at hc
            simp only [cond_p, if_pos hpβ]
            rw [hc]
            by_cases hpj : p ∣ j.natAbs
            · have hpst : ¬ p ∣ s * t := fun h => by
                rcases hpp.dvd_mul.mp h with h1 | h2
                · exact hno1 ⟨hpj, Or.inl h1⟩
                · exact hno1 ⟨hpj, Or.inr h2⟩
              rw [if_pos (Or.inl hpj), if_pos hpj, if_neg hpst, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
              field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
            · by_cases hpst : p ∣ s * t
              · have hst_or : p ∣ s ∨ p ∣ t := hpp.dvd_mul.mp hpst
                rw [if_pos (by simpa [hpj] using hst_or), if_neg hpj, if_pos hpst,
                    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
                field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
              · have hnot_or : ¬ (p ∣ j.natAbs ∨ p ∣ (s : ℤ).natAbs ∨ p ∣ (t : ℤ).natAbs) := by
                  simp only [Int.natAbs_natCast, not_or]
                  exact ⟨hpj, fun h => hpst (h.trans (dvd_mul_right _ _)), fun h => hpst (h.trans (dvd_mul_left _ _))⟩
                rw [if_neg hnot_or, if_neg hpj, if_neg hpst, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
                field_simp [show (p : ℝ) ≠ 0 by linarith]
          rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib]
          have hfilt_j : ∏ p ∈ S_β.filter (fun p => 2 < p), (if p ∣ j.natAbs then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
              ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j.natAbs), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
            rw [← prod_filter, filter_filter]
          have hfilt_st : ∏ p ∈ S_β.filter (fun p => 2 < p), (if p ∣ s * t then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
              ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
            rw [← prod_filter, filter_filter]
          rw [hfilt_j, hfilt_st]; ring
        have hαβ_prod : ∏ p ∈ S_α \ S_β, (zmodCard p (cond_p j p) : ℝ) / (p : ℝ) =
            (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) := by
          have hterm : ∀ p ∈ S_α \ S_β,
              (zmodCard p (cond_p j p) : ℝ) / (p : ℝ) =
              (1 - (1 : ℝ) / p) * (if p ∣ t then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
            intro p hp
            have hpα := (Finset.mem_sdiff.mp hp).1
            have hpβ := (Finset.mem_sdiff.mp hp).2
            have hpp := hS_α_pr p hpα
            have : NeZero p := ⟨hpp.ne_zero⟩
            rw [zmodCard_eq_univ_card]
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
            have hno : ¬ (p ∣ j.natAbs ∧ p ∣ t) := by
              rintro ⟨hpj, hpt⟩
              have hpQ₂ : p ∣ Q₂ := (hQ₂_dvd p hp).mpr hpt
              exact hpp.not_dvd_one (Nat.dvd_gcd hpj (hpQ₂.trans (dvd_mul_left _ _)) |>.trans (by rw [hgood.1.gcd_eq_one]))
            have hc := (card_zmod_right_ne_zero hpp (j := j) hbez).2 (by simpa using hno)
            simp only [Int.cast_natCast] at hc
            simp only [cond_p, if_neg hpβ]
            rw [hc]
            by_cases hpt : p ∣ t
            · rw [if_pos (by simpa using hpt), if_pos hpt]
              field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
            · rw [if_neg (by simpa using hpt), if_neg hpt, Nat.cast_sub hpp.one_le, Nat.cast_one]
              field_simp [show (p : ℝ) ≠ 0 by linarith]
          rw [prod_congr rfl hterm, prod_mul_distrib, ← prod_filter]
        rw [hβ_prod, hαβ_prod]; ring_nf; exact le_rfl
      · -- `¬ hgood`: some prime factor `p ∈ S_α` gives `0` admissible residues, so product is `0`!
        rw [if_neg hgood]
        have hzero : ∃ p ∈ S_α, zmodCard p (cond_p j p) = 0 := by
          by_cases hcop_Q : j.natAbs.Coprime (Q₁ * Q₂)
          · -- Then `¬ 2 ∣ j.natAbs * Q₁`, so `p = 2` gives 0!
            have h2not : ¬ 2 ∣ j.natAbs * Q₁ := fun h => hgood ⟨hcop_Q, h⟩
            have h2not_j : ¬ 2 ∣ j.natAbs := fun h => h2not (h.trans (dvd_mul_right _ _))
            have h2not_Q₁ : ¬ 2 ∣ Q₁ := fun h => h2not (h.trans (dvd_mul_left _ _))
            have h2not_st : ¬ 2 ∣ s * t := fun h => h2not_Q₁ ((hQ₁_dvd 2 h2_mem_β).mpr h)
            refine ⟨2, hS_β_sub h2_mem_β, ?_⟩
            rw [zmodCard_eq_univ_card]
            simp only [cond_p, if_pos h2_mem_β]
            have hc := (card_zmod_both_ne_zero Nat.prime_two (j := j) hbez).2.1 rfl (by
              simp only [Int.natAbs_natCast, not_or]
              exact ⟨h2not_j, fun h => h2not_st (h.trans (dvd_mul_right _ _)), fun h => h2not_st (h.trans (dvd_mul_left _ _))⟩)
            simpa only [Int.cast_natCast] using hc
          · -- Some prime `p` divides `gcd(j.natAbs, Q₁ * Q₂)`!
            have hne1 : Nat.gcd j.natAbs (Q₁ * Q₂) ≠ 1 := hcop_Q
            obtain ⟨p, hpp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
            have : NeZero p := ⟨hpp.ne_zero⟩
            have hpj : p ∣ j.natAbs := hpgcd.trans (Nat.gcd_dvd_left _ _)
            have hpQ : p ∣ Q₁ * Q₂ := hpgcd.trans (Nat.gcd_dvd_right _ _)
            rcases hpp.dvd_mul.mp hpQ with hpQ₁ | hpQ₂
            · obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff (g := id)).mp hpQ₁
              have hqβ := (mem_filter.mp hq).1
              have hqst := (mem_filter.mp hq).2
              have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hS_β_pr q hqβ)).mp hpq
              subst heq
              refine ⟨p, hS_β_sub hqβ, ?_⟩
              rw [zmodCard_eq_univ_card]
              simp only [cond_p, if_pos hqβ]
              have hc := (card_zmod_both_ne_zero hpp (j := j) hbez).1 ⟨hpj, by simpa using hpp.dvd_mul.mp hqst⟩
              simpa only [Int.cast_natCast] using hc
            · obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff (g := id)).mp hpQ₂
              have hq_sd := (mem_filter.mp hq).1
              have hqt := (mem_filter.mp hq).2
              have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hS_α_pr q (Finset.mem_sdiff.mp hq_sd).1)).mp hpq
              subst heq
              refine ⟨p, (Finset.mem_sdiff.mp hq_sd).1, ?_⟩
              rw [zmodCard_eq_univ_card]
              simp only [cond_p, if_neg (Finset.mem_sdiff.mp hq_sd).2]
              have hc := (card_zmod_right_ne_zero hpp (j := j) hbez).1 ⟨hpj, by simpa using hqt⟩
              simpa only [Int.cast_natCast] using hc
        obtain ⟨p, hp, hpc⟩ := hzero
        rw [prod_eq_zero hp (by rw [hpc, Nat.cast_zero, zero_div])]
    -- Relate `kappa α * kappa β` to `(1 / (4 * α * β)) * (∏_{3 ≤ p ≤ β} (1 - 1/p)^2) * (∏_{β < p ≤ α} (1 - 1/p))`!
    have hκ_eq : kappa α * kappa β =
        (1 / (4 * α * β)) *
        (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) ^ 2) *
        (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) := by
      have h2_mem_β : 2 ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩
      have hSβ_split : S_β = insert 2 (S_β.filter (fun p => 2 < p)) := by
        ext p; simp only [mem_insert, mem_filter]
        constructor
        · intro hp
          rcases eq_or_lt_of_le (hS_β_pr p hp).two_le with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨hp, hgt⟩
        · rintro (rfl | ⟨hp, _⟩); exact h2_mem_β; exact hp
      have h2_not_gt : 2 ∉ S_β.filter (fun p => 2 < p) := by simp
      simp only [kappa]
      have hα_split : ∏ p ∈ S_α, (1 - (1 : ℝ) / p) =
          (∏ p ∈ S_β, (1 - (1 : ℝ) / p)) * (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) := by
        rw [← prod_sdiff hS_β_sub, mul_comm]
      have hβ_2 : ∏ p ∈ S_β, (1 - (1 : ℝ) / p) = (1 / 2) * ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) := by
        conv_lhs => rw [hSβ_split, prod_insert h2_not_gt]
        norm_num
      rw [hα_split, hβ_2]
      have hsq : (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
          (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) =
          ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) ^ 2 := by
        rw [← prod_mul_distrib]; refine prod_congr rfl fun _ _ => (sq _).symm
      calc (1 / α) * (((1 / 2) * ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
              ∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) *
            ((1 / β) * ((1 / 2) * ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)))
          = (1 / (4 * α * β)) *
            ((∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p))) *
            (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) := by ring
        _ = _ := by rw [hsq]
    -- Sum `L_j j / (kappa α * kappa β)` over `j ∈ J_set.erase 0` by pairing `j` and `-j`!
    have hpair : ∑ j ∈ J_set.erase 0, L_j j =
        ∑ m ∈ Icc 1 ⌊R⌋₊, (L_j (m : ℤ) + L_j (-(m : ℤ))) := by
      have hdisj : Disjoint ((Icc 1 ⌊R⌋₊).image (fun m : ℕ => (m : ℤ)))
          ((Icc 1 ⌊R⌋₊).image (fun m : ℕ => -(m : ℤ))) := by
        refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
        obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
        obtain ⟨b, hb, heq⟩ := mem_image.mp h2
        rw [mem_Icc] at ha hb; omega
      have hunion : J_set.erase 0 =
          ((Icc 1 ⌊R⌋₊).image (fun m : ℕ => (m : ℤ))) ∪ ((Icc 1 ⌊R⌋₊).image (fun m : ℕ => -(m : ℤ))) := by
        ext z; simp only [mem_erase, J_set, mem_Icc, mem_union, mem_image]
        constructor
        · rintro ⟨hz0, hlo, hhi⟩
          by_cases hpos : 0 < z
          · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨m, ⟨h1, h2⟩, rfl⟩ | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hunion, sum_union hdisj,
          sum_image (fun a _ b _ h => by omega),
          sum_image (fun a _ b _ h => by omega),
          ← sum_add_distrib]
    rw [hpair, sum_div]
    -- Bound each `(L_j m + L_j (-m)) / (kappa α * kappa β)`!
    have hterm_m : ∀ m ∈ Icc 1 ⌊R⌋₊,
        (L_j (m : ℤ) + L_j (-(m : ℤ))) / (kappa α * kappa β) ≤
        if m.Coprime (Q₁ * Q₂) ∧ 2 ∣ m * Q₁ then
          (2 * C_prod / R) *
            (2 * (1 - (m : ℝ) / R) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ m), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))
        else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hm_le : (m : ℝ) ≤ R := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le hR_pos.le)
      have hw_nn : 0 ≤ 1 - (m : ℝ) / R := by have := (div_le_one hR_pos).mpr hm_le; linarith
      have h1 := hRes_eval (m : ℤ) (by omega)
      have h2 := hRes_eval (-(m : ℤ)) (by omega)
      simp only [Int.natAbs_natCast, Int.natAbs_neg] at h1 h2
      have hL1 : L_j (m : ℤ) = (1 - (m : ℝ) / R) * (1 / (α * β * R)) * (((Res (m : ℤ)).card : ℝ) / (P_α : ℝ)) := by
        simp only [L_j, if_neg (show (m : ℤ) ≠ 0 by omega), Int.natAbs_natCast]; ring
      have hL2 : L_j (-(m : ℤ)) = (1 - (m : ℝ) / R) * (1 / (α * β * R)) * (((Res (-(m : ℤ))).card : ℝ) / (P_α : ℝ)) := by
        simp only [L_j, if_neg (show -(m : ℤ) ≠ 0 by omega), Int.natAbs_neg, Int.natAbs_natCast]; ring
      rw [hL1, hL2]
      by_cases hgood : m.Coprime (Q₁ * Q₂) ∧ 2 ∣ m * Q₁
      · rw [if_pos hgood] at h1 h2 ⊢
        have hprod_div : ((1 / 2) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p)) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p))) /
            ((1 / (4 * α * β)) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) ^ 2) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p))) =
            2 * α * β * C_prod := by
          have hne1 : ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) ^ 2 ≠ 0 :=
            (prod_pos fun p hp => sq_pos_of_pos (by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_β_pr p (mem_filter.mp hp).1).two_le
              linarith [one_div_le_one_div_of_le (by norm_num) hp2])).ne'
          have hne2 : ∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p) ≠ 0 :=
            (prod_pos fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_α_pr p (Finset.mem_sdiff.mp hp).1).two_le
              linarith [one_div_le_one_div_of_le (by norm_num) hp2]).ne'
          simp only [C_prod, prod_div_distrib]
          field_simp [hne1, hne2, hα_pos.ne', hβ_pos.ne']; ring
        have hsum_le : (1 - (m : ℝ) / R) * (1 / (α * β * R)) * (((Res (m : ℤ)).card : ℝ) / (P_α : ℝ)) +
            (1 - (m : ℝ) / R) * (1 / (α * β * R)) * (((Res (-(m : ℤ))).card : ℝ) / (P_α : ℝ)) ≤
            2 * (1 - (m : ℝ) / R) * (1 / (α * β * R)) *
            ((1 / 2) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p)) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ m), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by
          have hc_nn : 0 ≤ (1 - (m : ℝ) / R) * (1 / (α * β * R)) := by positivity
          have ha := mul_le_mul_of_nonneg_left h1 hc_nn
          have hb := mul_le_mul_of_nonneg_left h2 hc_nn
          linarith
        refine (div_le_div_of_nonneg_right hsum_le hκ_pos.le).trans_eq ?_
        rw [hκ_eq]
        have hrew : (2 * (1 - (m : ℝ) / R) * (1 / (α * β * R)) *
              ((1 / 2) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p)) *
                (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)) *
                (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ m), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
                (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
                (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)))) /
            ((1 / (4 * α * β)) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) ^ 2) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p))) =
            2 * (1 - (m : ℝ) / R) * (1 / (α * β * R)) *
            (((1 / 2) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p)) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p))) /
            ((1 / (4 * α * β)) * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) ^ 2) *
              (∏ p ∈ S_α \ S_β, (1 - (1 : ℝ) / p)))) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ m), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) := by ring
        rw [hrew, hprod_div]
        field_simp [hα_pos.ne', hβ_pos.ne', hR_pos.ne']
      · rw [if_neg hgood] at h1 h2 ⊢
        have hc_nn : 0 ≤ (1 - (m : ℝ) / R) * (1 / (α * β * R)) := by positivity
        have ha : (1 - (m : ℝ) / R) * (1 / (α * β * R)) * (((Res (m : ℤ)).card : ℝ) / (P_α : ℝ)) ≤ 0 := by nlinarith
        have hb : (1 - (m : ℝ) / R) * (1 / (α * β * R)) * (((Res (-(m : ℤ))).card : ℝ) / (P_α : ℝ)) ≤ 0 := by nlinarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hκ_pos.le
    calc ∑ m ∈ Icc 1 ⌊R⌋₊, (L_j (m : ℤ) + L_j (-(m : ℤ))) / (kappa α * kappa β)
        ≤ ∑ m ∈ Icc 1 ⌊R⌋₊, (if m.Coprime (Q₁ * Q₂) ∧ 2 ∣ m * Q₁ then
            (2 * C_prod / R) *
              (2 * (1 - (m : ℝ) / R) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ m), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
              (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))
          else 0) := sum_le_sum hterm_m
      _ = (2 * C_prod * S_sum / R) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) := by
          rw [← sum_filter]
          simp only [S_sum, hR', mul_sum, sum_div, sum_mul]
          refine sum_congr rfl fun m _ => by ring
  · -- `j = 0` term!
    by_cases hcond0 : α / β < R ∧ IsRough α t ∧ IsRough β s
    · have hL0 : L_j 0 = (1 / (α * β * R)) * ∏ p ∈ S_α, (1 - (1 : ℝ) / p) := by simp [L_j, hcond0]
      rw [hL0, if_pos hcond0.1]
      have hκ_eq : L_j 0 / (kappa α * kappa β) = (1 / R) * (∏ p ∈ S_β, (1 - (1 : ℝ) / p))⁻¹ := by
        rw [hL0]; simp only [kappa]
        have h1 : ∏ p ∈ S_α, (1 - (1 : ℝ) / p) ≠ 0 := (prod_pos fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_α_pr p hp).two_le
          linarith [one_div_le_one_div_of_le (by norm_num) hp2]).ne'
        have h2 : ∏ p ∈ S_β, (1 - (1 : ℝ) / p) ≠ 0 := (prod_pos fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_β_pr p hp).two_le
          linarith [one_div_le_one_div_of_le (by norm_num) hp2]).ne'
        simp only [S_α, S_β] at h1 h2 ⊢
        field_simp [hα_pos.ne', hβ_pos.ne', hR_pos.ne', h1, h2]
      rw [← hL0, hκ_eq]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_β_pr p hp).two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2]))
      exact one_div_le_one_div_of_le (div_pos hα_pos hβ_pos) hcond0.1.le
    · have hL0 : L_j 0 = 0 := by simp [L_j, hcond0]
      rw [hL0, zero_div]
      split_ifs
      · refine mul_nonneg (by positivity) (inv_nonneg.mpr (prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_β_pr p hp).two_le
          linarith [one_div_le_one_div_of_le (by norm_num) hp2]))
      · rfl

/-! ### Part 5: Lemmas 2.9 & 2.11 (`overlap_rational_large_R` and `overlap_rational_typical`) -/

/-- Helper: `∏_{3 ≤ p ≤ β} (1 - 2/p) / (1 - 1/p)^2 ≤ 1`. -/
lemma prod_C_le_one (N : ℕ) :
    ∏ p ∈ (primesLE N).filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2 ≤ 1 := by
  refine prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    have h1 : (2 : ℝ) / p ≤ 2 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact div_nonneg (by linarith) (sq_nonneg _)
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    have hpos : 0 < (1 - (1 : ℝ) / p) ^ 2 := sq_pos_of_pos (by linarith [one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ p)])
    rw [div_le_one hpos]
    have hsq : (1 - (1 : ℝ) / p) ^ 2 = 1 - 2 / p + (1 / p) ^ 2 := by ring
    linarith [sq_nonneg ((1 : ℝ) / p)]

/-- Helper: `∏_{p ∈ primesLE N} (1 - 1/p)⁻¹ ≤ C * log(2 * β)` for `β ≥ 2`. -/
lemma inv_prod_one_sub_le :
    ∃ C > 0, ∀ β : ℝ, 2 ≤ β →
      (∏ p ∈ primesLE ⌊β⌋₊, (1 - (1 : ℝ) / p))⁻¹ ≤ C * Real.log (2 * β) := by
  obtain ⟨c₃, C₃, hc₃, _, hM3⟩ := mertens_prod_one_sub_inv_p
  refine ⟨1 / c₃, by positivity, fun β hβ => ?_⟩
  have h1 := (hM3 β hβ).1
  have hlβ : 0 < Real.log β := Real.log_pos (by linarith)
  have hprod_pos : 0 < ∏ p ∈ primesLE ⌊β⌋₊, (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    linarith [one_div_le_one_div_of_le (by norm_num) hp2]
  have hinv : (∏ p ∈ primesLE ⌊β⌋₊, (1 - (1 : ℝ) / p))⁻¹ ≤ (c₃ / Real.log β)⁻¹ :=
    inv_anti₀ (div_pos hc₃ hlβ) h1
  rw [inv_div] at hinv
  have hle : Real.log β ≤ Real.log (2 * β) := Real.log_le_log (by linarith) (by linarith)
  calc (∏ p ∈ primesLE ⌊β⌋₊, (1 - (1 : ℝ) / p))⁻¹ ≤ Real.log β / c₃ := hinv
    _ = (1 / c₃) * Real.log β := by ring
    _ ≤ (1 / c₃) * Real.log (2 * β) := mul_le_mul_of_nonneg_left hle (by positivity)

/-- Helper: `3^{ω(n)} ≤ 3^{K} * n^{1/m}` whenever `3^m ≤ K`! -/
lemma three_pow_omega_le {n m K : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hK : 3 ^ m ≤ K) :
    (3 : ℝ) ^ n.primeFactors.card ≤ (3 : ℝ) ^ K * (n : ℝ) ^ (1 / (m : ℝ)) := by
  set S_lo := n.primeFactors.filter (fun p => p ≤ K)
  set S_hi := n.primeFactors.filter (fun p => ¬ p ≤ K)
  have hcard : n.primeFactors.card = S_lo.card + S_hi.card := (card_filter_add_card_filter_not _).symm
  rw [hcard, pow_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine pow_le_pow_right₀ (by norm_num) ?_
    have hsub : S_lo ⊆ Icc 1 K := fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos, (mem_filter.mp hp).2⟩
    exact (card_le_card hsub).trans (by simp [Nat.card_Icc])
  · have hprod_hi : (3 : ℝ) ^ S_hi.card ≤ ∏ p ∈ S_hi, (p : ℝ) ^ (1 / (m : ℝ)) := by
      rw [← prod_const]
      refine prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
      have hgt : K < p := Nat.lt_of_not_le (mem_filter.mp hp).2
      have h3m : (3 : ℝ) ^ (m : ℝ) ≤ (p : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast (hK.trans hgt.le)
      have htake := Real.rpow_le_rpow (by positivity) h3m (show 0 ≤ 1 / (m : ℝ) by positivity)
      rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0), Real.rpow_one] at htake
    have hprod_le_n : (∏ p ∈ S_hi, p) ≤ n := by
      have hdvd : (∏ p ∈ S_hi, p) ∣ n :=
        (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      exact Nat.le_of_dvd (by omega) hdvd
    calc (3 : ℝ) ^ S_hi.card ≤ ∏ p ∈ S_hi, (p : ℝ) ^ (1 / (m : ℝ)) := hprod_hi
      _ = ((∏ p ∈ S_hi, p : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
          rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      _ ≤ (n : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod_le_n) (by positivity)

/-- Elementary prime counting upper bound: `#(primesLE N) ≤ N / 2 + 2`. -/
lemma card_primesLE_le_half (N : ℕ) : (primesLE N).card ≤ N / 2 + 2 := by
  have hsub : (primesLE N).filter (fun p => 2 < p) ⊆ (range (N / 2 + 1)).image (fun k => 2 * k + 1) := by
    intro p hp
    rw [mem_filter, mem_primesLE] at hp
    have hodd : p % 2 = 1 := hp.1.2.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
    refine mem_image.mpr ⟨p / 2, mem_range.mpr (by omega), by omega⟩
  have h1 : ((primesLE N).filter (fun p => 2 < p)).card ≤ N / 2 + 1 :=
    (card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have h2 : ((primesLE N).filter (fun p => ¬ 2 < p)).card ≤ 1 := by
    have hsub2 : (primesLE N).filter (fun p => ¬ 2 < p) ⊆ {2} := fun p hp => by
      rw [mem_filter, mem_primesLE] at hp
      have := hp.1.2.two_le; rw [mem_singleton]; omega
    exact (card_le_card hsub2).trans (by simp)
  have hsplit := card_filter_add_card_filter_not (s := primesLE N) (p := fun p => 2 < p)
  omega

set_option maxHeartbeats 800000 in
/-- **Lemma 2.11 (`lem:overlap estimate for rational ratios of typical rationals`)**:
Uniformly for `α > β ≥ 2`, `α/β ∈ ℚ \ ℕ`, `R = [α, β] > 1`:
`lim_{T → ∞} P_T(N_α ∩ N_β) / (κ(α) κ(β)) ≪ e^{L(α/β; R)} + log(2β) / (α/β)`,
and in particular:
(a) if `L(α/β; R) ≤ 1`, the limit is `≪ 1 + log(2β) / (α/β)`;
(b) if `L(α/β; R) > 1` and `z = 2^i` maximizes `2^i` with `L(α/β; 2^i) > 1`, then `R < 2z`
    and the limit is `≪ log(2z) / log(2R) + log(2β) / (α/β)`. -/
theorem overlap_rational_crude :
    ∃ C > 0, ∀ {α β : ℝ}, 2 ≤ β → β < α → RatioRat α β → (∀ k : ℕ, α ≠ (k : ℝ) * β) →
      1 < bracket α β →
      ∃ L : ℝ, Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds L) ∧
        L / (kappa α * kappa β) ≤ C * (Real.exp (LReal α β (bracket α β)) + Real.log (2 * β) / (α / β)) := by
  obtain ⟨C_f, hCf_pos, hfejer⟩ := fejer_sum_weighted
  obtain ⟨C_m, hCm_pos, hinv⟩ := inv_prod_one_sub_le
  refine ⟨max (4 * C_f * Real.exp 10) C_m, by positivity, fun {α β} hβ hβα hrat hnotN hR1 => ?_⟩
  obtain ⟨L, hTend, s, t, hs, ht, hcop, hq_eq, hbound⟩ := PT_NSet_inter_rational_limit hβ hβα hrat hnotN hR1
  obtain ⟨q, hq⟩ := hrat
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos (by linarith) (by linarith)
    exact_mod_cast this
  refine ⟨L, hTend, ?_⟩
  set R := bracket α β
  set S_α := primesLE ⌊α⌋₊
  set S_β := primesLE ⌊β⌋₊
  set Q₁ := ∏ p ∈ S_β.filter (fun p => p ∣ s * t), p
  set Q₂ := ∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), p
  have hQ₁_pos : 1 ≤ Q₁ := prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  have hQ₂_pos : 1 ≤ Q₂ := prod_pos fun p hp => (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.pos
  -- Bound `S_sum ≤ 2 * C_f * R * ∏_{p ∣ Q₁Q₂, p ≤ R} (1 - 1/p)` via `fejer_sum_weighted`!
  set S_sum := ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime (Q₁ * Q₂) ∧ 2 ∣ j * Q₁),
    2 * (1 - (j : ℝ) / R) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hS_le : S_sum ≤ 2 * C_f * R * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) := by
    have h1 : S_sum ≤ 2 * ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime (Q₁ * Q₂)),
        ∏ p ∈ j.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [mul_sum]
      refine (sum_le_sum_of_subset_of_nonneg (fun j hj => by
        rw [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩) (fun j hj _ => by
          have hj_le : (j : ℝ) ≤ R := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hj).1).2).trans (Nat.floor_le (by linarith))
          have hw : 0 ≤ 1 - (j : ℝ) / R := by linarith [(div_le_one (by linarith : 0 < R)).mpr hj_le]
          exact mul_nonneg (by positivity) (prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
            exact div_nonneg (by linarith) (by linarith)))).trans (sum_le_sum fun j hj => ?_)
      have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
      have hw1 : 1 - (j : ℝ) / R ≤ 1 := by linarith [show (0 : ℝ) ≤ (j : ℝ) / R by positivity]
      have hprod_le : ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
          ∏ p ∈ j.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        have hsub : S_β.filter (fun p => 2 < p ∧ p ∣ j) ⊆ j.primeFactors.filter (fun p => 2 < p) := fun p hp => by
          rw [mem_filter] at hp ⊢
          exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_primesLE.mp hp.1).2, hp.2.2, by omega⟩, hp.2.1⟩
        rw [← prod_sdiff hsub]
        refine le_mul_of_one_le_left (prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
          exact div_nonneg (by linarith) (by linarith)) (Finset.one_le_prod fun p hp => by
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          rw [one_le_div (by linarith)]; linarith)
      have hnn : 0 ≤ ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
          exact div_nonneg (by linarith) (by linarith)
      have h2le : 2 * (1 - (j : ℝ) / R) ≤ 2 := by linarith
      calc 2 * (1 - (j : ℝ) / R) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2)
          ≤ 2 * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right h2le hnn
        _ ≤ 2 * ∏ p ∈ j.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
            mul_le_mul_of_nonneg_left hprod_le (by norm_num)
    exact h1.trans (by
      have := hfejer R (Q₁ * Q₂) hR1.le (by nlinarith)
      linarith [show 2 * (C_f * R * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) =
        2 * C_f * R * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) by ring])
  -- Bound the Euler product ratio:
  -- `(∏_{p ∣ Q₁Q₂, p ≤ R} (1 - 1/p)) * (∏_{p ∈ Q₁, p > 2} (p-1)/(p-2)) * (∏_{p ∈ Q₂} p/(p-1)) ≤ exp(10) * exp(LReal α β R)`!
  have hQ_pf : (Q₁ * Q₂).primeFactors = S_β.filter (fun p => p ∣ s * t) ∪ (S_α \ S_β).filter (fun p => p ∣ t) := by
    have hpf_prod : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → (∏ p ∈ A, p).primeFactors = A := fun A hA => by
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hap := hA a (mem_insert_self a s)
        have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hA p (mem_insert_of_mem hp)
        have hs_ne : (∏ p ∈ s, p) ≠ 0 := (prod_pos fun p hp => (hs_pr p hp).pos).ne'
        rw [prod_insert ha, Nat.primeFactors_mul hap.ne_zero hs_ne, hap.primeFactors, ih hs_pr]; simp
    rw [Nat.primeFactors_mul (by omega) (by omega),
        hpf_prod _ (fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2),
        hpf_prod _ (fun p hp => (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2)]
  have hdisj_Q : Disjoint (S_β.filter (fun p => p ∣ s * t)) ((S_α \ S_β).filter (fun p => p ∣ t)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  -- Notice: every `p` in `S_β.filter (p > 2 ∧ p ∣ s*t)` or `(S_α \ S_β).filter (p ∣ t)` belongs to `ratPrimeFactors q`!
  have hq_rat : (s : ℚ) / (t : ℚ) = q := Rat.cast_injective (α := ℝ) (by rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hq, hq_eq])
  have hqs_eq : s = q.num.natAbs ∧ t = q.den := by
    have h1 : (s : ℚ) / (t : ℚ) = (q.num.natAbs : ℚ) / (q.den : ℚ) := hq_rat.trans (rat_eq_div_num_den hq_pos)
    have h2 : s * q.den = q.num.natAbs * t := by
      have ht0 : (t : ℚ) ≠ 0 := by positivity
      have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      rw [div_eq_div_iff ht0 hqd0] at h1
      exact_mod_cast h1
    have hst1 : s ∣ q.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨q.den, h2.symm⟩
    have hst2 : q.num.natAbs ∣ s := q.reduced.dvd_of_dvd_mul_right ⟨t, h2⟩
    have hs_eq : s = q.num.natAbs := Nat.dvd_antisymm hst1 hst2
    have ht_eq : t = q.den := Nat.mul_left_cancel (by omega : 0 < s) (by rw [← hs_eq] at h2; linarith)
    exact ⟨hs_eq, ht_eq⟩
  have hLReal_eq : LReal α β R = ∑ p ∈ (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ)), (1 : ℝ) / p := by
    simp only [LReal]
    have hex : ∃ r : ℚ, (r : ℝ) = α / β := ⟨q, hq⟩
    rw [dif_pos hex]
    have hch : hex.choose = q := Rat.cast_injective (hex.choose_spec.trans hq.symm)
    rw [hch]; rfl
  have hmem_q : ∀ p : ℕ, p.Prime → p ∣ s * t → p ∈ ratPrimeFactors q := fun p hpp hpst => by
    rw [mem_ratPrimeFactors_iff hq_pos]
    refine ⟨hpp, ?_⟩
    rw [hqs_eq.1, hqs_eq.2] at hpst
    rcases hpp.dvd_mul.mp hpst with hps | hpt
    · exact ne_of_gt ((padicValRatInt_pos_iff hpp hq_pos).mpr hps)
    · exact ne_of_lt ((padicValRatInt_neg_iff hpp).mpr hpt)
  have heuler_bound :
      (∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
      (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp 10 * Real.exp (LReal α β R) := by
    set U := (Q₁ * Q₂).primeFactors
    have hcomb1 :
        (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ U.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      have hU_gt2 : U.filter (fun p => 2 < p) =
          S_β.filter (fun p => 2 < p ∧ p ∣ s * t) ∪ (S_α \ S_β).filter (fun p => p ∣ t) := by
        rw [hQ_pf, filter_union]
        congr 1
        · ext p; simp; tauto
        · refine filter_true_of_mem fun p hp => ?_
          have hp_not_β := (Finset.mem_sdiff.mp (mem_filter.mp hp).1).2
          have hpp := (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2
          have h2β : 2 ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩
          have hne2 : p ≠ 2 := fun h => hp_not_β (h ▸ h2β)
          have := hpp.two_le; omega
      rw [hU_gt2, prod_union (hdisj_Q.mono (fun p hp => by rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩) Subset.rfl)]
      refine mul_le_mul_of_nonneg_left (prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) ?_
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
        exact div_nonneg (by linarith) (by linarith)
      · have hpp := (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2
        have hp_not_β := (Finset.mem_sdiff.mp (mem_filter.mp hp).1).2
        have h2β : 2 ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; have : p ≠ 2 := fun h => hp_not_β (h ▸ h2β); omega)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · exact prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
          exact div_nonneg (by linarith) (by linarith)
    have hlow_le : ∏ p ∈ U.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) ≤
        ∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) := by
      have hsub : U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R) ⊆ U.filter (fun p : ℕ => (p : ℝ) ≤ R) :=
        fun p hp => by rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
      rw [← prod_sdiff hsub]
      refine mul_le_of_le_one_left (prod_nonneg fun p hp => by
        have hpp := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
        linarith [one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpp.two_le : (2 : ℝ) ≤ p)])
        (prod_le_one (fun p hp => by
          have hpp := (Nat.mem_primeFactors.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
          linarith [one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpp.two_le : (2 : ℝ) ≤ p)])
          (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]))
    -- Split `U.filter (2 < p)` into `p ≤ R` and `p > R`:
    have hsplit_U : ∏ p ∈ U.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      have h1 := (prod_filter_mul_prod_filter_not (U.filter (fun p => 2 < p)) (fun p : ℕ => (p : ℝ) ≤ R)
        (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))).symm
      rw [h1]; congr 1
      · rw [filter_filter]
      · rw [filter_filter]; congr 1; ext p; simp [not_le]
    have hpart_leR :
        (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
        (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ Real.exp 3 := by
      rw [← prod_mul_distrib]
      calc _ ≤ ∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), Real.exp (3 / (p : ℝ) ^ 2) := by
            refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
            · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
              exact mul_nonneg (by linarith [one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ p)])
                (div_nonneg (by linarith) (by linarith))
            · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
              have hid : (1 - (1 : ℝ) / p) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
                field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
              rw [hid]
              have h3 : 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 / (p : ℝ) ^ 2 := by
                rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]; nlinarith
              exact (by linarith : 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 / (p : ℝ) ^ 2 + 1).trans (Real.add_one_le_exp _)
        _ = Real.exp (3 * ∑ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), (1 : ℝ) / (p : ℝ) ^ 2) := by
            rw [← Real.exp_sum, mul_sum]; congr 1; refine sum_congr rfl fun p _ => by ring
        _ ≤ Real.exp (3 * 1) := by
            gcongr
            have hsub : U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R) ⊆ primesLE ⌊R⌋₊ := fun p hp =>
              mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hp).2.2, (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1⟩
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_prime_inv_sq_le _)
        _ = Real.exp 3 := by norm_num
    have hpart_gtR :
        ∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        Real.exp 7 * Real.exp (LReal α β R) := by
      calc _ ≤ ∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)), Real.exp ((1 : ℝ) / p + 7 / (p : ℝ) ^ 2) := by
            refine prod_le_prod (fun p hp => by
              have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
              exact div_nonneg (by linarith) (by linarith)) (fun p hp => ?_)
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
            have hid : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
            rw [hid]
            have hle : 1 / ((p : ℝ) - 2) ≤ 1 / (p : ℝ) + 7 / (p : ℝ) ^ 2 := by
              rw [div_add_div _ _ (by linarith) (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
              nlinarith
            exact (by linarith : 1 + 1 / ((p : ℝ) - 2) ≤ (1 / (p : ℝ) + 7 / (p : ℝ) ^ 2) + 1).trans (Real.add_one_le_exp _)
        _ = Real.exp (∑ p ∈ U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)), (1 : ℝ) / p) *
            Real.exp (7 * ∑ p ∈ U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)), (1 : ℝ) / (p : ℝ) ^ 2) := by
            rw [← Real.exp_sum, sum_add_distrib, Real.exp_add, mul_sum]
            congr 2; refine sum_congr rfl fun p _ => by ring
        _ ≤ Real.exp (LReal α β R) * Real.exp (7 * 1) := by
            gcongr
            · rw [hLReal_eq]
              refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
              rw [mem_filter] at hp ⊢
              have hpp := (Nat.mem_primeFactors.mp hp.1).1
              have hpst : p ∣ s * t := by
                rw [hQ_pf] at hp
                rcases mem_union.mp hp.1 with h1 | h2
                · exact (mem_filter.mp h1).2
                · exact (mem_filter.mp h2).2.trans (dvd_mul_left _ _)
              exact ⟨hmem_q p hpp hpst, hp.2.2⟩
            · have hsub : U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)) ⊆ primesLE ⌊α⌋₊ := fun p hp => by
                rw [mem_filter, hQ_pf] at hp
                rcases mem_union.mp hp.1 with h1 | h2
                · exact primesLE_mono (Nat.floor_mono hβα.le) (mem_filter.mp h1).1
                · exact (Finset.mem_sdiff.mp (mem_filter.mp h2).1).1
              exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_prime_inv_sq_le _)
        _ = Real.exp 7 * Real.exp (LReal α β R) := by rw [mul_one, mul_comm]
    have hnn1 : 0 ≤ ∏ p ∈ U.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) :=
      prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
        linarith [one_div_le_one_div_of_le (by norm_num) hp2]
    calc (∏ p ∈ U.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
          (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))
        = (∏ p ∈ U.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
          ((∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
           (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by ring
      _ ≤ (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
          (∏ p ∈ U.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
          mul_le_mul hlow_le hcomb1 (mul_nonneg
            (prod_nonneg fun p hp => by
              have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
              exact div_nonneg (by linarith) (by linarith))
            (prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
              exact div_nonneg (by linarith) (by linarith)))
            (prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le
              linarith [one_div_le_one_div_of_le (by norm_num) hp2])
      _ = ((∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
           (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) ≤ R), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (∏ p ∈ U.filter (fun p : ℕ => 2 < p ∧ R < (p : ℝ)), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
          rw [hsplit_U]; ring
      _ ≤ Real.exp 3 * (Real.exp 7 * Real.exp (LReal α β R)) :=
          mul_le_mul hpart_leR hpart_gtR (prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
            exact div_nonneg (by linarith) (by linarith)) (by positivity)
      _ = Real.exp 10 * Real.exp (LReal α β R) := by rw [← mul_assoc, ← Real.exp_add]; norm_num
  -- Combine with `hbound`!
  have hC_le1 : ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2 ≤ 1 := prod_C_le_one _
  have hC_nn : 0 ≤ ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2 :=
    prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
      exact div_nonneg (by linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 3) hp3]) (sq_nonneg _)
  have hterm1 : (2 * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2) * S_sum / R) *
      (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
      4 * C_f * Real.exp 10 * Real.exp (LReal α β R) := by
    have h1 : 2 * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2) * S_sum / R ≤
        4 * C_f * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) := by
      have hS_nn : 0 ≤ S_sum := sum_nonneg fun j hj => by
        have hj_le : (j : ℝ) ≤ R := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hj).1).2).trans (Nat.floor_le (by linarith))
        exact mul_nonneg (by linarith [(div_le_one (by linarith : 0 < R)).mpr hj_le])
          (prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
            exact div_nonneg (by linarith) (by linarith))
      calc 2 * (∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2) * S_sum / R
          ≤ 2 * 1 * S_sum / R := by gcongr
        _ ≤ 2 * 1 * (2 * C_f * R * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) / R := by gcongr
        _ = 4 * C_f * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p) := by
            field_simp [show R ≠ 0 by linarith]; ring
    have hnn_p1 : 0 ≤ ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
        exact div_nonneg (by linarith) (by linarith)
    have hnn_p2 : 0 ≤ ∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1) :=
      prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
        exact div_nonneg (by linarith) (by linarith)
    calc _ ≤ (4 * C_f * ∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn_p1) hnn_p2
      _ = 4 * C_f * ((∏ p ∈ (Q₁ * Q₂).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (1 : ℝ) / p)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by ring
      _ ≤ 4 * C_f * (Real.exp 10 * Real.exp (LReal α β R)) := mul_le_mul_of_nonneg_left heuler_bound (by positivity)
      _ = 4 * C_f * Real.exp 10 * Real.exp (LReal α β R) := by ring
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hterm2 : (if α / β < R then (1 / (α / β)) * (∏ p ∈ S_β, (1 - (1 : ℝ) / p))⁻¹ else 0) ≤
      C_m * (Real.log (2 * β) / (α / β)) := by
    split_ifs
    · have := hinv β hβ
      calc (1 / (α / β)) * (∏ p ∈ S_β, (1 - (1 : ℝ) / p))⁻¹
          ≤ (1 / (α / β)) * (C_m * Real.log (2 * β)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = C_m * (Real.log (2 * β) / (α / β)) := by ring
    · have : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
      positivity
  have hM1 : 4 * C_f * Real.exp 10 ≤ max (4 * C_f * Real.exp 10) C_m := le_max_left _ _
  have hM2 : C_m ≤ max (4 * C_f * Real.exp 10) C_m := le_max_right _ _
  have hlog_nn : 0 ≤ Real.log (2 * β) / (α / β) := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  calc L / (kappa α * kappa β)
      ≤ 4 * C_f * Real.exp 10 * Real.exp (LReal α β R) + C_m * (Real.log (2 * β) / (α / β)) :=
        hbound.trans (add_le_add hterm1 hterm2)
    _ ≤ max (4 * C_f * Real.exp 10) C_m * Real.exp (LReal α β R) +
        max (4 * C_f * Real.exp 10) C_m * (Real.log (2 * β) / (α / β)) :=
        add_le_add (mul_le_mul_of_nonneg_right hM1 (by positivity)) (mul_le_mul_of_nonneg_right hM2 hlog_nn)
    _ = max (4 * C_f * Real.exp 10) C_m * (Real.exp (LReal α β R) + Real.log (2 * β) / (α / β)) := by ring

set_option maxHeartbeats 1600000 in
/-- **Lemma 2.9 (`lem:overlap estimate for ratios with large R`)**:
Uniformly for `α > β ≥ 2`, `α/β ∈ ℚ \ ℕ`, and `R = [α, β] ≥ min(α^2, 10^β)`:
`lim_{T → ∞} P_T(N_α ∩ N_β) / (κ(α) κ(β)) ≤ 1 + C * (log(2β) / (α/β) + 1 / β)`. -/
theorem overlap_rational_large_R :
    ∃ C > 0, ∀ {α β : ℝ}, 2 ≤ β → β < α → RatioRat α β → (∀ k : ℕ, α ≠ (k : ℝ) * β) →
      min (α ^ 2) ((10 : ℝ) ^ β) ≤ bracket α β →
      ∃ L : ℝ, Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds L) ∧
        L / (kappa α * kappa β) ≤ 1 + C * (Real.log (2 * β) / (α / β) + 1 / β) := by
  obtain ⟨C_m, hCm_pos, hinv⟩ := inv_prod_one_sub_le
  -- Bound constant for `3^{ω(Q)} * log(2R) / R` in both regimes `R ≥ α^2` and `R ≥ 10^β`
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  set K_g : ℝ := Real.exp (12 + C₂)
  set K_big : ℝ := max C_m (2 * K_g * (3 : ℝ) ^ (3 ^ 9 + 1) * 20 + 2 * K_g * (3 : ℝ) ^ 30 * 4000)
  refine ⟨K_big, by positivity, fun {α β} hβ hβα hrat hnotN hR_big => ?_⟩
  have hR1 : 1 < bracket α β := by
    have h1 : (4 : ℝ) ≤ α ^ 2 := by nlinarith
    have h2 : (4 : ℝ) ≤ (10 : ℝ) ^ β := by
      calc (4 : ℝ) ≤ (10 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (10 : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ
    linarith [le_min h1 h2]
  obtain ⟨L, hTend, s, t, hs, ht, hcop, hq_eq, hbound⟩ := PT_NSet_inter_rational_limit hβ hβα hrat hnotN hR1
  refine ⟨L, hTend, ?_⟩
  set R := bracket α β
  set S_α := primesLE ⌊α⌋₊
  set S_β := primesLE ⌊β⌋₊
  set Q₁ := ∏ p ∈ S_β.filter (fun p => p ∣ s * t), p
  set Q₂ := ∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), p
  set Q := Q₁ * Q₂
  have hQ₁_pos : 1 ≤ Q₁ := prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  have hQ₂_pos : 1 ≤ Q₂ := prod_pos fun p hp => (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.pos
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hQ₁_pos hQ₂_pos
  set P_odd := ∏ p ∈ S_β.filter (fun p => 2 < p), p
  have hPodd_pos : 1 ≤ P_odd := prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  set C_prod := ∏ p ∈ S_β.filter (fun p => 2 < p), (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2
  set S_sum := ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime Q ∧ 2 ∣ j * Q₁),
    2 * (1 - (j : ℝ) / R) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  -- Expand `∏_{3 ≤ p ≤ β, p ∣ j} (p-1)/(p-2) = ∑_{d ∣ j, d ∣ P_odd} f(d)` with `f(d) = ∏_{p ∣ d} 1/(p-2)`!
  let f : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / ((p : ℝ) - 2)
  have hprod_expand : ∀ j : ℕ, 1 ≤ j →
      ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      ∑ D ∈ (S_β.filter (fun p => 2 < p)).powerset.filter (fun D => (∏ p ∈ D, p) ∣ j),
        ∏ p ∈ D, (1 : ℝ) / ((p : ℝ) - 2) := by
    intro j hj
    have hsub_eq : (S_β.filter (fun p => 2 < p)).powerset.filter (fun D => (∏ p ∈ D, p) ∣ j) =
        (S_β.filter (fun p => 2 < p ∧ p ∣ j)).powerset := by
      ext D; simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hD, hdvd⟩ p hpD
        have hp := mem_filter.mp (hD hpD)
        exact mem_filter.mpr ⟨hp.1, hp.2, (dvd_prod_of_mem _ hpD).trans hdvd⟩
      · intro hD
        refine ⟨fun p hp => by have := mem_filter.mp (hD hp); exact mem_filter.mpr ⟨this.1, this.2.1⟩, ?_⟩
        induction D using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [prod_insert ha]
          have haD := mem_filter.mp (hD (mem_insert_self a s))
          have hap := (mem_primesLE.mp haD.1).2
          have hcop_a : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes hap (mem_primesLE.mp (mem_filter.mp (hD (mem_insert_of_mem hp))).1).2).mpr
              fun h => ha (h ▸ hp)
          exact hcop_a.mul_dvd_of_dvd_of_dvd haD.2.2 (ih fun p hp => hD (mem_insert_of_mem hp))
    rw [hsub_eq, ← Finset.prod_one_add]
    refine prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
  -- Rewrite `S_sum` by swapping `D` and `j = d * i`, then apply `fejer_sum_coprime`!
  set S_odd := S_β.filter (fun p => 2 < p)
  have hQ_pf : Q.primeFactors = S_β.filter (fun p => p ∣ s * t) ∪ (S_α \ S_β).filter (fun p => p ∣ t) := by
    have hpf_prod : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → (∏ p ∈ A, p).primeFactors = A := fun A hA => by
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hap := hA a (mem_insert_self a s)
        have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hA p (mem_insert_of_mem hp)
        have hs_ne : (∏ p ∈ s, p) ≠ 0 := (prod_pos fun p hp => (hs_pr p hp).pos).ne'
        rw [prod_insert ha, Nat.primeFactors_mul hap.ne_zero hs_ne, hap.primeFactors, ih hs_pr]; simp
    rw [Nat.primeFactors_mul (by omega) (by omega),
        hpf_prod _ (fun p hp => (mem_primesLE.mp (mem_filter.mp hp).1).2),
        hpf_prod _ (fun p hp => (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2)]
  -- Bound `S_sum`:
  have hS_ub : S_sum ≤
      (R / (2 * C_prod)) *
        (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) +
      (2 : ℝ) ^ Q.primeFactors.card * K_g * Real.log (2 * R) := by
    -- Swap sums over `D ⊆ S_odd` with `(∏ p ∈ D, p) ≤ R` and `(∏ p ∈ D, p).Coprime Q`!
    let d : Finset ℕ → ℕ := fun D => ∏ p ∈ D, p
    let w : Finset ℕ → ℝ := fun D => ∏ p ∈ D, (1 : ℝ) / ((p : ℝ) - 2)
    have hS_swap : S_sum = ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
        w D * ∑ i ∈ (Icc 1 ⌊R / (d D : ℝ)⌋₊).filter (fun i => i.Coprime Q ∧ 2 ∣ i * Q₁),
          2 * (1 - (i : ℝ) / (R / (d D : ℝ))) := by
      have h1 : S_sum = ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime Q ∧ 2 ∣ j * Q₁),
          ∑ D ∈ S_odd.powerset.filter (fun D => d D ∣ j), w D * (2 * (1 - (j : ℝ) / R)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hprod_expand j (mem_Icc.mp (mem_filter.mp hj).1).1, mul_sum]
        refine sum_congr rfl fun D _ => by ring
      rw [h1]
      -- Swap `j` and `D`:
      have h2 : ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime Q ∧ 2 ∣ j * Q₁),
            ∑ D ∈ S_odd.powerset.filter (fun D => d D ∣ j), w D * (2 * (1 - (j : ℝ) / R)) =
          ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
            w D * ∑ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime Q ∧ 2 ∣ j * Q₁ ∧ d D ∣ j),
              2 * (1 - (j : ℝ) / R) := by
        have hstep : ∀ j ∈ (Icc 1 ⌊R⌋₊).filter (fun j => j.Coprime Q ∧ 2 ∣ j * Q₁),
            ∑ D ∈ S_odd.powerset.filter (fun D => d D ∣ j), w D * (2 * (1 - (j : ℝ) / R)) =
            ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
              if d D ∣ j then w D * (2 * (1 - (j : ℝ) / R)) else 0 := by
          intro j hj
          rw [sum_filter, sum_filter]
          refine sum_congr rfl fun D _ => ?_
          by_cases hdvd : d D ∣ j
          · have hcond : (d D : ℝ) ≤ R ∧ (d D).Coprime Q := by
              refine ⟨?_, (mem_filter.mp hj).2.1.coprime_dvd_left hdvd⟩
              have hj_le : j ≤ ⌊R⌋₊ := (mem_Icc.mp (mem_filter.mp hj).1).2
              have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
              exact (Nat.cast_le.mpr ((Nat.le_of_dvd (by omega) hdvd).trans hj_le)).trans (Nat.floor_le (by linarith))
            rw [if_pos hdvd, if_pos hcond]
          · rw [if_neg hdvd]; split_ifs <;> rfl
        rw [sum_congr rfl hstep, sum_comm]
        refine sum_congr rfl fun D _ => ?_
        rw [mul_sum, sum_filter, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h1 : j.Coprime Q ∧ 2 ∣ j * Q₁
        · by_cases hdvd : d D ∣ j
          · rw [if_pos h1, if_pos hdvd, if_pos ⟨h1.1, h1.2, hdvd⟩]
          · rw [if_pos h1, if_neg hdvd, if_neg (fun h => hdvd h.2.2)]
        · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
      rw [h2]
      refine sum_congr rfl fun D hD => ?_
      congr 1
      have hDS : D ⊆ S_odd := mem_powerset.mp (mem_filter.mp hD).1
      have hd_pos : 1 ≤ d D := prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp (hDS hp)).1).2.pos
      have hd_posR : (0 : ℝ) < d D := by exact_mod_cast hd_pos
      have hd_odd : ¬ 2 ∣ d D := by
        intro h2
        obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (g := id)).mp h2
        have hp2 := (mem_filter.mp (hDS hp)).2
        have hpp := (mem_primesLE.mp (mem_filter.mp (hDS hp)).1).2
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2p
        omega
      have hd_cop : (d D).Coprime Q := (mem_filter.mp hD).2.2
      refine (sum_nbij (fun i => d D * i)
        (fun i hi => by
          rw [mem_filter, mem_Icc] at hi
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩,
            hd_cop.mul_left hi.2.1, by rw [mul_assoc]; exact hi.2.2.trans (dvd_mul_left _ _), dvd_mul_right _ _⟩
          have hle : (i : ℝ) ≤ R / (d D : ℝ) := (Nat.cast_le.mpr hi.1.2).trans (Nat.floor_le (by positivity))
          have := (le_div_iff₀ hd_posR).mp hle
          push_cast; linarith)
        (fun a _ b _ h => Nat.mul_left_cancel (by omega) h)
        (fun j hj => by
          rw [mem_coe, mem_filter, mem_Icc] at hj
          obtain ⟨i, rfl⟩ := hj.2.2.2
          have hi_cop : i.Coprime Q := (Nat.coprime_mul_iff_left.mp hj.2.1).2
          have h2_iQ : 2 ∣ i * Q₁ := by
            have h1 : 2 ∣ d D * (i * Q₁) := by rw [← mul_assoc]; exact hj.2.2.1
            exact (Nat.prime_two.dvd_mul.mp h1).resolve_left hd_odd
          refine ⟨i, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, Nat.le_floor ?_⟩, hi_cop, h2_iQ⟩), rfl⟩
          rw [le_div_iff₀ hd_posR]
          have hle : ((d D * i : ℕ) : ℝ) ≤ R := (Nat.cast_le.mpr hj.1.2).trans (Nat.floor_le (by linarith))
          push_cast at hle; linarith)
        (fun i _ => by push_cast; field_simp)).symm
    -- Bound the inner Fejér sum for each `D`:
    have hinner_le : ∀ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
        ∑ i ∈ (Icc 1 ⌊R / (d D : ℝ)⌋₊).filter (fun i => i.Coprime Q ∧ 2 ∣ i * Q₁),
          2 * (1 - (i : ℝ) / (R / (d D : ℝ))) ≤
        (R / (2 * (d D : ℝ))) * (∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) +
          (2 : ℝ) ^ Q.primeFactors.card := by
      intro D hD
      have hd_pos : 1 ≤ d D := prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).1).2.pos
      set tD : ℝ := R / (d D : ℝ)
      have htD_nn : 0 ≤ tD := by positivity
      by_cases h2Q₁ : 2 ∣ Q₁
      · -- `2 ∣ Q₁`, so `2 ∣ Q` and `2 ∣ i * Q₁` is automatic!
        have h2Q : 2 ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2Q₁.trans (dvd_mul_right _ _), by omega⟩
        have hfilt : (Icc 1 ⌊tD⌋₊).filter (fun i => i.Coprime Q ∧ 2 ∣ i * Q₁) =
            (Icc 1 ⌊tD⌋₊).filter (fun i => i.Coprime Q) :=
          filter_congr fun i _ => ⟨fun h => h.1, fun h => ⟨h, h2Q₁.trans (dvd_mul_left _ _)⟩⟩
        rw [hfilt, ← mul_sum]
        have hf := (abs_le.mp (fejer_sum_coprime htD_nn hQ_pos)).2
        have hprod_2 : ∏ p ∈ Q.primeFactors, (1 - (1 : ℝ) / p) =
            (1 / 2) * ∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) := by
          have hsp : Q.primeFactors = insert 2 (Q.primeFactors.filter (fun p => 2 < p)) := by
            ext p; simp only [mem_insert, mem_filter]
            constructor
            · intro hp
              rcases eq_or_lt_of_le (Nat.mem_primeFactors.mp hp).1.two_le with rfl | hgt
              · exact Or.inl rfl
              · exact Or.inr ⟨hp, hgt⟩
            · rintro (rfl | ⟨hp, _⟩); exact h2Q; exact hp
          conv_lhs => rw [hsp, prod_insert (by simp)]
          norm_num
        rw [hprod_2] at hf
        simp only [tD] at hf ⊢
        have hrew : R / (d D : ℝ) * (1 / 2 * ∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) =
            R / (2 * (d D : ℝ)) * ∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) := by ring
        linarith
      · -- `2 ∤ Q₁`, so `2 ∤ Q` (since `Q₂` consists of primes `> β ≥ 2`) and `2 ∣ i * Q₁ ↔ 2 ∣ i`!
        have h2notQ : 2 ∉ Q.primeFactors := by
          intro h2
          rw [hQ_pf] at h2
          rcases mem_union.mp h2 with h1 | h2'
          · exact h2Q₁ (dvd_prod_of_mem _ h1)
          · exact (Finset.mem_sdiff.mp (mem_filter.mp h2').1).2 (mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩)
        have hQ_all_gt2 : Q.primeFactors.filter (fun p => 2 < p) = Q.primeFactors :=
          filter_true_of_mem fun p hp => by
            have := (Nat.mem_primeFactors.mp hp).1.two_le
            have : p ≠ 2 := fun h => h2notQ (h ▸ hp)
            omega
        have hbij2 : ∑ i ∈ (Icc 1 ⌊tD⌋₊).filter (fun i => i.Coprime Q ∧ 2 ∣ i * Q₁), 2 * (1 - (i : ℝ) / tD) =
            2 * ∑ i' ∈ (Icc 1 ⌊tD / 2⌋₊).filter (fun i' => i'.Coprime Q), (1 - (i' : ℝ) / (tD / 2)) := by
          rw [mul_sum]
          refine (sum_nbij (fun i' => 2 * i')
            (fun i' hi' => by
              rw [mem_filter, mem_Icc] at hi'
              have h2cop : (2 : ℕ).Coprime Q := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
                h2notQ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, by omega⟩)
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, h2cop.mul_left hi'.2, by rw [mul_assoc]; exact dvd_mul_right _ _⟩
              have hle : (i' : ℝ) ≤ tD / 2 := (Nat.cast_le.mpr hi'.1.2).trans (Nat.floor_le (by positivity))
              push_cast; linarith)
            (fun a _ b _ h => by dsimp at h; omega)
            (fun i hi => by
              rw [mem_coe, mem_filter, mem_Icc] at hi
              have h2i : 2 ∣ i := (Nat.prime_two.dvd_mul.mp hi.2.2).resolve_right h2Q₁
              obtain ⟨i', rfl⟩ := h2i
              refine ⟨i', mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩,
                (Nat.coprime_mul_iff_left.mp hi.2.1).2⟩), rfl⟩
              have hle : ((2 * i' : ℕ) : ℝ) ≤ tD := (Nat.cast_le.mpr hi.1.2).trans (Nat.floor_le htD_nn)
              push_cast at hle; linarith)
            (fun i' _ => by push_cast; ring)).symm
        rw [hbij2, hQ_all_gt2]
        have hf := (abs_le.mp (fejer_sum_coprime (show 0 ≤ tD / 2 by positivity) hQ_pos)).2
        simp only [tD] at hf ⊢
        have hrew : R / (d D : ℝ) / 2 = R / (2 * (d D : ℝ)) := by ring
        rw [hrew] at hf ⊢; linarith
    -- Sum main term and error term over `D`:
    have hmain_sum : ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
          w D / (d D : ℝ) ≤
        (1 / C_prod) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
      have hsub : S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q) ⊆
          (S_odd.filter (fun p => ¬ p ∣ s * t)).powerset := by
        intro D hD
        rw [mem_filter, mem_powerset] at hD
        refine mem_powerset.mpr fun p hpD => mem_filter.mpr ⟨hD.1 hpD, fun hpst => ?_⟩
        have hpp := (mem_primesLE.mp (mem_filter.mp (hD.1 hpD)).1).2
        have hpQ₁ : p ∣ Q₁ := dvd_prod_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp (hD.1 hpD)).1, hpst⟩)
        exact hpp.not_dvd_one (Nat.dvd_gcd (dvd_prod_of_mem _ hpD) (hpQ₁.trans (dvd_mul_right _ _)) |>.trans (by rw [hD.2.2.gcd_eq_one]))
      have h1 : ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D / (d D : ℝ) ≤
          ∑ D ∈ (S_odd.filter (fun p => ¬ p ∣ s * t)).powerset, w D / (d D : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun D hD _ =>
          div_nonneg (prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_filter.mp (mem_powerset.mp hD hp)).1).2
            exact div_nonneg (by norm_num) (by linarith)) (by positivity)
      have h2 : ∑ D ∈ (S_odd.filter (fun p => ¬ p ∣ s * t)).powerset, w D / (d D : ℝ) =
          ∏ p ∈ S_odd.filter (fun p => ¬ p ∣ s * t), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        rw [Finset.prod_one_add]
        refine sum_congr rfl fun D hD => ?_
        simp only [w, d, Nat.cast_prod, ← prod_div_distrib]
        refine prod_congr rfl fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_filter.mp (mem_powerset.mp hD hp)).1).2
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
      have h3 : ∏ p ∈ S_odd.filter (fun p => ¬ p ∣ s * t), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) =
          (1 / C_prod) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
        have hfac : ∀ p ∈ S_odd, 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) =
            ((1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2)⁻¹ := fun p hp => by
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
          ring
        have hsplit := (prod_filter_mul_prod_filter_not S_odd (fun p => p ∣ s * t)
          (fun p => 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))).symm
        have hall : ∏ p ∈ S_odd, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) = 1 / C_prod := by
          rw [prod_congr rfl hfac, prod_inv_distrib, one_div]
        have hpos_div : 0 < ∏ p ∈ S_odd.filter (fun p => p ∣ s * t), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) :=
          prod_pos fun p hp => by
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
            linarith [div_pos (by norm_num : (0 : ℝ) < 1) (mul_pos (by linarith : (0 : ℝ) < p) (by linarith : (0 : ℝ) < p - 2))]
        have hinv_eq : (∏ p ∈ S_odd.filter (fun p => p ∣ s * t), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))))⁻¹ =
            ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
          rw [← prod_inv_distrib, filter_filter]
          refine prod_congr rfl fun p hp => ?_
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
          have h1 : 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) = ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
          rw [h1, inv_div]
        rw [← hinv_eq, ← hall, hsplit]
        field_simp [hpos_div.ne']
      exact h1.trans_eq (h2.trans h3)
    -- Bound error sum `∑_{D ⊆ S_odd, d D ≤ R} w D ≤ K_g * log(2R)` via `mult_sum_div_le`!
    have herr_sum : ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D ≤
        K_g * Real.log (2 * R) := by
      -- Map `D ↦ d D ∈ Icc 1 ⌊R⌋₊` injectively; `w D = g(d D) / (d D)` where `g(n) = ∏_{p ∣ n, p > 2} p/(p-2)`!
      let g : ℕ → ℝ := fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 2)
      have hg : IsBoundedMult g 3 := {
        map_zero := by simp [g]
        map_one := by simp [g]
        nonneg := fun n => by
          dsimp [g]; split_ifs
          · rfl
          · exact prod_nonneg fun p hp => by
              have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp hp).2; omega)
              exact div_nonneg (by linarith) (by linarith)
        map_mul_coprime := fun a b hcop => by
          dsimp [g]
          rcases eq_or_ne a 0 with rfl | ha0; simp
          rcases eq_or_ne b 0 with rfl | hb0; simp
          rw [if_neg (mul_ne_zero ha0 hb0), if_neg ha0, if_neg hb0]
          have hdisj : Disjoint (a.primeFactors.filter (fun p => 2 < p)) (b.primeFactors.filter (fun p => 2 < p)) :=
            Finset.disjoint_left.mpr fun p h1 h2 =>
              (Nat.mem_primeFactors.mp (mem_filter.mp h1).1).1.not_dvd_one
                (Nat.dvd_gcd (Nat.mem_primeFactors.mp (mem_filter.mp h1).1).2.1
                  (Nat.mem_primeFactors.mp (mem_filter.mp h2).1).2.1 |>.trans (by rw [hcop.gcd_eq_one]))
          rw [Nat.primeFactors_mul ha0 hb0, filter_union, prod_union hdisj]
        prime_pow_le := fun p a hpp ha => by
          dsimp [g]; rw [if_neg (pow_ne_zero a hpp.ne_zero), Nat.primeFactors_pow p (by omega), hpp.primeFactors]
          by_cases hp2 : 2 < p
          · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = {p} := by ext r; simp; rintro rfl; exact hp2
            rw [this, prod_singleton]
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
            rw [div_le_iff₀ (by linarith)]; linarith
          · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = ∅ := by ext r; simp; rintro rfl; omega
            rw [this, prod_empty]; norm_num
      }
      have hinj : Set.InjOn d ↑(S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q)) := by
        intro D₁ hD₁ D₂ hD₂ heq
        have hpf : ∀ D ⊆ S_odd, (d D).primeFactors = D := fun D hD => by
          induction D using Finset.induction_on with
          | empty => simp [d]
          | insert a s ha ih =>
            have hap := (mem_primesLE.mp (mem_filter.mp (hD (mem_insert_self a s))).1).2
            have hs_ne : (d s) ≠ 0 := (prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp (hD (mem_insert_of_mem hp))).1).2.pos).ne'
            simp only [d, prod_insert ha]
            rw [Nat.primeFactors_mul hap.ne_zero hs_ne, hap.primeFactors, ih (subset_trans (subset_insert a s) hD)]; simp
        rw [← hpf D₁ (mem_powerset.mp (mem_filter.mp hD₁).1),
            ← hpf D₂ (mem_powerset.mp (mem_filter.mp hD₂).1), heq]
      have hterm_eq : ∀ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
          w D = g (d D) / (d D : ℝ) := by
        intro D hD
        have hDS : D ⊆ S_odd := mem_powerset.mp (mem_filter.mp hD).1
        have hd0 : d D ≠ 0 := (prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp (hDS hp)).1).2.pos).ne'
        have hpf_aux : ∀ A ⊆ S_odd, (d A).primeFactors = A := fun A hA => by
          induction A using Finset.induction_on with
          | empty => simp [d]
          | insert a s ha ih =>
            have hap := (mem_primesLE.mp (mem_filter.mp (hA (mem_insert_self a s))).1).2
            have hs_ne : (d s) ≠ 0 := (prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp (hA (mem_insert_of_mem hp))).1).2.pos).ne'
            simp only [d, prod_insert ha]
            rw [Nat.primeFactors_mul hap.ne_zero hs_ne, hap.primeFactors, ih (subset_trans (subset_insert a s) hA)]; simp
        have hpf : (d D).primeFactors = D := hpf_aux D hDS
        have hfilt_D : D.filter (fun p => 2 < p) = D := filter_true_of_mem fun p hp => (mem_filter.mp (hDS hp)).2
        simp only [g, if_neg hd0, hpf, hfilt_D, w, d, Nat.cast_prod, ← prod_div_distrib]
        refine prod_congr rfl fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (hDS hp)).2
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
      have h2R : 2 ≤ 2 * R := by linarith
      have hdiv := mult_sum_div_le hg (by norm_num) h2R
      have hgp : ∑ p ∈ primesLE ⌊2 * R⌋₊, g p / p ≤ Real.log (Real.log (2 * R)) + C₂ + 6 := by
        have h1 : ∑ p ∈ primesLE ⌊2 * R⌋₊, g p / p ≤
            ∑ p ∈ primesLE ⌊2 * R⌋₊, (1 : ℝ) / p + 6 * ∑ p ∈ primesLE ⌊2 * R⌋₊, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun p hp => ?_
          have hpp := (mem_primesLE.mp hp).2
          dsimp [g]; rw [if_neg hpp.ne_zero, hpp.primeFactors]
          by_cases hp2 : 2 < p
          · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = {p} := by ext r; simp; rintro rfl; exact hp2
            rw [this, prod_singleton]
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
            have hsub : ((p : ℝ) / ((p : ℝ) - 2)) / p - 1 / p = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
              field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
            have hle : 2 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 * (1 / (p : ℝ) ^ 2) := by
              rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
            linarith
          · have : ({p} : Finset ℕ).filter (fun r => 2 < r) = ∅ := by ext r; simp; rintro rfl; omega
            rw [this, prod_empty]; linarith [show (0 : ℝ) ≤ 6 * (1 / (p : ℝ) ^ 2) by positivity]
        have hM := (abs_le.mp (hM2 (2 * R) h2R)).2
        have hsq := sum_prime_inv_sq_le ⌊2 * R⌋₊
        linarith
      calc ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D
          = ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), g (d D) / (d D : ℝ) :=
            sum_congr rfl hterm_eq
        _ = ∑ n ∈ (S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q)).image d, g n / (n : ℝ) :=
            (sum_image (f := fun n : ℕ => g n / (n : ℝ)) hinj).symm
        _ ≤ ∑ n ∈ Icc 1 ⌊2 * R⌋₊, g n / (n : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => div_nonneg (hg.nonneg n) (by positivity))
            obtain ⟨D, hD, rfl⟩ := mem_image.mp hn
            have hDS := mem_powerset.mp (mem_filter.mp hD).1
            exact mem_Icc.mpr ⟨prod_pos fun p hp => (mem_primesLE.mp (mem_filter.mp (hDS hp)).1).2.pos,
              Nat.le_floor (by linarith [(mem_filter.mp hD).2.1])⟩
        _ ≤ Real.exp (2 * 3) * Real.exp (Real.log (Real.log (2 * R)) + C₂ + 6) := hdiv.trans (by gcongr)
        _ = Real.exp (12 + C₂) * Real.log (2 * R) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (Real.log_pos (by linarith))]
            have h12 : Real.exp (2 * 3) * Real.exp 6 * Real.exp C₂ = Real.exp (12 + C₂) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
            rw [← h12]; ring
        _ ≤ K_g * Real.log (2 * R) := by rfl
    -- Combine `hS_swap`, `hinner_le`, `hmain_sum`, `herr_sum`!
    rw [hS_swap]
    have hstep1 : ∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q),
          w D * ∑ i ∈ (Icc 1 ⌊R / (d D : ℝ)⌋₊).filter (fun i => i.Coprime Q ∧ 2 ∣ i * Q₁),
            2 * (1 - (i : ℝ) / (R / (d D : ℝ))) ≤
        (R / 2) * (∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
          (∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D / (d D : ℝ)) +
        (2 : ℝ) ^ Q.primeFactors.card *
          (∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun D hD => ?_
      have hw_nn : 0 ≤ w D := prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
        exact div_nonneg (by norm_num) (by linarith)
      have h1 := mul_le_mul_of_nonneg_left (hinner_le D hD) hw_nn
      exact h1.trans_eq (by ring)
    have hQ_gt2_split : ∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) =
        (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), (1 - (1 : ℝ) / p)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) := by
      have hdisj : Disjoint (S_β.filter (fun p => 2 < p ∧ p ∣ s * t)) ((S_α \ S_β).filter (fun p => p ∣ t)) :=
        Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hu : Q.primeFactors.filter (fun p => 2 < p) =
          S_β.filter (fun p => 2 < p ∧ p ∣ s * t) ∪ (S_α \ S_β).filter (fun p => p ∣ t) := by
        rw [hQ_pf, filter_union]
        congr 1
        · ext p; simp; tauto
        · refine filter_true_of_mem fun p hp => ?_
          have hp_not := (Finset.mem_sdiff.mp (mem_filter.mp hp).1).2
          have hpp := (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2
          have h2β : 2 ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩
          have : p ≠ 2 := fun h => hp_not (h ▸ h2β)
          have := hpp.two_le; omega
      rw [hu, prod_union hdisj]
      congr 1; refine prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.pos
      field_simp [hp_pos.ne']
    have hmain_simpl : (R / 2) * (∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
          ((1 / C_prod) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2) =
        (R / (2 * C_prod)) *
          (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) := by
      rw [hQ_gt2_split]
      have hcomb : (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), (1 - (1 : ℝ) / p)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2) =
          ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      calc (R / 2) * ((∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), (1 - (1 : ℝ) / p)) *
              (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ))) *
            ((1 / C_prod) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2)
          = (R / (2 * C_prod)) *
            ((∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), (1 - (1 : ℝ) / p)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) := by ring
        _ = _ := by rw [hcomb]
    have hnn_Q : 0 ≤ (R / 2) * ∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p) :=
      mul_nonneg (by positivity) (prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
        linarith [one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ p)])
    calc _ ≤ (R / 2) * (∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
            (∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D / (d D : ℝ)) +
          (2 : ℝ) ^ Q.primeFactors.card *
            (∑ D ∈ S_odd.powerset.filter (fun D => (d D : ℝ) ≤ R ∧ (d D).Coprime Q), w D) := hstep1
      _ ≤ (R / 2) * (∏ p ∈ Q.primeFactors.filter (fun p => 2 < p), (1 - (1 : ℝ) / p)) *
            ((1 / C_prod) * ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2) +
          (2 : ℝ) ^ Q.primeFactors.card * (K_g * Real.log (2 * R)) :=
          add_le_add (mul_le_mul_of_nonneg_left hmain_sum hnn_Q) (mul_le_mul_of_nonneg_left herr_sum (by positivity))
      _ = (R / (2 * C_prod)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) +
          (2 : ℝ) ^ Q.primeFactors.card * K_g * Real.log (2 * R) := by rw [hmain_simpl]; ring
  -- Plug `hS_ub` into `hbound`: the main term cancels to EXACTLY `1`!
  -- And the error term is `(2 * C_prod / R) * 2^{ω(Q)} * K_g * log(2R) * ∏_{p ∣ Q₁, p > 2} (p-1)/(p-2) * ∏_{p ∣ Q₂} p/(p-1)`
  -- `≤ (2 * K_g / R) * 4^{ω(Q)} * log(2R)`? Wait: `(p-1)/(p-2) ≤ 2` for `p ≥ 3` and `p/(p-1) ≤ 3/2` for `p ≥ 3`,
  -- Wait: `2 * 2 = 4`! Let's use `3/2` for `p ≥ 5` so `2 * (3/2) = 3` (only `p = 3` has `(3-1)/(3-2) = 2`, a single factor of `2`!)!
  -- YES! For `p ≥ 5`, `(p-1)/(p-2) ≤ 4/3 < 3/2` and `p/(p-1) ≤ 5/4 < 3/2`!
  -- So `2^{ω(Q)} * (∏_{p ∣ Q₁, p > 2} (p-1)/(p-2)) * (∏_{p ∣ Q₂} p/(p-1)) ≤ 2 * 3^{ω(Q)}`!!
  have hprod_3 : (2 : ℝ) ^ Q.primeFactors.card *
      (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
      2 * (3 : ℝ) ^ Q.primeFactors.card := by
    have h1 : (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
        2 * (3 / 2 : ℝ) ^ Q.primeFactors.card := by
      have hsub_le : (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
          ∏ p ∈ Q.primeFactors, (if p = 3 then (2 : ℝ) else 3 / 2) := by
        have hdisj : Disjoint (S_β.filter (fun p => 2 < p ∧ p ∣ s * t)) ((S_α \ S_β).filter (fun p => p ∣ t)) :=
          Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        have hsub : S_β.filter (fun p => 2 < p ∧ p ∣ s * t) ∪ (S_α \ S_β).filter (fun p => p ∣ t) ⊆ Q.primeFactors := by
          rw [hQ_pf]; exact union_subset_union (fun p hp => by rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩) Subset.rfl
        calc _ ≤ (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), (if p = 3 then (2 : ℝ) else 3 / 2)) *
                (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (if p = 3 then (2 : ℝ) else 3 / 2)) := by
              refine mul_le_mul (prod_le_prod (fun p hp => by
                have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
                exact div_nonneg (by linarith) (by linarith)) (fun p hp => by
                have hp2 := (mem_filter.mp hp).2.1
                have hpp := (mem_primesLE.mp (mem_filter.mp hp).1).2
                split_ifs with h3
                · subst h3; norm_num
                · have hp5 : (5 : ℝ) ≤ p := by
                    have : 5 ≤ p := by
                      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
                      omega
                    exact_mod_cast this
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith))
                (prod_le_prod (fun p hp => by
                  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
                  exact div_nonneg (by linarith) (by linarith)) (fun p hp => by
                  have hpp := (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2
                  have hp_not := (Finset.mem_sdiff.mp (mem_filter.mp hp).1).2
                  have h2β : 2 ∈ S_β := mem_primesLE.mpr ⟨Nat.le_floor hβ, Nat.prime_two⟩
                  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpp.two_le; have : p ≠ 2 := fun h => hp_not (h ▸ h2β); omega)
                  split_ifs with h3
                  · subst h3; norm_num
                  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith))
                (prod_nonneg fun p hp => by
                  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
                  exact div_nonneg (by linarith) (by linarith))
                (prod_nonneg fun _ _ => by split_ifs <;> norm_num)
          _ = ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t) ∪ (S_α \ S_β).filter (fun p => p ∣ t),
                (if p = 3 then (2 : ℝ) else 3 / 2) := (prod_union hdisj).symm
          _ ≤ ∏ p ∈ Q.primeFactors, (if p = 3 then (2 : ℝ) else 3 / 2) := by
              rw [← prod_sdiff hsub]
              exact le_mul_of_one_le_left (prod_nonneg fun _ _ => by split_ifs <;> norm_num)
                (Finset.one_le_prod fun _ _ => by split_ifs <;> norm_num)
      refine hsub_le.trans ?_
      by_cases h3 : 3 ∈ Q.primeFactors
      · rw [← mul_prod_erase Q.primeFactors _ h3, if_pos rfl]
        have herase : ∏ p ∈ Q.primeFactors.erase 3, (if p = 3 then (2 : ℝ) else 3 / 2) =
            (3 / 2 : ℝ) ^ (Q.primeFactors.card - 1) := by
          rw [prod_congr rfl fun p hp => if_neg (mem_erase.mp hp).1, prod_const, card_erase_of_mem h3]
        rw [herase]
        have hpos : 1 ≤ Q.primeFactors.card := Finset.card_pos.mpr ⟨3, h3⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      · rw [prod_congr rfl fun p hp => if_neg (fun h : p = 3 => h3 (h ▸ hp)), prod_const]
        nlinarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) ^ Q.primeFactors.card by positivity]
    calc (2 : ℝ) ^ Q.primeFactors.card *
          (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))
        = (2 : ℝ) ^ Q.primeFactors.card *
          ((∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
           (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by ring
      _ ≤ (2 : ℝ) ^ Q.primeFactors.card * (2 * (3 / 2 : ℝ) ^ Q.primeFactors.card) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (3 : ℝ) ^ Q.primeFactors.card := by rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc, ← mul_pow]; norm_num
  -- Bound `(3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R ≤ ... / β` in both cases `R ≥ α^2` and `R ≥ 10^β`!
  have hQ_err : (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R ≤
      ((3 : ℝ) ^ (3 ^ 9 + 1) * 10 + (3 : ℝ) ^ 30 * 2000) * (1 / β) := by
    have hlog_nn : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
    have hlog_rpow : ∀ c : ℝ, 0 < c → Real.log (2 * R) ≤ (1 / c) * (2 * R) ^ c := fun c hc => by
      have h1 : Real.log ((2 * R) ^ c) ≤ (2 * R) ^ c := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_rpow (by linarith)] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith
    rcases le_or_gt (α ^ 2) R with hR_α2 | hR_lt_α2
    · -- Case 1: `R ≥ α^2`, so `Q ∣ s * t` with `s * t ≤ R^3`!
      have hst_le : (s * t : ℝ) ≤ R ^ 3 := by
        have hs_eq : (s : ℝ) = R * α := by
          have := (bracket_of_reduced (by linarith) (by linarith) hs ht hcop hq_eq).1
          rw [show R = (s : ℝ) / α from this]; field_simp [show α ≠ 0 by linarith]
        have ht_le_s : (t : ℝ) ≤ s := by
          have h1 : (1 : ℝ) ≤ (s : ℝ) / (t : ℝ) := by rw [← hq_eq, one_le_div (by linarith)]; exact hβα.le
          exact (one_le_div (by positivity)).mp h1
        have hα_le : α ^ 2 ≤ R := hR_α2
        calc (s * t : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
          _ = R ^ 2 * α ^ 2 := by rw [hs_eq]; ring
          _ ≤ R ^ 2 * R := by gcongr
          _ = R ^ 3 := by ring
      have hQ_le_st : Q ≤ s * t := by
        have hdvd : Q ∣ s * t := by
          have h1 : Q₁ ∣ s * t :=
            (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp =>
              Nat.mem_primeFactors.mpr ⟨(mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2, by positivity⟩).trans
              (Nat.prod_primeFactors_dvd (s * t))
          have h2 : Q₂ ∣ t :=
            (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp =>
              Nat.mem_primeFactors.mpr ⟨(mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2, (mem_filter.mp hp).2, by omega⟩).trans
              (Nat.prod_primeFactors_dvd t)
          have hcop12 : Q₁.Coprime Q₂ := Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
            have hpp := (mem_primesLE.mp (mem_filter.mp hp).1).2
            have hqp := (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hq).1).1).2
            exact (Nat.coprime_primes hpp hqp).mpr fun h => (Finset.mem_sdiff.mp (mem_filter.mp hq).1).2 (h ▸ (mem_filter.mp hp).1)
          exact hcop12.mul_dvd_of_dvd_of_dvd h1 (h2.trans (dvd_mul_left _ _))
        exact Nat.le_of_dvd (by positivity) hdvd
      have h3Q := three_pow_omega_le hQ_pos (by norm_num : 1 ≤ 9) (le_refl (3 ^ 9))
      have hQ_rpow : (Q : ℝ) ^ (1 / (9 : ℝ)) ≤ R ^ (1 / (3 : ℝ)) := by
        calc (Q : ℝ) ^ (1 / (9 : ℝ)) ≤ (R ^ 3) ^ (1 / (9 : ℝ)) :=
              Real.rpow_le_rpow (by positivity) ((Nat.cast_le.mpr hQ_le_st).trans (by push_cast; exact hst_le)) (by positivity)
          _ = R ^ (1 / (3 : ℝ)) := by rw [← Real.rpow_natCast R 3, ← Real.rpow_mul (by linarith)]; norm_num
      have hlog6 := hlog_rpow (1 / 6) (by norm_num)
      have h2_16 : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 3 / 2 := by
        have hpow : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 ≤ (3 / 2 : ℝ) ^ 6 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by norm_num) hpow
      have hR_inv_half : R ^ (-(1 / 2 : ℝ)) ≤ 1 / β := by
        have hβ2 : β ^ 2 ≤ R := (by nlinarith : β ^ 2 ≤ α ^ 2).trans hR_α2
        rw [Real.rpow_neg (by linarith), one_div β, inv_le_inv₀ (by positivity) (by linarith)]
        have htake := Real.rpow_le_rpow (by positivity) hβ2 (show 0 ≤ 1 / 2 by norm_num)
        rwa [← Real.rpow_natCast β 2, ← Real.rpow_mul (by linarith), show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at htake
      set C9 : ℝ := (3 : ℝ) ^ (3 ^ 9)
      have hC9_pos : 0 < C9 := by positivity
      have h1 : (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R ≤ C9 * 10 * (1 / β) := by
        have h3Q' : (3 : ℝ) ^ Q.primeFactors.card ≤ C9 * R ^ (1 / (3 : ℝ)) :=
          h3Q.trans (mul_le_mul_of_nonneg_left hQ_rpow hC9_pos.le)
        calc (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R
            ≤ (C9 * R ^ (1 / (3 : ℝ))) * ((1 / (1 / 6)) * ((2 * R) ^ (1 / 6 : ℝ))) / R := by gcongr
          _ = C9 * (6 * (2 : ℝ) ^ (1 / 6 : ℝ)) * (R ^ (1 / (3 : ℝ)) * R ^ (1 / 6 : ℝ) / R) := by
              rw [Real.mul_rpow (by norm_num) (by linarith)]
              exact (fun c : ℝ => by ring : ∀ c : ℝ, c * R ^ (1 / (3 : ℝ)) * (1 / (1 / 6) * ((2 : ℝ) ^ (1 / 6 : ℝ) * R ^ (1 / 6 : ℝ))) / R =
                c * (6 * (2 : ℝ) ^ (1 / 6 : ℝ)) * (R ^ (1 / (3 : ℝ)) * R ^ (1 / 6 : ℝ) / R)) C9
          _ ≤ C9 * 10 * (R ^ (-(1 / 2 : ℝ))) := by
              have hcomb : R ^ (1 / (3 : ℝ)) * R ^ (1 / 6 : ℝ) / R = R ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add (by linarith), div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]
                congr 1; norm_num
              rw [hcomb]; gcongr; linarith
          _ ≤ C9 * 10 * (1 / β) := by gcongr
      have hpow_le : C9 ≤ (3 : ℝ) ^ (3 ^ 9 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : C9 * 10 * (1 / β) ≤ (3 : ℝ) ^ (3 ^ 9 + 1) * 10 * (1 / β) := by gcongr
      have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ 30 * 2000 * (1 / β) := by positivity
      calc (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R
          ≤ C9 * 10 * (1 / β) := h1
        _ ≤ (3 : ℝ) ^ (3 ^ 9 + 1) * 10 * (1 / β) := h2
        _ ≤ (3 : ℝ) ^ (3 ^ 9 + 1) * 10 * (1 / β) + (3 : ℝ) ^ 30 * 2000 * (1 / β) := le_add_of_nonneg_right h3
        _ = ((3 : ℝ) ^ (3 ^ 9 + 1) * 10 + (3 : ℝ) ^ 30 * 2000) * (1 / β) := by rw [← add_mul]
    · -- Case 2: `R ≥ 10^β`!
      have hR_10 : (10 : ℝ) ^ β ≤ R := by
        rcases min_cases (α ^ 2) ((10 : ℝ) ^ β) with ⟨hm, _⟩ | ⟨hm, _⟩
        · linarith
        · linarith
      have hQ_card : Q.primeFactors.card ≤ Q₁.primeFactors.card + Q₂.primeFactors.card := by
        rw [Nat.primeFactors_mul (by omega) (by omega)]; exact card_union_le _ _
      have hQ₁_card : Q₁.primeFactors.card ≤ ⌊β⌋₊ / 2 + 2 := by
        have hsub : Q₁.primeFactors ⊆ S_β := fun p hp => by
          obtain ⟨q, hq, hpq⟩ := ((Nat.mem_primeFactors.mp hp).1.prime.dvd_finsetProd_iff (g := id)).mp (Nat.mem_primeFactors.mp hp).2.1
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hp).1 (mem_primesLE.mp (mem_filter.mp hq).1).2).mp hpq
          exact heq ▸ (mem_filter.mp hq).1
        exact (card_le_card hsub).trans (card_primesLE_le_half ⌊β⌋₊)
      have h3Q₁ : (3 : ℝ) ^ Q₁.primeFactors.card ≤ 9 * (3 : ℝ) ^ (β / 2) := by
        calc (3 : ℝ) ^ Q₁.primeFactors.card ≤ (3 : ℝ) ^ (⌊β⌋₊ / 2 + 2) := pow_le_pow_right₀ (by norm_num) hQ₁_card
          _ = 9 * (3 : ℝ) ^ ((⌊β⌋₊ / 2 : ℕ) : ℝ) := by rw [pow_add, Real.rpow_natCast]; ring
          _ ≤ 9 * (3 : ℝ) ^ (β / 2) := by
              gcongr
              · norm_num
              · have h1 : ((⌊β⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊β⌋₊ : ℝ) / 2 := by
                  have : 2 * (⌊β⌋₊ / 2) ≤ ⌊β⌋₊ := Nat.mul_div_le ⌊β⌋₊ 2
                  have : (2 : ℝ) * ((⌊β⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊β⌋₊ : ℝ) := by exact_mod_cast this
                  linarith
                exact h1.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by norm_num))
      have hQ₂_dvd_t : Q₂ ∣ t :=
        (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp =>
          Nat.mem_primeFactors.mpr ⟨(mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2, (mem_filter.mp hp).2, by omega⟩).trans
          (Nat.prod_primeFactors_dvd t)
      have h3Q₂ : (3 : ℝ) ^ Q₂.primeFactors.card ≤ (3 : ℝ) ^ 27 * (R * β) ^ (1 / 3 : ℝ) := by
        have hsub : Q₂.primeFactors ⊆ t.primeFactors := Nat.primeFactors_mono hQ₂_dvd_t (by omega)
        have h1 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (card_le_card hsub)).trans
          (three_pow_omega_le ht (by norm_num : 1 ≤ 3) (by norm_num : 3 ^ 3 ≤ 27))
        have ht_eq : (t : ℝ) = R * β := by
          have := (bracket_of_reduced (by linarith) (by linarith) hs ht hcop hq_eq).2
          rw [show R = (t : ℝ) / β from this]; field_simp [show β ≠ 0 by linarith]
        rwa [ht_eq] at h1
      have hlog12 := hlog_rpow (1 / 12) (by norm_num)
      have h2_12 : (2 : ℝ) ^ (1 / 12 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 12 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      -- `3^{β/2} / 10^{7β/12} ≤ (1/2)^β` since `3^6 * 2^{12} = 729 * 4096 = 2985984 < 10^7`!
      have hdecay : (3 : ℝ) ^ (β / 2) * R ^ (-(7 / 12 : ℝ)) ≤ (1 / 2 : ℝ) ^ β := by
        have hR7 : R ^ (-(7 / 12 : ℝ)) ≤ ((10 : ℝ) ^ β) ^ (-(7 / 12 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hR_10 (by norm_num)
        have hbase : (3 : ℝ) ^ (1 / 2 : ℝ) * (10 : ℝ) ^ (-(7 / 12 : ℝ)) ≤ 1 / 2 := by
          have hpow : ((3 : ℝ) ^ (1 / 2 : ℝ) * (10 : ℝ) ^ (-(7 / 12 : ℝ))) ^ 12 ≤ (1 / 2 : ℝ) ^ 12 := by
            rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by norm_num) hpow
        calc (3 : ℝ) ^ (β / 2) * R ^ (-(7 / 12 : ℝ))
            ≤ (3 : ℝ) ^ (β / 2) * ((10 : ℝ) ^ β) ^ (-(7 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hR7 (by positivity)
          _ = ((3 : ℝ) ^ (1 / 2 : ℝ) * (10 : ℝ) ^ (-(7 / 12 : ℝ))) ^ β := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
              congr 1 <;> (congr 1; ring)
          _ ≤ (1 / 2 : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hbase (by linarith)
      -- `β^{1/3} * (1/2)^β ≤ 8 / β`, i.e., `β^{4/3} ≤ 8 * 2^β` (follows from `β^2 ≤ 8 * 2^β`!)
      have hβ_decay : β ^ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ β ≤ 8 / β := by
        have hβ2 : β ^ 2 ≤ 8 * (2 : ℝ) ^ β := by
          have hexp : (2 : ℝ) ^ β = Real.exp (β * Real.log 2) := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
          rw [hexp]
          have hsq : (β * Real.log 2) ^ 2 / 2 ≤ Real.exp (β * Real.log 2) := by
            have hbl_nn : 0 ≤ β * Real.log 2 := by positivity
            have := Real.sum_le_exp_of_nonneg hbl_nn 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
            norm_num at this; linarith
          have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h1 : (β / 2) ^ 2 ≤ (β * Real.log 2) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
          nlinarith
        have hβ13 : β ^ (1 / 3 : ℝ) ≤ β := by
          conv_rhs => rw [← Real.rpow_one β]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [one_div (2 : ℝ), Real.inv_rpow (by norm_num), mul_inv_le_iff₀ (by positivity)]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) β]
      have h1 : (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R ≤ (3 : ℝ) ^ 30 * 2000 * (1 / β) := by
        have h3Q_split : (3 : ℝ) ^ Q.primeFactors.card ≤ (3 : ℝ) ^ Q₁.primeFactors.card * (3 : ℝ) ^ Q₂.primeFactors.card := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hQ_card
        calc (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R
            ≤ ((3 : ℝ) ^ Q₁.primeFactors.card * (3 : ℝ) ^ Q₂.primeFactors.card) *
                ((1 / (1 / 12)) * ((2 * R) ^ (1 / 12 : ℝ))) / R := by gcongr
          _ ≤ ((9 * (3 : ℝ) ^ (β / 2)) * ((3 : ℝ) ^ 27 * (R * β) ^ (1 / 3 : ℝ))) *
                (12 * ((2 : ℝ) ^ (1 / 12 : ℝ) * R ^ (1 / 12 : ℝ))) / R := by
              rw [Real.mul_rpow (by norm_num) (by linarith)]
              have h12 : (1 : ℝ) / (1 / 12) = 12 := by norm_num
              rw [h12]; gcongr
          _ ≤ (9 * (3 : ℝ) ^ 27 * 24) * (β ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (β / 2) * R ^ (-(7 / 12 : ℝ)))) := by
              rw [Real.mul_rpow (by linarith) (by linarith)]
              have hRcomb : R ^ (1 / 3 : ℝ) * R ^ (1 / 12 : ℝ) / R = R ^ (-(7 / 12 : ℝ)) := by
                rw [← Real.rpow_add (by linarith), div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]
                congr 1; norm_num
              have hrew : 9 * (3 : ℝ) ^ (β / 2) * ((3 : ℝ) ^ 27 * (R ^ (1 / 3 : ℝ) * β ^ (1 / 3 : ℝ))) *
                  (12 * ((2 : ℝ) ^ (1 / 12 : ℝ) * R ^ (1 / 12 : ℝ))) / R =
                  (9 * (3 : ℝ) ^ 27 * (12 * (2 : ℝ) ^ (1 / 12 : ℝ))) *
                    (β ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (β / 2) * (R ^ (1 / 3 : ℝ) * R ^ (1 / 12 : ℝ) / R))) := by ring
              rw [hrew, hRcomb]
              gcongr; linarith
          _ ≤ (9 * (3 : ℝ) ^ 27 * 24) * (β ^ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ β) := by gcongr
          _ ≤ (9 * (3 : ℝ) ^ 27 * 24) * (8 / β) := by gcongr
          _ ≤ (3 : ℝ) ^ 30 * 2000 * (1 / β) := by
              rw [show 9 * (3 : ℝ) ^ 27 * 24 * (8 / β) = (9 * (3 : ℝ) ^ 27 * 192) * (1 / β) by ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (9 : ℝ) * 3 ^ 27 * 192 = 3 ^ 29 * 192 := by ring
                _ ≤ 3 ^ 29 * (3 * 2000) := by gcongr; norm_num
                _ = 3 ^ 30 * 2000 := by ring
      calc (3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R
          ≤ (3 : ℝ) ^ 30 * 2000 * (1 / β) := h1
        _ ≤ (3 : ℝ) ^ (3 ^ 9 + 1) * 10 * (1 / β) + (3 : ℝ) ^ 30 * 2000 * (1 / β) :=
            le_add_of_nonneg_left (by positivity)
        _ = ((3 : ℝ) ^ (3 ^ 9 + 1) * 10 + (3 : ℝ) ^ 30 * 2000) * (1 / β) := by rw [← add_mul]
  -- Finish combining `hbound`, `hS_ub`, `hprod_3`, `hQ_err`, `hinv`!
  have hC_pos : 0 < C_prod := prod_pos fun p hp => by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    have h1 : (2 : ℝ) / p ≤ 2 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact div_pos (by linarith) (sq_pos_of_pos (by linarith [one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ p)]))
  have hC_le1 : C_prod ≤ 1 := prod_C_le_one _
  have hcancel1 :
      (2 * C_prod * ((R / (2 * C_prod)) *
        (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ))) / R) *
      (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
    have h1 : (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    have h2 : (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    have h3 : (2 * C_prod * (R / (2 * C_prod)) / R) = 1 := by field_simp [hC_pos.ne', show R ≠ 0 by linarith]
    calc _ = (2 * C_prod * (R / (2 * C_prod)) / R) *
            ((∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
             (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            ((∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) *
             (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by ring
      _ = 1 * 1 * 1 := by rw [h3, h1, h2]
      _ = 1 := by norm_num
  have hnn_p1 : 0 ≤ ∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
      exact div_nonneg (by linarith) (by linarith)
  have hnn_p2 : 0 ≤ ∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le
      exact div_nonneg (by linarith) (by linarith)
  have hmain_bound : (2 * C_prod * S_sum / R) *
      (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
      1 + K_big * (1 / β) := by
    have hstep : (2 * C_prod * S_sum / R) *
        (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) ≤
        1 + (2 * C_prod * K_g * Real.log (2 * R) / R) *
        ((2 : ℝ) ^ Q.primeFactors.card *
          (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_ub (by positivity : 0 ≤ 2 * C_prod)) (by linarith : 0 ≤ R))
        hnn_p1) hnn_p2
      refine hmul.trans_eq ?_
      have hsplit : (2 * C_prod * ((R / (2 * C_prod)) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ)) +
            (2 : ℝ) ^ Q.primeFactors.card * K_g * Real.log (2 * R)) / R) *
          (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1)) =
          ((2 * C_prod * ((R / (2 * C_prod)) *
              (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
              (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), ((p : ℝ) - 1) / (p : ℝ))) / R) *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) +
          (2 * C_prod * K_g * Real.log (2 * R) / R) *
          ((2 : ℝ) ^ Q.primeFactors.card *
            (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) := by ring
      rw [hsplit, hcancel1]
    refine hstep.trans ?_
    have h1 : (2 * C_prod * K_g * Real.log (2 * R) / R) *
        ((2 : ℝ) ^ Q.primeFactors.card *
          (∏ p ∈ S_β.filter (fun p => 2 < p ∧ p ∣ s * t), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ (S_α \ S_β).filter (fun p => p ∣ t), (p : ℝ) / ((p : ℝ) - 1))) ≤
        (2 * 1 * K_g * Real.log (2 * R) / R) * (2 * (3 : ℝ) ^ Q.primeFactors.card) := by
      refine mul_le_mul ?_ hprod_3
        (mul_nonneg (mul_nonneg (by positivity) hnn_p1) hnn_p2)
        (div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by linarith))
      gcongr; exact Real.log_nonneg (by linarith)
    have h2 : (2 * 1 * K_g * Real.log (2 * R) / R) * (2 * (3 : ℝ) ^ Q.primeFactors.card) =
        4 * K_g * ((3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R) := by ring
    have h3 : 4 * K_g * ((3 : ℝ) ^ Q.primeFactors.card * Real.log (2 * R) / R) ≤ K_big * (1 / β) := by
      calc _ ≤ 4 * K_g * (((3 : ℝ) ^ (3 ^ 9 + 1) * 10 + (3 : ℝ) ^ 30 * 2000) * (1 / β)) :=
            mul_le_mul_of_nonneg_left hQ_err (by positivity)
        _ = (4 * K_g * ((3 : ℝ) ^ (3 ^ 9 + 1) * 10 + (3 : ℝ) ^ 30 * 2000)) * (1 / β) := by rw [← mul_assoc]
        _ ≤ K_big * (1 / β) := by
            gcongr
            have hR := le_max_right C_m (2 * K_g * (3 : ℝ) ^ (3 ^ 9 + 1) * 20 + 2 * K_g * (3 : ℝ) ^ 30 * 4000)
            have heq : 4 * K_g * ((3 : ℝ) ^ (3 ^ 9 + 1) * 10 + (3 : ℝ) ^ 30 * 2000) =
                2 * K_g * (3 : ℝ) ^ (3 ^ 9 + 1) * 20 + 2 * K_g * (3 : ℝ) ^ 30 * 4000 := by
              generalize (3 : ℝ) ^ (3 ^ 9 + 1) = X; ring
            exact heq.le.trans hR
    linarith
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hterm2 : (if α / β < R then (1 / (α / β)) * (∏ p ∈ S_β, (1 - (1 : ℝ) / p))⁻¹ else 0) ≤
      K_big * (Real.log (2 * β) / (α / β)) := by
    split_ifs
    · have h1 := hinv β hβ
      have h2 : C_m ≤ K_big := le_max_left _ _
      have hlog_nn : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
      calc (1 / (α / β)) * (∏ p ∈ S_β, (1 - (1 : ℝ) / p))⁻¹
          ≤ (1 / (α / β)) * (C_m * Real.log (2 * β)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_m * (Real.log (2 * β) / (α / β)) := by ring
        _ ≤ K_big * (Real.log (2 * β) / (α / β)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    · have : 0 ≤ Real.log (2 * β) := Real.log_nonneg (by linarith)
      positivity
  linarith [hbound]

set_option maxHeartbeats 800000 in
/-- **Lemma 2.11 (`lem:overlap estimate for rational ratios of typical rationals`)**:
Uniformly for `α > β ≥ 2`, `α/β ∈ ℚ \ ℕ`, and `R = [α, β] > 1`:
1. If `L(α/β; R) ≤ 1`, then `L / (κ(α)κ(β)) ≤ C * (1 + log(2β) / (α/β))`.
2. If `L(α/β; R) > 1`, then there exists `i : ℕ` with `z = 2^i` such that
   `L(α/β; z) > 1`, `R < 2 * z`, and
   `L / (κ(α)κ(β)) ≤ C * (log(2z) / log(2R) + log(2β) / (α/β))`. -/
theorem overlap_rational_typical :
    ∃ C > 0, ∀ {α β : ℝ}, 2 ≤ β → β < α → RatioRat α β → (∀ k : ℕ, α ≠ (k : ℝ) * β) →
      1 < bracket α β →
      ∃ L : ℝ, Tendsto (fun T => PT T (NSet α ∩ NSet β)) atTop (nhds L) ∧
        (LReal α β (bracket α β) ≤ 1 →
          L / (kappa α * kappa β) ≤ C * (1 + Real.log (2 * β) / (α / β))) ∧
        (1 < LReal α β (bracket α β) →
          ∃ i : ℕ, 1 < LReal α β ((2 : ℝ) ^ i) ∧ bracket α β < 2 * (2 : ℝ) ^ i ∧
            L / (kappa α * kappa β) ≤ C * (Real.log (2 * (2 : ℝ) ^ i) / Real.log (2 * bracket α β) +
              Real.log (2 * β) / (α / β))) := by
  obtain ⟨C₀, hC₀_pos, hcrude⟩ := overlap_rational_crude
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_sum_inv_p
  set K : ℝ := C₀ * Real.exp (1 + 2 * C₂ + 2 * Real.log 2 + 2)
  refine ⟨K, by positivity, fun {α β} hβ hβα hrat hnotN hR1 => ?_⟩
  obtain ⟨L, hTend, hL⟩ := hcrude hβ hβα hrat hnotN hR1
  set R := bracket α β
  have hK_ge : C₀ * Real.exp 1 ≤ K := by
    simp only [K]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_pos.le
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hK_ge_C₀ : C₀ ≤ K := (le_mul_of_one_le_right hC₀_pos.le (Real.one_le_exp (by norm_num))).trans hK_ge
  have hlog_nn : 0 ≤ Real.log (2 * β) / (α / β) := div_nonneg (Real.log_nonneg (by linarith)) (div_nonneg (by linarith) (by linarith))
  refine ⟨L, hTend, ?_, ?_⟩
  · -- Part 1: `LReal α β R ≤ 1`
    intro hLle1
    have hexp : Real.exp (LReal α β R) ≤ Real.exp 1 := Real.exp_le_exp.mpr hLle1
    calc L / (kappa α * kappa β)
        ≤ C₀ * (Real.exp (LReal α β R) + Real.log (2 * β) / (α / β)) := hL
      _ ≤ C₀ * (Real.exp 1 + Real.log (2 * β) / (α / β)) := by gcongr
      _ = C₀ * Real.exp 1 * 1 + C₀ * (Real.log (2 * β) / (α / β)) := by ring
      _ ≤ K * 1 + K * (Real.log (2 * β) / (α / β)) := add_le_add (by linarith) (mul_le_mul_of_nonneg_right hK_ge_C₀ hlog_nn)
      _ = K * (1 + Real.log (2 * β) / (α / β)) := by ring
  · -- Part 2: `1 < LReal α β R`
    intro hLgt1
    obtain ⟨q, hq⟩ := hrat
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos (by linarith) (by linarith)
      exact_mod_cast this
    have hLReal_eq : ∀ u : ℝ, LReal α β u = LRat q u := fun u => by
      have hex : ∃ r : ℚ, (r : ℝ) = α / β := ⟨q, hq⟩
      simp only [LReal, dif_pos hex]
      have hch : (hex.choose : ℝ) = (q : ℝ) := hex.choose_spec.trans hq.symm
      rw [Rat.cast_injective hch]
    have hL_anti : ∀ {u v : ℝ}, u ≤ v → LReal α β v ≤ LReal α β u := fun {u v} huv => by
      rw [hLReal_eq, hLReal_eq]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, lt_of_le_of_lt huv (mem_filter.mp hp).2⟩)
        (fun p _ _ => by positivity)
    -- Find largest `i : ℕ` with `1 < LReal α β (2^i)`:
    set M := (ratPrimeFactors q).sup id
    set I_set := (Icc 0 M).filter fun i : ℕ => 1 < LReal α β ((2 : ℝ) ^ i)
    have h0_mem : 0 ∈ I_set := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, ?_⟩
      rw [pow_zero]
      exact lt_of_lt_of_le hLgt1 (hL_anti hR1.le)
    set i := I_set.max' ⟨0, h0_mem⟩
    have hi_mem : i ∈ I_set := max'_mem I_set ⟨0, h0_mem⟩
    have hi_gt1 : 1 < LReal α β ((2 : ℝ) ^ i) := (mem_filter.mp hi_mem).2
    have hi_succ_le1 : LReal α β (2 * (2 : ℝ) ^ i) ≤ 1 := by
      have h2i : 2 * (2 : ℝ) ^ i = (2 : ℝ) ^ (i + 1) := by ring
      rw [h2i]
      by_cases hleM : i + 1 ≤ M
      · by_contra hgt; push Not at hgt
        have hmem : i + 1 ∈ I_set := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hleM⟩, hgt⟩
        have := le_max' I_set (i + 1) hmem
        omega
      · rw [hLReal_eq]
        have hemp : (ratPrimeFactors q).filter (fun p : ℕ => (2 : ℝ) ^ (i + 1) < (p : ℝ)) = ∅ := by
          ext p; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
          intro hp
          have hpM : p ≤ M := le_sup (f := id) hp
          have hpow : M < 2 ^ (i + 1) := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self.le)
          have : p ≤ 2 ^ (i + 1) := hpM.trans hpow.le
          exact_mod_cast this
        rw [LRat, hemp, sum_empty]; norm_num
    set z : ℝ := (2 : ℝ) ^ i
    have hz1 : 1 ≤ z := one_le_pow₀ (by norm_num)
    have hR_lt_2z : R < 2 * z := by
      by_contra hle; push Not at hle
      have := hL_anti hle
      linarith
    refine ⟨i, hi_gt1, hR_lt_2z, ?_⟩
    -- Bound `LReal α β R ≤ ∑_{R < p ≤ 2z} 1/p + LReal α β (2z) ≤ ∑_{R < p ≤ 2z} 1/p + 1`:
    have hL_split : LReal α β R ≤
        (∑ p ∈ (primesLE ⌊2 * z⌋₊).filter (fun p : ℕ => R < (p : ℝ)), (1 : ℝ) / p) + 1 := by
      rw [hLReal_eq]
      have h1 : LRat q R ≤ ∑ p ∈ (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * z), (1 : ℝ) / p +
          LRat q (2 * z) := by
        simp only [LRat]
        have hunion : (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ)) ⊆
            (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * z) ∪
            (ratPrimeFactors q).filter (fun p : ℕ => 2 * z < (p : ℝ)) := by
          intro p hp
          rw [mem_filter] at hp
          by_cases hle : (p : ℝ) ≤ 2 * z
          · exact mem_union_left _ (mem_filter.mpr ⟨hp.1, hp.2, hle⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hp.1, lt_of_not_ge hle⟩)
        calc ∑ p ∈ (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ)), (1 : ℝ) / p
            ≤ ∑ p ∈ (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * z) ∪
                (ratPrimeFactors q).filter (fun p : ℕ => 2 * z < (p : ℝ)), (1 : ℝ) / p :=
              sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity
          _ ≤ _ := by
              have hdisj : Disjoint ((ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * z))
                  ((ratPrimeFactors q).filter (fun p : ℕ => 2 * z < (p : ℝ))) :=
                Finset.disjoint_left.mpr fun p h1 h2 => by linarith [(mem_filter.mp h1).2.2, (mem_filter.mp h2).2]
              rw [sum_union hdisj]
      have hsub : (ratPrimeFactors q).filter (fun p : ℕ => R < (p : ℝ) ∧ (p : ℝ) ≤ 2 * z) ⊆
          (primesLE ⌊2 * z⌋₊).filter (fun p : ℕ => R < (p : ℝ)) := fun p hp => by
        rw [mem_filter] at hp
        have hpp := ((mem_ratPrimeFactors_iff hq_pos).mp hp.1).1
        exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨Nat.le_floor hp.2.2, hpp⟩, hp.2.1⟩
      have h2 := sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => (1 : ℝ) / p) (fun _ _ _ => by positivity)
      rw [hLReal_eq] at hi_succ_le1
      linarith
    -- Bound `∑_{R < p ≤ 2z} 1/p ≤ log(log(2z) / log(2R)) + 2*C₂ + 2*log 2 + 2` via `mertens_sum_inv_p`:
    have hsum_R_2z : ∑ p ∈ (primesLE ⌊2 * z⌋₊).filter (fun p : ℕ => R < (p : ℝ)), (1 : ℝ) / p ≤
        Real.log (Real.log (2 * z) / Real.log (2 * R)) + 2 * C₂ + 2 * Real.log 2 + 2 := by
      have hlog2z_pos : 0 < Real.log (2 * z) := Real.log_pos (by linarith)
      have hlog2R_pos : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
      rcases le_or_gt 2 R with hR2 | hRlt2
      · have hsub : (primesLE ⌊2 * z⌋₊).filter (fun p : ℕ => R < (p : ℝ)) = primesLE ⌊2 * z⌋₊ \ primesLE ⌊R⌋₊ := by
          ext p; simp only [mem_filter, Finset.mem_sdiff, mem_primesLE]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨⟨h1, h2⟩, fun h => by linarith [(Nat.cast_le.mpr h.1).trans (Nat.floor_le (by linarith))]⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨⟨h1, h2⟩, ?_⟩
            by_contra hle; push Not at hle
            exact h3 ⟨Nat.le_floor hle, h2⟩
        rw [hsub]
        have hle_set : primesLE ⌊R⌋₊ ⊆ primesLE ⌊2 * z⌋₊ := fun p hp =>
          mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans (Nat.floor_mono hR_lt_2z.le), (mem_primesLE.mp hp).2⟩
        have hdiff : ∑ p ∈ primesLE ⌊2 * z⌋₊ \ primesLE ⌊R⌋₊, (1 : ℝ) / p =
            ∑ p ∈ primesLE ⌊2 * z⌋₊, (1 : ℝ) / p - ∑ p ∈ primesLE ⌊R⌋₊, (1 : ℝ) / p := by
          have := sum_sdiff hle_set (f := fun p : ℕ => (1 : ℝ) / p); linarith
        rw [hdiff]
        have hm1 := (abs_le.mp (hM2 (2 * z) (by linarith))).2
        have hm2 := (abs_le.mp (hM2 R hR2)).1
        have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
        have hlog2R_le : Real.log (2 * R) ≤ 2 * Real.log R := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          linarith [Real.log_le_log (by norm_num) hR2]
        have hlog_div : Real.log (Real.log (2 * z)) - Real.log (Real.log R) ≤
            Real.log (Real.log (2 * z) / Real.log (2 * R)) + Real.log 2 := by
          rw [← Real.log_div hlog2z_pos.ne' hlogR_pos.ne', ← Real.log_mul (div_pos hlog2z_pos hlog2R_pos).ne' (by norm_num)]
          refine Real.log_le_log (div_pos hlog2z_pos hlogR_pos) ?_
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hlogR_pos hlog2R_pos]
          nlinarith
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · -- `1 < R < 2`:
        have hle_all : ∑ p ∈ (primesLE ⌊2 * z⌋₊).filter (fun p : ℕ => R < (p : ℝ)), (1 : ℝ) / p ≤
            ∑ p ∈ primesLE ⌊4 * z⌋₊, (1 : ℝ) / p :=
          sum_le_sum_of_subset_of_nonneg (fun p hp => mem_primesLE.mpr
            ⟨(mem_primesLE.mp (mem_filter.mp hp).1).1.trans (Nat.floor_mono (by linarith)),
             (mem_primesLE.mp (mem_filter.mp hp).1).2⟩) (fun _ _ _ => by positivity)
        have hm1 := (abs_le.mp (hM2 (4 * z) (by linarith))).2
        have hlog4z : Real.log (4 * z) ≤ 2 * Real.log (2 * z) := by
          rw [show 4 * z = 2 * (2 * z) by ring, Real.log_mul (by norm_num) (by linarith)]
          linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 * z by linarith)]
        have hlog2R_lt : Real.log (2 * R) ≤ 2 := by
          have : Real.log (2 * R) ≤ Real.log 4 := Real.log_le_log (by linarith) (by linarith)
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_two_lt_d9]
        have hlog_comp : Real.log (Real.log (4 * z)) ≤
            Real.log (Real.log (2 * z) / Real.log (2 * R)) + 2 * Real.log 2 := by
          have h4z_pos : 0 < Real.log (4 * z) := Real.log_pos (by linarith)
          have h1 : Real.log (Real.log (4 * z)) ≤ Real.log (2 * Real.log (2 * z)) :=
            Real.log_le_log h4z_pos hlog4z
          have h2 : Real.log (2 * Real.log (2 * z)) ≤ Real.log (4 * (Real.log (2 * z) / Real.log (2 * R))) := by
            refine Real.log_le_log (by positivity) ?_
            rw [mul_div_assoc', le_div_iff₀ hlog2R_pos]; nlinarith
          have h3 : Real.log (4 * (Real.log (2 * z) / Real.log (2 * R))) =
              2 * Real.log 2 + Real.log (Real.log (2 * z) / Real.log (2 * R)) := by
            rw [Real.log_mul (by norm_num) (div_pos hlog2z_pos hlog2R_pos).ne',
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
          linarith
        linarith
    have hexp_bound : Real.exp (LReal α β R) ≤
        Real.exp (1 + 2 * C₂ + 2 * Real.log 2 + 2) * (Real.log (2 * z) / Real.log (2 * R)) := by
      have hpos_rat : 0 < Real.log (2 * z) / Real.log (2 * R) :=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      calc Real.exp (LReal α β R)
          ≤ Real.exp (Real.log (Real.log (2 * z) / Real.log (2 * R)) + (1 + 2 * C₂ + 2 * Real.log 2 + 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 + 2 * C₂ + 2 * Real.log 2 + 2) * (Real.log (2 * z) / Real.log (2 * R)) := by
            rw [Real.exp_add, Real.exp_log hpos_rat, mul_comm]
    calc L / (kappa α * kappa β)
        ≤ C₀ * (Real.exp (LReal α β R) + Real.log (2 * β) / (α / β)) := hL
      _ ≤ C₀ * (Real.exp (1 + 2 * C₂ + 2 * Real.log 2 + 2) * (Real.log (2 * z) / Real.log (2 * R)) +
            Real.log (2 * β) / (α / β)) := by gcongr
      _ = K * (Real.log (2 * z) / Real.log (2 * R)) + C₀ * (Real.log (2 * β) / (α / β)) := by simp only [K]; ring
      _ ≤ K * (Real.log (2 * z) / Real.log (2 * R)) + K * (Real.log (2 * β) / (α / β)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_ge_C₀ hlog_nn)
      _ = K * (Real.log (2 * z) / Real.log (2 * R) + Real.log (2 * β) / (α / β)) := by ring

end Erdos143
