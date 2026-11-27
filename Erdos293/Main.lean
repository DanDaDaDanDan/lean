import Erdos293.Defs
import Erdos293.Semipractical
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Nat Real

namespace Erdos293

/-!
# Erdős Problem #293: Optimal Doubly-Exponential Bounds for `v(k)`

Following Bloom & van Doorn (2026) and van Doorn & Tang (2025/2026), we prove:
1. `lem_aux`: Every rational `a / b` with `1 ≤ a`, `a ^ 2 ≤ b` (for `b` sufficiently large)
   is a sum of `O(log log b)` unit fractions (with multiplicity).
2. `short_egyptian` (Theorem 1 / Erdős #304): Every `a / b ∈ (0, 1)` (`b ≥ 3`) is a sum of
   `O(log log b)` distinct unit fractions.
3. `occurs_in_short_rep`: Every `b ≥ 2` occurs as a denominator in some representation of `1`
   as a sum of `O(log log b)` distinct unit fractions.
4. `erdos_293_lower`: `∃ c > 0, ∀ᶠ k in Filter.atTop, Real.exp (Real.exp (c * k)) ≤ (v k : ℝ)`
   and `c * k ≤ Real.log (Real.log (v k))`.
5. `erdos_293`: Combined upper and lower bounds `log (log (v k)) ≍ k`.
-/

/-! ### Part 1: Small-Numerator Representation (`lem-aux`) -/

/-- Base-`B` expansion converts any `m < B ^ k` into a multiset of at most `k * K` positive
unit fractions summing to `m / (scale * N * B ^ k)`, given `∀ x ∈ [1, B], IsSemipractical N K x`. -/
private lemma base_B_multiset {N K B scale : ℕ}
    (hN : 0 < N) (hB : 2 ≤ B) (hscale : 0 < scale)
    (hsemi : ∀ x ∈ Icc 1 B, IsSemipractical N K x) :
    ∀ (k m : ℕ), m < B ^ k →
      ∃ M : Multiset ℕ, M.card ≤ k * K ∧ (∀ x ∈ M, 0 < x) ∧
        (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = (m : ℚ) / (scale * N * B ^ k : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    exact ⟨0, by simp, fun _ h => absurd h (Multiset.notMem_zero _), by simp⟩
  | succ k ih =>
    intro m hm
    have hB_pos : 0 < B := by omega
    set q := m / B
    set r := m % B
    have hq_lt : q < B ^ k := by
      have : q * B < B ^ k * B := by
        calc q * B ≤ m := Nat.div_mul_le_self m B
          _ < B ^ (k + 1) := hm
          _ = B ^ k * B := pow_succ B k
      exact (Nat.mul_lt_mul_right hB_pos).mp this
    have hr_lt : r < B := Nat.mod_lt m hB_pos
    have hm_eq : m = q * B + r := by
      dsimp only [q, r]
      rw [mul_comm]
      exact (Nat.div_add_mod m B).symm
    obtain ⟨Mq, hMq_card, hMq_pos, hMq_sum⟩ := ih q hq_lt
    -- Convert r / (scale * N * B ^ (k + 1)) into a multiset Mr of size ≤ K.
    have hMr : ∃ Mr : Multiset ℕ, Mr.card ≤ K ∧ (∀ x ∈ Mr, 0 < x) ∧
        (Mr.map (fun x : ℕ => (1 : ℚ) / x)).sum = (r : ℚ) / (scale * N * B ^ (k + 1) : ℕ) := by
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · refine ⟨0, Nat.zero_le K, fun _ h => absurd h (Multiset.notMem_zero _), ?_⟩
        rw [hr0]; simp
      · have hr_mem : r ∈ Icc 1 B := mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr_ne, le_of_lt hr_lt⟩
        obtain ⟨L, hL_len, hL_mem, hL_sum⟩ := hsemi r hr_mem
        let Mr : Multiset ℕ := (L.map (fun p : ℕ × ℕ => p.2 * (N / p.1) * scale * B ^ (k + 1)) : List ℕ)
        refine ⟨Mr, ?_, ?_, ?_⟩
        · dsimp only [Mr]; rw [Multiset.coe_card, List.length_map]; exact hL_len
        · intro x hx
          dsimp only [Mr] at hx
          rw [Multiset.mem_coe, List.mem_map] at hx
          obtain ⟨p, hpL, rfl⟩ := hx
          obtain ⟨hdvd, hp1, hp2⟩ := hL_mem p hpL
          have hNu_pos : 0 < N / p.1 := Nat.div_pos (Nat.le_of_dvd hN hdvd) hp1
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp2 hNu_pos) hscale) (pow_pos hB_pos _)
        · dsimp only [Mr]
          rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
          have hterm : ∀ p ∈ L,
              ((1 : ℚ) / (p.2 * (N / p.1) * scale * B ^ (k + 1) : ℕ)) =
              ((p.1 : ℚ) / p.2) / (scale * N * B ^ (k + 1) : ℕ) := by
            intro p hpL
            obtain ⟨hdvd, hp1, hp2⟩ := hL_mem p hpL
            have hN_eq : (p.1 : ℚ) * (N / p.1 : ℕ) = (N : ℚ) := by
              exact_mod_cast Nat.mul_div_cancel' hdvd
            have hNu_pos : 0 < N / p.1 := Nat.div_pos (Nat.le_of_dvd hN hdvd) hp1
            have hp1Q : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hp1.ne'
            have hp2Q : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp2.ne'
            have hNuQ : ((N / p.1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hNu_pos.ne'
            have hscQ : (scale : ℚ) ≠ 0 := by exact_mod_cast hscale.ne'
            have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
            have hBkQ : ((B ^ (k + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos hB_pos (k + 1)).ne'
            push_cast
            field_simp [hp1Q, hp2Q, hNuQ, hscQ, hNQ, hBkQ]
            rw [← hN_eq]
            ring
          have hmap_eq : L.map (Function.comp (fun x : ℕ => (1 : ℚ) / x)
              (fun p : ℕ × ℕ => p.2 * (N / p.1) * scale * B ^ (k + 1))) =
              L.map (fun p : ℕ × ℕ => ((p.1 : ℚ) / p.2) / (scale * N * B ^ (k + 1) : ℕ)) :=
            List.map_congr_left hterm
          rw [hmap_eq]
          have hdiv_list : ∀ (Ls : List (ℕ × ℕ)) (c : ℚ),
              (Ls.map (fun p => ((p.1 : ℚ) / p.2) / c)).sum =
              (Ls.map (fun p => (p.1 : ℚ) / p.2)).sum / c := by
            intro Ls c
            induction Ls with
            | nil => simp
            | cons a tl ihtl => simp [ihtl, add_div]
          rw [hdiv_list, hL_sum]
    obtain ⟨Mr, hMr_card, hMr_pos, hMr_sum⟩ := hMr
    refine ⟨Mq + Mr, ?_, ?_, ?_⟩
    · rw [Multiset.card_add]
      calc Mq.card + Mr.card ≤ k * K + K := Nat.add_le_add hMq_card hMr_card
        _ = (k + 1) * K := by ring
    · intro x hx
      rcases Multiset.mem_add.mp hx with h | h
      · exact hMq_pos x h
      · exact hMr_pos x h
    · rw [Multiset.map_add, Multiset.sum_add, hMq_sum, hMr_sum, hm_eq]
      have hscQ : (scale : ℚ) ≠ 0 := by exact_mod_cast hscale.ne'
      have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      have hBQ : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
      push_cast
      rw [pow_succ]
      field_simp [hscQ, hNQ, hBQ]

/-- Lemma `lem-aux` (Bloom–van Doorn): there exist `C_aux > 0` and `b₀ ≥ 16` such that
every fraction `a / b` with `b ≥ b₀`, `1 ≤ a`, `a ^ 2 ≤ b` can be written as a sum of at most
`C_aux * log (log b)` unit fractions (as a multiset of positive denominators). -/
lemma lem_aux :
    ∃ C_aux : ℝ, 0 < C_aux ∧ ∃ b₀ : ℕ, 16 ≤ b₀ ∧
      ∀ a b : ℕ, b₀ ≤ b → 1 ≤ a → a ^ 2 ≤ b →
        ∃ M : Multiset ℕ, (M.card : ℝ) ≤ C_aux * Real.log (Real.log (b : ℝ)) ∧
          (∀ x ∈ M, 0 < x) ∧ (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b := by
  obtain ⟨K, y₀, C_N, c_B, hCN_pos, hcB_pos, hsemi⟩ := exists_semipractical_params
  -- For sufficiently large b, choose y = ⌊log b / (4 * C_N)⌋₊.
  -- Need:
  -- 1. y ≥ max y₀ 100
  -- 2. y ≥ log b / (8 * C_N)
  -- 3. log y ≤ log (log b) + |log (1 / (4 * C_N))| + 1 ≤ 2 * log (log b)
  -- 4. log B_y ≥ c_B * y / log y ≥ (c_B / (16 * C_N)) * log b / log (log b) ≥ 2 (so B_y ≥ 2)
  -- 5. k = ⌈log b / log B_y⌉ ≤ ((16 * C_N / c_B) + 1) * log (log b)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (max y₀ 100 : ℝ) + 1 ≤ Real.log x / (4 * C_N) ∧
      Real.log (Real.log x / (4 * C_N)) ≤ 2 * Real.log (Real.log x) ∧
      2 ≤ c_B * (Real.log x / (8 * C_N)) / (2 * Real.log (Real.log x)) ∧
      1 ≤ Real.log (Real.log x) := by
    have hlog_inf : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have hloglog_inf : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      hlog_inf.comp hlog_inf
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, (max y₀ 100 : ℝ) + 1 ≤ Real.log x / (4 * C_N) := by
      filter_upwards [hlog_inf.eventually_ge_atTop (((max y₀ 100 : ℝ) + 1) * (4 * C_N))] with x hx
      rw [le_div_iff₀ (by positivity)]; exact hx
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log (Real.log x / (4 * C_N)) ≤ 2 * Real.log (Real.log x) := by
      filter_upwards [hlog_inf.eventually_gt_atTop 1,
        hloglog_inf.eventually_ge_atTop (max 1 (-Real.log (4 * C_N)))] with x hx1 hx2
      rw [Real.log_div (by linarith) (by positivity)]
      have : -Real.log (4 * C_N) ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hx2
      linarith
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ c_B * (Real.log x / (8 * C_N)) / (2 * Real.log (Real.log x)) := by
      have hlo := isLittleO_log_id_atTop.comp_tendsto hlog_inf
      filter_upwards [hlo.bound (show (0 : ℝ) < c_B / (32 * C_N) by positivity),
        hlog_inf.eventually_gt_atTop 1, hloglog_inf.eventually_gt_atTop 0] with x hx hx1 hll
      simp only [Function.comp_apply, id_eq] at hx
      rw [Real.norm_of_nonneg hll.le, Real.norm_of_nonneg (by linarith)] at hx
      rw [le_div_iff₀ (by linarith)]
      have : 4 * Real.log (Real.log x) ≤ (c_B / (8 * C_N)) * Real.log x := by
        have h4 : 4 * (c_B / (32 * C_N)) = c_B / (8 * C_N) := by field_simp; ring
        nlinarith
      calc 2 * (2 * Real.log (Real.log x)) = 4 * Real.log (Real.log x) := by ring
        _ ≤ (c_B / (8 * C_N)) * Real.log x := this
        _ = c_B * (Real.log x / (8 * C_N)) := by ring
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log (Real.log x) :=
      hloglog_inf.eventually_ge_atTop 1
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    exact ⟨hx1, hx2, hx3, hx4⟩
  obtain ⟨b_r, hb_r⟩ := Filter.eventually_atTop.mp hev
  let b₀ : ℕ := max (Nat.ceil b_r + 1) 100
  let C_k : ℝ := 16 * C_N / c_B + 1
  let C_aux : ℝ := 2 * (K + 1) * C_k
  refine ⟨C_aux, by positivity, b₀, by omega, fun a b hb ha hab => ?_⟩
  have hb_ge100 : 100 ≤ b := le_trans (le_max_right _ _) hb
  have hb_ge_br : b_r ≤ (b : ℝ) := by
    have h1 : Nat.ceil b_r + 1 ≤ b := le_trans (le_max_left _ _) hb
    have h2 : b_r ≤ Nat.ceil b_r := Nat.le_ceil b_r
    have h3 : (Nat.ceil b_r : ℝ) ≤ b := by exact_mod_cast (by omega : Nat.ceil b_r ≤ b)
    linarith
  obtain ⟨hcond1, hcond2, hcond3, hcond4⟩ := hb_r (b : ℝ) hb_ge_br
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  set y : ℕ := Nat.floor (Real.log (b : ℝ) / (4 * C_N))
  have hy_ge_sub : Real.log (b : ℝ) / (4 * C_N) - 1 < (y : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (b : ℝ) / (4 * C_N)); linarith
  have hy_le : (y : ℝ) ≤ Real.log (b : ℝ) / (4 * C_N) := Nat.floor_le (by positivity)
  have hy_ge_y0 : y₀ ≤ y := by
    have h1 : (y₀ : ℝ) ≤ (max y₀ 100 : ℝ) := by exact_mod_cast le_max_left y₀ 100
    have h2 : (y₀ : ℝ) < (y : ℝ) := by linarith
    exact_mod_cast le_of_lt h2
  have hy_ge100 : 100 ≤ y := by
    have h1 : (100 : ℝ) ≤ (max y₀ 100 : ℝ) := by exact_mod_cast le_max_right y₀ 100
    have h2 : (100 : ℝ) < (y : ℝ) := by linarith
    exact_mod_cast le_of_lt h2
  have hy_ge_half : Real.log (b : ℝ) / (8 * C_N) ≤ (y : ℝ) := by
    have h1 : (100 : ℝ) ≤ (max y₀ 100 : ℝ) := by exact_mod_cast le_max_right y₀ 100
    have heq : Real.log (b : ℝ) / (4 * C_N) = 2 * (Real.log (b : ℝ) / (8 * C_N)) := by ring
    linarith
  have hsemi_y := hsemi y hy_ge_y0
  set N := (Nat.lcmUpto y) ^ 2 * (2 ^ Nat.log 2 y) ^ 6
  set B := 2 ^ Nat.primeCounting y
  obtain ⟨hN_exp, hB_exp, hrep_B⟩ := hsemi_y
  have hN_pos : 0 < N := Nat.mul_pos (pow_pos (Nat.lcmUpto_pos y) 2) (pow_pos (pow_pos (by norm_num) _) 6)
  -- Show N < √b (so a * N < b).
  have hN_lt_sqrt : (N : ℝ) < Real.sqrt (b : ℝ) := by
    have hCNy : C_N * (y : ℝ) ≤ Real.log (b : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hy_le hCN_pos.le
      have heq : C_N * (Real.log (b : ℝ) / (4 * C_N)) = Real.log (b : ℝ) / 4 := by
        field_simp [hCN_pos.ne']
      linarith
    have hexp_lt : Real.exp (C_N * (y : ℝ)) < Real.exp (Real.log (b : ℝ) / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hsqrt_eq : Real.exp (Real.log (b : ℝ) / 2) = Real.sqrt (b : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb_pos]; congr 1; ring
    linarith
  have haN_lt_b : a * N < b := by
    have ha_le_sqrt : (a : ℝ) ≤ Real.sqrt (b : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hab)
    have haN_R : ((a * N : ℕ) : ℝ) < (b : ℝ) := by
      push_cast
      have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
      have ha_posR : (0 : ℝ) < a := by exact_mod_cast ha
      have h1 : (a : ℝ) * (N : ℝ) < (a : ℝ) * Real.sqrt (b : ℝ) := mul_lt_mul_of_pos_left hN_lt_sqrt ha_posR
      have h2 : (a : ℝ) * Real.sqrt (b : ℝ) ≤ Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_right ha_le_sqrt (Real.sqrt_nonneg _)
      linarith
    exact_mod_cast haN_R
  -- Lower bound log B ≥ (c_B / (16 * C_N)) * log b / log (log b) ≥ 2.
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogy_le : Real.log (y : ℝ) ≤ 2 * Real.log (Real.log (b : ℝ)) := by
    calc Real.log (y : ℝ) ≤ Real.log (Real.log (b : ℝ) / (4 * C_N)) :=
          Real.log_le_log (by positivity) hy_le
      _ ≤ 2 * Real.log (Real.log (b : ℝ)) := hcond2
  have hlogB_ge : c_B * (Real.log (b : ℝ) / (8 * C_N)) / (2 * Real.log (Real.log (b : ℝ))) ≤ Real.log (B : ℝ) := by
    have hB_pos : (0 : ℝ) < B := by positivity
    have hlog := Real.log_le_log (Real.exp_pos _) hB_exp
    rw [Real.log_exp] at hlog
    calc c_B * (Real.log (b : ℝ) / (8 * C_N)) / (2 * Real.log (Real.log (b : ℝ)))
        ≤ c_B * (y : ℝ) / Real.log (y : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy_ge_half hcB_pos.le) hlogy_pos hlogy_le
      _ ≤ Real.log (B : ℝ) := hlog
  have hlogB_ge2 : 2 ≤ Real.log (B : ℝ) := hcond3.trans hlogB_ge
  have hB_ge2 : 2 ≤ B := by
    have h1 : Real.log (2 : ℝ) < Real.log (B : ℝ) := by
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have h2 : (2 : ℝ) < (B : ℝ) := by
      by_contra hle; push Not at hle
      have := Real.log_le_log (by positivity) hle; linarith
    exact_mod_cast le_of_lt h2
  -- Choose k = Nat.ceil (log b / log B), so b ≤ B ^ k and k ≤ C_k * log (log b).
  set k : ℕ := Nat.ceil (Real.log (b : ℝ) / Real.log (B : ℝ))
  have hk_ge : Real.log (b : ℝ) / Real.log (B : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hb_le_Bk : b ≤ B ^ k := by
    have h1 : Real.log (b : ℝ) ≤ Real.log ((B ^ k : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow]
      have := (div_le_iff₀ (by linarith : 0 < Real.log (B : ℝ))).mp hk_ge
      linarith
    have h2 : (b : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      have := Real.log_lt_log (by positivity) hlt; linarith
    exact_mod_cast h2
  have hk_le : (k : ℝ) ≤ C_k * Real.log (Real.log (b : ℝ)) := by
    have hlt1 : (k : ℝ) ≤ Real.log (b : ℝ) / Real.log (B : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hdiv_le : Real.log (b : ℝ) / Real.log (B : ℝ) ≤ (16 * C_N / c_B) * Real.log (Real.log (b : ℝ)) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log (B : ℝ))]
      calc Real.log (b : ℝ)
          = ((16 * C_N / c_B) * Real.log (Real.log (b : ℝ))) *
            (c_B * (Real.log (b : ℝ) / (8 * C_N)) / (2 * Real.log (Real.log (b : ℝ)))) := by
              field_simp [hCN_pos.ne', hcB_pos.ne', (show Real.log (Real.log (b : ℝ)) ≠ 0 by linarith)]
              ring
        _ ≤ ((16 * C_N / c_B) * Real.log (Real.log (b : ℝ))) * Real.log (B : ℝ) :=
              mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
    dsimp only [C_k]
    nlinarith [hcond4]
  -- Euclidean division a * N * B ^ k = b * d + e.
  set d := (a * N * B ^ k) / b
  set e := (a * N * B ^ k) % b
  have hdiv_eq : b * d + e = a * N * B ^ k := Nat.div_add_mod (a * N * B ^ k) b
  have he_lt : e < B ^ k := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hb_le_Bk
  have hd_lt : d < B ^ k := by
    have h1 : d * b < B ^ k * b := by
      calc d * b ≤ a * N * B ^ k := Nat.div_mul_le_self _ b
        _ = (a * N) * B ^ k := rfl
        _ < b * B ^ k := Nat.mul_lt_mul_of_pos_right haN_lt_b (pow_pos (by omega) k)
        _ = B ^ k * b := mul_comm _ _
    exact (Nat.mul_lt_mul_right (by omega)).mp h1
  obtain ⟨Md, hMd_card, hMd_pos, hMd_sum⟩ :=
    base_B_multiset hN_pos hB_ge2 (by norm_num : 0 < 1) hrep_B k d hd_lt
  obtain ⟨Me, hMe_card, hMe_pos, hMe_sum⟩ :=
    base_B_multiset hN_pos hB_ge2 (by omega : 0 < b) hrep_B k e he_lt
  refine ⟨Md + Me, ?_, ?_, ?_⟩
  · rw [Multiset.card_add]
    have hcard_nat : Md.card + Me.card ≤ 2 * (K + 1) * k := by
      have : Md.card + Me.card ≤ k * K + k * K := Nat.add_le_add hMd_card hMe_card
      nlinarith
    calc ((Md.card + Me.card : ℕ) : ℝ) ≤ (2 * (K + 1) * k : ℕ) := by exact_mod_cast hcard_nat
      _ = 2 * ((K : ℝ) + 1) * (k : ℝ) := by push_cast; ring
      _ ≤ 2 * ((K : ℝ) + 1) * (C_k * Real.log (Real.log (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = C_aux * Real.log (Real.log (b : ℝ)) := by dsimp only [C_aux]; ring
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact hMd_pos x h
    · exact hMe_pos x h
  · rw [Multiset.map_add, Multiset.sum_add, hMd_sum, hMe_sum]
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hBkQ : ((B ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos (by omega : 0 < B) k).ne'
    have hdivQ : (b : ℚ) * d + e = (a : ℚ) * N * (B ^ k : ℕ) := by exact_mod_cast hdiv_eq
    push_cast at hdivQ ⊢
    field_simp [hbQ, hNQ, hBkQ]
    linarith

/-! ### Part 2: Greedy Reduction & Theorem 1 (`short_egyptian`, Erdős #304) -/

/-- Fibonacci's greedy algorithm: any `a / b ∈ (0, 1)` can be written as a sum of at most `a`
unit fractions (with positive denominators). -/
private lemma fibonacci_greedy :
    ∀ (a b : ℕ), 1 ≤ a → a < b →
      ∃ M : Multiset ℕ, M.card ≤ a ∧ (∀ x ∈ M, 0 < x) ∧
        (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hab
    set x := (b + a - 1) / a
    have hx_ge2 : 2 ≤ x := by
      have : 2 * a ≤ b + a - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hax_ge : b ≤ a * x := by
      have h1 : a * x + (b + a - 1) % a = b + a - 1 := Nat.div_add_mod (b + a - 1) a
      have h2 := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
      omega
    have hax_lt : a * x < b + a := by
      have h1 : a * x ≤ b + a - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ a
      omega
    set a' := a * x - b
    set b' := b * x
    have ha'_lt : a' < a := by omega
    have hstep : (1 : ℚ) / x + (a' : ℚ) / b' = (a : ℚ) / b := by
      have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
      have ha'Q : (a' : ℚ) = (a : ℚ) * x - b := by
        dsimp only [a']; rw [Nat.cast_sub hax_ge, Nat.cast_mul]
      dsimp only [b']; push_cast; rw [ha'Q]
      field_simp [hbQ, hxQ]; ring
    rcases eq_or_ne a' 0 with ha'0 | ha'_ne
    · refine ⟨{x}, by simp [ha], fun z hz => by simp at hz; omega, ?_⟩
      simp only [Multiset.map_singleton, Multiset.sum_singleton]
      rw [ha'0] at hstep; simpa [one_div] using hstep
    · have hb'_gt : a' < b' := by
        have : b < b * x := by nlinarith
        omega
      obtain ⟨M', hM'_card, hM'_pos, hM'_sum⟩ := ih a' ha'_lt b' (Nat.pos_of_ne_zero ha'_ne) hb'_gt
      refine ⟨x ::ₘ M', ?_, ?_, ?_⟩
      · simp only [Multiset.card_cons]; omega
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | h
        · omega
        · exact hM'_pos z h
      · simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [hM'_sum, hstep]

/-- Greedy reduction down to either `a_r = 0` or `b_r ≥ b_init ^ 2`, tracking `r` steps,
denominator `b_r < b_init ^ 4`, and `2 ^ (2 ^ (r - 2)) ≤ b_init ^ 2`. -/
private lemma greedy_to_small_num (b_init : ℕ) :
    ∀ (a b : ℕ), 1 ≤ a → a < b → b < b_init ^ 2 →
      (a : ℚ) / b < 1 / 2 →
      ∀ (i : ℕ), (a : ℚ) / b < (1 / 2 : ℚ) ^ (2 ^ i) →
        ∃ (M : Multiset ℕ) (a_r b_r : ℕ),
          (∀ x ∈ M, 0 < x) ∧
          (M.map (fun x : ℕ => (1 : ℚ) / x)).sum + (a_r : ℚ) / b_r = (a : ℚ) / b ∧
          (a_r = 0 ∨ (1 ≤ a_r ∧ a_r ≤ a ∧ b_init ^ 2 ≤ b_r ∧ b_r < b_init ^ 4)) ∧
          (M.card = 0 ∨ 2 ^ (2 ^ (i + M.card - 1)) < b_init ^ 2) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hab hb_lt hy_half i hy_pow
    set x := (b + a - 1) / a
    have hx_ge2 : 2 ≤ x := by
      have : 2 * a ≤ b + a - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hx_le_b : x ≤ b := by
      have : b + a ≤ (b + 1) * a := by nlinarith
      have : b + a - 1 < (b + 1) * a := by omega
      have : x < b + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr this
      omega
    have hax_ge : b ≤ a * x := by
      have h1 : a * x + (b + a - 1) % a = b + a - 1 := Nat.div_add_mod (b + a - 1) a
      have h2 := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
      omega
    have hax_lt : a * x < b + a := by
      have h1 : a * x ≤ b + a - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ a
      omega
    set a' := a * x - b
    set b' := b * x
    have ha'_lt : a' < a := by omega
    have hb'_pos : 0 < b' := Nat.mul_pos (by omega) (by omega)
    have hstep : (1 : ℚ) / x + (a' : ℚ) / b' = (a : ℚ) / b := by
      have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
      have ha'Q : (a' : ℚ) = (a : ℚ) * x - b := by
        dsimp only [a']; rw [Nat.cast_sub hax_ge, Nat.cast_mul]
      dsimp only [b']; push_cast; rw [ha'Q]
      field_simp [hbQ, hxQ]; ring
    -- Key quadratic decay: a' / b' < (a / b) ^ 2 < (1/2) ^ (2 ^ (i + 1)).
    have hy'_lt_sq : (a' : ℚ) / b' < ((a : ℚ) / b) ^ 2 := by
      have haQ : (0 : ℚ) < a := by exact_mod_cast ha
      have hbQ : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
      have hxQ : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
      have hax_ltQ : (a : ℚ) * x < (b : ℚ) + a := by exact_mod_cast hax_lt
      have ha'Q : (a' : ℚ) = (a : ℚ) * x - b := by
        dsimp only [a']; rw [Nat.cast_sub hax_ge, Nat.cast_mul]
      have h1 : (a' : ℚ) / b' = ((a : ℚ) * x - b) / ((b : ℚ) * x) := by
        dsimp only [b']; push_cast; rw [ha'Q]
      rw [h1, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      -- Want: (a*x - b) * b^2 < a^2 * b * x, i.e., b * (a*x - b) < a^2 * x
      -- Wait: a*x < b + a ⟹ a*x - b < a, AND b < a*x ⟹ b*(a*x - b) < b*a ≤ a^2 * x?
      -- Check: b * (a*x - b) < a^2 * x ⟺ a*b*x - b^2 < a^2*x ⟺ (a*x - b)*b < a^2*x!
      -- Since a*x - b < a, (a*x - b) * b < a * b ≤ a * (a * x) = a^2 * x!! YES!
      have hax_geQ : (b : ℚ) ≤ (a : ℚ) * x := by exact_mod_cast hax_ge
      have hsub_lt : (a : ℚ) * x - b < a := by linarith
      calc ((a : ℚ) * x - b) * (b : ℚ) ^ 2 < (a : ℚ) * (b : ℚ) ^ 2 :=
            mul_lt_mul_of_pos_right hsub_lt (by positivity)
        _ = (a : ℚ) * (b : ℚ) * (b : ℚ) := by ring
        _ ≤ (a : ℚ) * ((a : ℚ) * x) * (b : ℚ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax_geQ haQ.le) hbQ.le
        _ = (a : ℚ) ^ 2 * ((b : ℚ) * x) := by ring
    have hy'_pow : (a' : ℚ) / b' < (1 / 2 : ℚ) ^ (2 ^ (i + 1)) := by
      have hsq : ((a : ℚ) / b) ^ 2 < ((1 / 2 : ℚ) ^ (2 ^ i)) ^ 2 :=
        pow_lt_pow_left₀ hy_pow (by positivity) (by norm_num)
      have heq : ((1 / 2 : ℚ) ^ (2 ^ i)) ^ 2 = (1 / 2 : ℚ) ^ (2 ^ (i + 1)) := by
        rw [← pow_mul, pow_succ]
      linarith
    -- Also 2 ^ (2 ^ i) < b < b_init ^ 2 (since 1 / b ≤ a / b < (1/2) ^ (2 ^ i)).
    have h2i_lt : 2 ^ (2 ^ i) < b_init ^ 2 := by
      have h1 : (1 : ℚ) / b ≤ (a : ℚ) / b := by
        apply div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity)
      have h2 : (1 : ℚ) / b < (1 : ℚ) / (2 ^ (2 ^ i) : ℕ) := by
        have heq : (1 / 2 : ℚ) ^ (2 ^ i) = (1 : ℚ) / (2 ^ (2 ^ i) : ℕ) := by
          rw [one_div_pow]; push_cast; rfl
        linarith
      have h3 : (2 ^ (2 ^ i) : ℕ) < b := by
        have hbQ : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
        have h2Q : (0 : ℚ) < (2 ^ (2 ^ i) : ℕ) := by positivity
        rw [one_div_lt_one_div hbQ h2Q] at h2
        exact_mod_cast h2
      omega
    rcases eq_or_ne a' 0 with ha'0 | ha'_ne
    · refine ⟨{x}, 0, 1, fun z hz => by simp at hz; omega, ?_, Or.inl rfl, Or.inr ?_⟩
      · simp only [Multiset.map_singleton, Multiset.sum_singleton]
        rw [ha'0] at hstep; simpa [one_div] using hstep
      · simpa using h2i_lt
    · by_cases hb'_big : b_init ^ 2 ≤ b'
      · have hb'_lt4 : b' < b_init ^ 4 := by
          calc b' = b * x := rfl
            _ ≤ b * b := Nat.mul_le_mul_left b hx_le_b
            _ < b_init ^ 2 * b_init ^ 2 := Nat.mul_lt_mul'' hb_lt hb_lt
            _ = b_init ^ 4 := by ring
        refine ⟨{x}, a', b', fun z hz => by simp at hz; omega, ?_,
          Or.inr ⟨Nat.pos_of_ne_zero ha'_ne, le_of_lt ha'_lt, hb'_big, hb'_lt4⟩, Or.inr ?_⟩
        · simp only [Multiset.map_singleton, Multiset.sum_singleton]; exact hstep
        · simpa using h2i_lt
      · push Not at hb'_big
        have ha'_lt_b' : a' < b' := by
          have : b < b * x := by nlinarith
          omega
        have hy'_half : (a' : ℚ) / b' < 1 / 2 := by
          have : ((a : ℚ) / b) ^ 2 < (1 / 2 : ℚ) ^ 2 :=
            pow_lt_pow_left₀ hy_half (by positivity) (by norm_num)
          linarith
        obtain ⟨M', a_r, b_r, hM'_pos, hM'_sum, hres, hcard⟩ :=
          ih a' ha'_lt b' (Nat.pos_of_ne_zero ha'_ne) ha'_lt_b' hb'_big hy'_half (i + 1) hy'_pow
        refine ⟨x ::ₘ M', a_r, b_r, ?_, ?_, ?_, Or.inr ?_⟩
        · intro z hz
          rcases Multiset.mem_cons.mp hz with rfl | h
          · omega
          · exact hM'_pos z h
        · simp only [Multiset.map_cons, Multiset.sum_cons]
          linarith
        · rcases hres with rfl | ⟨h1, h2, h3, h4⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2.trans (le_of_lt ha'_lt), h3, h4⟩
        · rcases hcard with h0 | hpow
          · simp only [Multiset.card_cons, h0, Nat.add_sub_cancel]
            exact h2i_lt
          · simp only [Multiset.card_cons]
            have hidx : i + (M'.card + 1) - 1 = i + 1 + M'.card - 1 := by omega
            rwa [hidx]

/-- Theorem 1 (Bloom–van Doorn / Erdős #304): every rational `a / b ∈ (0, 1)` (`b ≥ 3`)
can be written as the sum of `O(log log b)` distinct unit fractions. -/
theorem short_egyptian :
    ∃ C_eg : ℝ, 0 < C_eg ∧
      ∀ a b : ℕ, 3 ≤ b → 1 ≤ a → a < b →
        ∃ S : Finset ℕ, (S.card : ℝ) ≤ C_eg * Real.log (Real.log (b : ℝ)) + C_eg ∧
          (∀ n ∈ S, 0 < n) ∧ ∑ n ∈ S, (1 : ℚ) / n = (a : ℚ) / b := by
  obtain ⟨C_aux, hCaux_pos, b₀, hb0_ge, haux⟩ := lem_aux
  let C_eg : ℝ := max (C_aux + 4) (b₀ + C_aux * Real.log 4 + 10)
  refine ⟨C_eg, by positivity, fun a b hb ha hab => ?_⟩
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloglog_nn : 0 ≤ Real.log (Real.log (b : ℝ)) := by
    apply Real.log_nonneg
    have h3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (b : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  by_cases hsmall : b < b₀
  · -- Small b < b₀: use Fibonacci's greedy algorithm (≤ a < b₀ terms) + Takenouchi.
    obtain ⟨M, hM_card, hM_pos, hM_sum⟩ := fibonacci_greedy a b ha hab
    obtain ⟨S, hS_card, hS_pos, hS_sum⟩ := takenouchi ha hab M hM_pos hM_sum
    refine ⟨S, ?_, hS_pos, hS_sum⟩
    have h1 : (S.card : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast (hS_card ▸ hM_card).trans (by omega)
    have h2 : (b₀ : ℝ) ≤ C_eg := by
      have : (b₀ : ℝ) ≤ b₀ + C_aux * Real.log 4 + 10 := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
      exact this.trans (le_max_right _ _)
    nlinarith [le_max_left (C_aux + 4) (b₀ + C_aux * Real.log 4 + 10)]
  · -- Large b ≥ b₀: take at most 1 step to get a₁ / b₁ < 1/2, then run greedy_to_small_num + lem_aux.
    push Not at hsmall
    -- Reduce to a₁ / b₁ < 1 / 2 with at most 1 unit fraction (1/2) subtracted.
    have hstep0 : ∃ (M0 : Multiset ℕ) (a₁ b₁ : ℕ),
        M0.card ≤ 1 ∧ (∀ x ∈ M0, 0 < x) ∧
        (M0.map (fun x : ℕ => (1 : ℚ) / x)).sum + (a₁ : ℚ) / b₁ = (a : ℚ) / b ∧
        (a₁ = 0 ∨ (1 ≤ a₁ ∧ a₁ ≤ a ∧ a₁ < b₁ ∧ b₁ ≤ 2 * b ∧ (a₁ : ℚ) / b₁ < 1 / 2)) := by
      by_cases hlt : (a : ℚ) / b < 1 / 2
      · exact ⟨0, a, b, by simp, fun _ h => absurd h (Multiset.notMem_zero _), by simp,
          Or.inr ⟨ha, le_rfl, hab, by omega, hlt⟩⟩
      · push Not at hlt
        -- Subtract 1/2: a/b - 1/2 = (2a - b) / (2b) < 1/2.
        have h2a_ge : b ≤ 2 * a := by
          have : (b : ℚ) ≤ 2 * (a : ℚ) := by
            have hbQ : (0 : ℚ) < b := by positivity
            have := (le_div_iff₀ hbQ).mp hlt; linarith
          exact_mod_cast this
        set a₁ := 2 * a - b
        set b₁ := 2 * b
        have hsum0 : (1 : ℚ) / (2 : ℕ) + (a₁ : ℚ) / b₁ = (a : ℚ) / b := by
          have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
          have ha₁Q : (a₁ : ℚ) = 2 * (a : ℚ) - b := by
            dsimp only [a₁]; rw [Nat.cast_sub h2a_ge, Nat.cast_mul]; norm_num
          dsimp only [b₁]; push_cast; rw [ha₁Q]; field_simp [hbQ]; ring
        rcases eq_or_ne a₁ 0 with ha10 | ha1ne
        · refine ⟨{2}, 0, 1, by simp, fun z hz => by simp at hz; omega, ?_, Or.inl rfl⟩
          simp only [Multiset.map_singleton, Multiset.sum_singleton]
          rw [ha10] at hsum0; simpa [one_div] using hsum0
        · refine ⟨{2}, a₁, b₁, by simp, fun z hz => by simp at hz; omega, ?_,
            Or.inr ⟨Nat.pos_of_ne_zero ha1ne, by omega, by omega, le_rfl, ?_⟩⟩
          · simp only [Multiset.map_singleton, Multiset.sum_singleton]; exact hsum0
          · have : (a₁ : ℚ) < b := by exact_mod_cast (by omega : a₁ < b)
            have hbQ : (0 : ℚ) < b := by positivity
            dsimp only [b₁]; push_cast
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
    obtain ⟨M0, a₁, b₁, hM0_card, hM0_pos, hM0_sum, hres0⟩ := hstep0
    have hM_all : ∃ M : Multiset ℕ, (M.card : ℝ) ≤ C_eg * Real.log (Real.log (b : ℝ)) + C_eg ∧
        (∀ x ∈ M, 0 < x) ∧ (M.map (fun x : ℕ => (1 : ℚ) / x)).sum = (a : ℚ) / b := by
      rcases hres0 with rfl | ⟨ha1, ha1_le, ha1_lt_b1, hb1_le, hy1_half⟩
      · refine ⟨M0, ?_, hM0_pos, by simpa using hM0_sum⟩
        have h1 : (M0.card : ℝ) ≤ 1 := by exact_mod_cast hM0_card
        have h2 : (1 : ℝ) ≤ C_eg := le_trans (by linarith) (le_max_left _ _)
        nlinarith [le_max_left (C_aux + 4) (b₀ + C_aux * Real.log 4 + 10)]
      · have hb1_lt : b₁ < b ^ 2 := by nlinarith
        have hy1_pow : (a₁ : ℚ) / b₁ < (1 / 2 : ℚ) ^ (2 ^ 0) := by simpa using hy1_half
        obtain ⟨Mg, a_r, b_r, hMg_pos, hMg_sum, hres_g, hMg_pow⟩ :=
          greedy_to_small_num b a₁ b₁ ha1 ha1_lt_b1 hb1_lt hy1_half 0 hy1_pow
        -- Bound Mg.card ≤ 2 * log (log b) + 5 using 2^(2^(Mg.card - 1)) < b^2.
        have hMg_card_le : (Mg.card : ℝ) ≤ 2 * Real.log (Real.log (b : ℝ)) + 5 := by
          rcases hMg_pow with h0 | hpow
          · rw [h0]; norm_num; linarith
          · have hpow' : 2 ^ (2 ^ (Mg.card - 1)) < b ^ 2 := by simpa only [zero_add] using hpow
            have h2p : (2 : ℝ) ^ (2 ^ (Mg.card - 1)) < (b : ℝ) ^ 2 := by exact_mod_cast hpow'
            have hlog1 := Real.log_lt_log (by positivity) h2p
            rw [Real.log_pow, Real.log_pow] at hlog1
            norm_num at hlog1
            have hlog1' : ((2 ^ (Mg.card - 1) : ℕ) : ℝ) * Real.log 2 < 2 * Real.log (b : ℝ) := by
              push_cast; exact hlog1
            have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
            have h2k : ((2 ^ (Mg.card - 1) : ℕ) : ℝ) ≤ 4 * Real.log (b : ℝ) := by
              have : ((2 ^ (Mg.card - 1) : ℕ) : ℝ) * (1 / 2) ≤ ((2 ^ (Mg.card - 1) : ℕ) : ℝ) * Real.log 2 :=
                mul_le_mul_of_nonneg_left hlog2.le (by positivity)
              nlinarith
            have hlog2nd := Real.log_le_log (by positivity) h2k
            rw [Nat.cast_pow, Real.log_pow, Real.log_mul (by norm_num) hlogb_pos.ne'] at hlog2nd
            norm_num at hlog2nd
            have hlog4 : Real.log 4 ≤ 2 := by
              have : Real.log 2 ≤ 1 := by
                have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
            have hcard1 : ((Mg.card - 1 : ℕ) : ℝ) * (1 / 2) ≤ Real.log (Real.log (b : ℝ)) + 2 := by
              have : ((Mg.card - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((Mg.card - 1 : ℕ) : ℝ) * Real.log 2 :=
                mul_le_mul_of_nonneg_left hlog2.le (by positivity)
              linarith
            by_cases hMg0 : Mg.card = 0
            · rw [hMg0]; norm_num; linarith
            · have hsub : ((Mg.card - 1 : ℕ) : ℝ) = (Mg.card : ℝ) - 1 := by
                rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hMg0), Nat.cast_one]
              rw [hsub] at hcard1
              linarith
        rcases hres_g with rfl | ⟨har, har_le, hbr_ge, hbr_lt⟩
        · refine ⟨M0 + Mg, ?_, ?_, ?_⟩
          · rw [Multiset.card_add]; push_cast
            have h0 : (M0.card : ℝ) ≤ 1 := by exact_mod_cast hM0_card
            have hC1 : C_aux + 4 ≤ C_eg := le_max_left _ _
            have hC2 : (b₀ : ℝ) + C_aux * Real.log 4 + 10 ≤ C_eg := le_max_right _ _
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            nlinarith
          · intro x hx
            rcases Multiset.mem_add.mp hx with h | h
            · exact hM0_pos x h
            · exact hMg_pos x h
          · rw [Multiset.map_add, Multiset.sum_add]
            simp only [Nat.cast_zero, zero_div, add_zero] at hMg_sum; linarith
        · have hbr_ge_b0 : b₀ ≤ b_r := by
            have : b ≤ b ^ 2 := by nlinarith
            omega
          have har_sq : a_r ^ 2 ≤ b_r := by
            have : a_r < b := lt_of_le_of_lt (har_le.trans ha1_le) hab
            nlinarith
          obtain ⟨M_aux, hMaux_card, hMaux_pos, hMaux_sum⟩ :=
            haux a_r b_r hbr_ge_b0 har har_sq
          have hloglog_br : Real.log (Real.log (b_r : ℝ)) ≤ Real.log (Real.log (b : ℝ)) + Real.log 4 := by
            have hbr_pos : (0 : ℝ) < b_r := by exact_mod_cast (show 0 < b_r by omega)
            have hlog_br : Real.log (b_r : ℝ) ≤ 4 * Real.log (b : ℝ) := by
              have h1 : (b_r : ℝ) ≤ (b : ℝ) ^ 4 := by exact_mod_cast le_of_lt hbr_lt
              calc Real.log (b_r : ℝ) ≤ Real.log ((b : ℝ) ^ 4) := Real.log_le_log hbr_pos h1
                _ = 4 * Real.log (b : ℝ) := by rw [Real.log_pow]; norm_num
            have hlog_br_pos : 0 < Real.log (b_r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b_r))
            calc Real.log (Real.log (b_r : ℝ)) ≤ Real.log (4 * Real.log (b : ℝ)) :=
                  Real.log_le_log hlog_br_pos hlog_br
              _ = Real.log 4 + Real.log (Real.log (b : ℝ)) := Real.log_mul (by norm_num) hlogb_pos.ne'
              _ = Real.log (Real.log (b : ℝ)) + Real.log 4 := add_comm _ _
          refine ⟨M0 + Mg + M_aux, ?_, ?_, ?_⟩
          · rw [Multiset.card_add, Multiset.card_add]; push_cast
            have h0 : (M0.card : ℝ) ≤ 1 := by exact_mod_cast hM0_card
            have hC1 : C_aux + 4 ≤ C_eg := le_max_left _ _
            have hC2 : (b₀ : ℝ) + C_aux * Real.log 4 + 10 ≤ C_eg := le_max_right _ _
            have haux_le : (M_aux.card : ℝ) ≤ C_aux * Real.log (Real.log (b : ℝ)) + C_aux * Real.log 4 := by
              nlinarith
            nlinarith
          · intro x hx
            rcases Multiset.mem_add.mp hx with h | h
            · rcases Multiset.mem_add.mp h with h1 | h2
              · exact hM0_pos x h1
              · exact hMg_pos x h2
            · exact hMaux_pos x h
          · rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, hMaux_sum]
            linarith
    obtain ⟨M, hM_card, hM_pos, hM_sum⟩ := hM_all
    obtain ⟨S, hS_card, hS_pos, hS_sum⟩ := takenouchi ha hab M hM_pos hM_sum
    exact ⟨S, hS_card ▸ hM_card, hS_pos, hS_sum⟩

/-! ### Part 3: Greedy Avoiding `b` and Lower Bound for Erdős #293 (`erdos_293_lower`) -/

/-- Greedy process avoiding `b` (Bloom–van Doorn Section 4): starting from `a / d < 1 / 6`
with `2 * (a / d) < (1 / 2) ^ (2 ^ i)` and `x_prev < 1 / (a / d)`, subtract unit fractions
`1 / x_j` with `x_j ≥ 7`, `x_j ≠ b`, strictly increasing `x_prev < x_1 < ... < x_r`,
until either `a_r = 0` or `a_r / d_r < 1 / b`. -/
private lemma greedy_avoiding_b (b : ℕ) (hb : 7 ≤ b) :
    ∀ (steps : ℕ) (a d x_prev i : ℕ),
      0 < d → 6 * a < d →
      (a : ℚ) / d < (1 / 2 : ℚ) ^ (2 ^ i + 1) →
      (x_prev = 0 ∨ (x_prev ≥ 6 ∧ (a : ℚ) / d < 1 / x_prev)) →
      2 ^ (2 ^ (i + steps)) ≥ 2 * b →
      ∃ (S : Finset ℕ) (a_r d_r : ℕ),
        (∀ x ∈ S, x_prev < x ∧ 7 ≤ x ∧ x ≠ b) ∧
        0 < d_r ∧
        (∑ x ∈ S, (1 : ℚ) / x) + (a_r : ℚ) / d_r = (a : ℚ) / d ∧
        (a_r : ℚ) / d_r < 1 / b ∧
        (a_r : ℚ) / d_r < 1 / 6 ∧
        (∀ x ∈ S, (a_r : ℚ) / d_r < 1 / x) ∧
        (2 * d_r : ℕ) ≤ (2 * d) ^ (2 ^ S.card) ∧
        (S.card = 0 ∨ 2 ^ (2 ^ (i + S.card - 1)) < b) := by
  intro steps
  induction steps with
  | zero =>
    intro a d x_prev i hd h6a hy_pow hx_prev hstop
    -- 2^(2^i) ≥ 2*b implies a/d < (1/2)^(2^i + 1) < 1/(2*b) < 1/b! So stop immediately with S = ∅!
    have hy_lt_b : (a : ℚ) / d < 1 / b := by
      have h1 : (2 * b : ℚ) ≤ (2 ^ (2 ^ i) : ℕ) := by exact_mod_cast (by simpa using hstop : 2 * b ≤ 2 ^ (2 ^ i))
      have h2 : (1 / 2 : ℚ) ^ (2 ^ i + 1) ≤ (1 : ℚ) / (2 * b) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
        have : (2 : ℚ) ^ (2 ^ i) ≤ (2 : ℚ) ^ (2 ^ i + 1) := by
          rw [pow_succ]; linarith [show (0 : ℚ) < 2 ^ (2 ^ i) by positivity]
        push_cast at h1; linarith
      have h3 : (1 : ℚ) / (2 * b) < 1 / b := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        have : (0 : ℚ) < b := by positivity
        linarith
      linarith
    have hy_lt_6 : (a : ℚ) / d < 1 / 6 := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hd) (by norm_num)]
      have : (6 * a : ℚ) < d := by exact_mod_cast h6a
      linarith
    exact ⟨∅, a, d, fun _ h => absurd h (notMem_empty _), hd, by simp, hy_lt_b, hy_lt_6,
      fun _ h => absurd h (notMem_empty _), by simp, Or.inl rfl⟩
  | succ k ih =>
    intro a d x_prev i hd h6a hy_pow hx_prev hstop
    by_cases hdone : (a : ℚ) / d < 1 / b
    · have hy_lt_6 : (a : ℚ) / d < 1 / 6 := by
        rw [div_lt_div_iff₀ (by exact_mod_cast hd) (by norm_num)]
        have : (6 * a : ℚ) < d := by exact_mod_cast h6a
        linarith
      exact ⟨∅, a, d, fun _ h => absurd h (notMem_empty _), hd, by simp, hdone, hy_lt_6,
        fun _ h => absurd h (notMem_empty _), by simp, Or.inl rfl⟩
    · push Not at hdone
      have ha_pos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0; simp at hdone
        have : (0 : ℚ) < 1 / b := by positivity
        linarith
      -- Since 1/b ≤ a/d < (1/2)^(2^i + 1) < 1 / 2^(2^i), we have 2^(2^i) < b!
      have h2i_lt_b : 2 ^ (2 ^ i) < b := by
        have h1 : (1 : ℚ) / b < (1 : ℚ) / (2 ^ (2 ^ i) : ℕ) := by
          have h2 : (1 / 2 : ℚ) ^ (2 ^ i + 1) < (1 : ℚ) / (2 ^ (2 ^ i) : ℕ) := by
            rw [one_div_pow, one_div_lt_one_div (by positivity) (by positivity)]
            push_cast; rw [pow_succ]; linarith [show (0 : ℚ) < (2 : ℚ) ^ (2 ^ i) by positivity]
          linarith
        rw [one_div_lt_one_div (by positivity) (by positivity)] at h1
        exact_mod_cast h1
      -- Choose x0 = (d + a - 1) / a ≥ 7, and x = if x0 = b then x0 + 1 else x0.
      set x0 := (d + a - 1) / a
      have hx0_ge7 : 7 ≤ x0 := by
        have : 7 * a ≤ d + a - 1 := by omega
        exact (Nat.le_div_iff_mul_le ha_pos).mpr (by linarith)
      have hax0_ge : d ≤ a * x0 := by
        have h1 : a * x0 + (d + a - 1) % a = d + a - 1 := Nat.div_add_mod (d + a - 1) a
        have h2 := Nat.mod_lt (d + a - 1) ha_pos
        omega
      have hax0_lt : a * x0 < d + a := by
        have h1 : a * x0 ≤ d + a - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ a
        omega
      set x := if x0 = b then x0 + 1 else x0
      have hx_ge7 : 7 ≤ x := by dsimp only [x]; split_ifs <;> omega
      have hx_ne_b : x ≠ b := by dsimp only [x]; split_ifs <;> omega
      have hx_gt_prev : x_prev < x := by
        rcases hx_prev with rfl | ⟨_, hprev⟩
        · omega
        · have hx0_gt : x_prev < x0 := by
            have h1 : (a : ℚ) * x_prev < d := by
              have h2 := (div_lt_div_iff₀ (by exact_mod_cast hd) (by positivity)).mp hprev
              linarith
            have h1n : a * x_prev < d := by exact_mod_cast h1
            nlinarith
          dsimp only [x]; split_ifs <;> omega
      have hax_ge : d ≤ a * x := by
        dsimp only [x]; split_ifs <;> nlinarith
      -- Crucial: a / d < 1 / (x - 2)!
      have hy_lt_xm2 : (a : ℚ) / d < 1 / (x - 2 : ℕ) := by
        have hxm2_pos : (0 : ℚ) < (x - 2 : ℕ) := by exact_mod_cast (by omega : 0 < x - 2)
        rw [div_lt_div_iff₀ (by exact_mod_cast hd) hxm2_pos]
        have hnat : a * (x - 2) < d := by
          dsimp only [x]
          split_ifs with heq
          · -- x = x0 + 1, so x - 2 = x0 - 1; a * (x0 - 1) = a * x0 - a < d!
            have : x0 + 1 - 2 = x0 - 1 := by omega
            rw [this]
            have : a * (x0 - 1) + a = a * x0 := by
              rw [Nat.mul_sub_left_distrib, mul_one]
              exact Nat.sub_add_cancel (by nlinarith)
            omega
          · -- x = x0, so x - 2 < x0 - 1; a * (x0 - 2) < a * x0 - a < d!
            have : a * (x0 - 2) + 2 * a = a * x0 := by
              rw [Nat.mul_sub_left_distrib, mul_comm a 2]
              exact Nat.sub_add_cancel (by nlinarith)
            omega
        have hnatQ : (a : ℚ) * (x - 2 : ℕ) < d := by exact_mod_cast hnat
        linarith
      -- Set a' = a * x - d, d' = d * x.
      set a' := a * x - d
      set d' := d * x
      have hd'_pos : 0 < d' := Nat.mul_pos hd (by omega)
      have hstep : (1 : ℚ) / x + (a' : ℚ) / d' = (a : ℚ) / d := by
        have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
        have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
        have ha'Q : (a' : ℚ) = (a : ℚ) * x - d := by
          dsimp only [a']; rw [Nat.cast_sub hax_ge, Nat.cast_mul]
        dsimp only [d']; push_cast; rw [ha'Q]
        field_simp [hdQ, hxQ]; ring
      -- Bound a' / d' < 1 / x (and hence < 1/6, so 6 * a' < d').
      have hy'_lt_x : (a' : ℚ) / d' < 1 / x := by
        have hxQ : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
        have hxm2Q : (0 : ℚ) < (x - 2 : ℕ) := by exact_mod_cast (by omega : 0 < x - 2)
        have hdiff : (1 : ℚ) / (x - 2 : ℕ) - 1 / x < 1 / x := by
          have hsub : ((x - 2 : ℕ) : ℚ) = (x : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
          rw [hsub, sub_lt_iff_lt_add, ← two_mul, mul_one_div,
            div_lt_div_iff₀ (by linarith) hxQ]
          have hx7 : (7 : ℚ) ≤ x := by exact_mod_cast hx_ge7
          linarith
        linarith
      have h6a' : 6 * a' < d' := by
        have hlt6 : (a' : ℚ) / d' < 1 / 6 := by
          have : (1 : ℚ) / x < 1 / 6 := one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 6 < x))
          linarith
        have h1 := (div_lt_div_iff₀ (by exact_mod_cast hd'_pos) (by norm_num)).mp hlt6
        exact_mod_cast (show (6 * a' : ℚ) < d' by linarith)
      -- Quadratic decay: a' / d' < 2 * (a / d)^2 < (1 / 2) ^ (2 ^ (i + 1) + 1).
      have hy'_lt_2sq : (a' : ℚ) / d' < 2 * ((a : ℚ) / d) ^ 2 := by
        have hxQ : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
        have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
        have haQ : (0 : ℚ) < a := by exact_mod_cast ha_pos
        have hsub : ((x - 2 : ℕ) : ℚ) = (x : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        have hx7Q : (7 : ℚ) ≤ x := by exact_mod_cast hx_ge7
        have hxm2_lt : (a : ℚ) * ((x : ℚ) - 2) < d := by
          rw [hsub] at hy_lt_xm2
          have := (div_lt_div_iff₀ hdQ (by linarith : (0 : ℚ) < x - 2)).mp hy_lt_xm2
          linarith
        have hax_geQ : (d : ℚ) ≤ (a : ℚ) * x := by exact_mod_cast hax_ge
        have ha'Q : (a' : ℚ) = (a : ℚ) * x - d := by
          dsimp only [a']; rw [Nat.cast_sub hax_ge, Nat.cast_mul]
        have h1 : (a' : ℚ) / d' = ((a : ℚ) * x - d) / ((d : ℚ) * x) := by
          dsimp only [d']; push_cast; rw [ha'Q]
        rw [h1, div_pow, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        have hsub_lt : (a : ℚ) * x - d < 2 * a := by linarith
        calc ((a : ℚ) * x - d) * (d : ℚ) ^ 2 < (2 * (a : ℚ)) * (d : ℚ) ^ 2 :=
              mul_lt_mul_of_pos_right hsub_lt (by positivity)
          _ = 2 * (a : ℚ) * (d : ℚ) * (d : ℚ) := by ring
          _ ≤ 2 * (a : ℚ) * ((a : ℚ) * x) * (d : ℚ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hax_geQ (by positivity)) hdQ.le
          _ = 2 * (a : ℚ) ^ 2 * ((d : ℚ) * x) := by ring
      have hy'_pow : (a' : ℚ) / d' < (1 / 2 : ℚ) ^ (2 ^ (i + 1) + 1) := by
        have hsq : ((a : ℚ) / d) ^ 2 < ((1 / 2 : ℚ) ^ (2 ^ i + 1)) ^ 2 :=
          pow_lt_pow_left₀ hy_pow (by positivity) (by norm_num)
        have heq : 2 * ((1 / 2 : ℚ) ^ (2 ^ i + 1)) ^ 2 = (1 / 2 : ℚ) ^ (2 ^ (i + 1) + 1) := by
          rw [← pow_mul]
          have hexp : (2 ^ i + 1) * 2 = (2 ^ (i + 1) + 1) + 1 := by rw [pow_succ]; ring
          rw [hexp, pow_succ]
          ring
        linarith
      -- Denominator growth: x ≤ d + 1 ≤ 2 * d (since d > 6 * a ≥ 6), so 2 * d' ≤ (2 * d)^2.
      have hx_le_2d : x ≤ 2 * d := by
        have hx0_le : x0 ≤ d := by
          have : d + a ≤ (d + 1) * a := by nlinarith
          have : d + a - 1 < (d + 1) * a := by omega
          have : x0 < d + 1 := (Nat.div_lt_iff_lt_mul ha_pos).mpr this
          omega
        dsimp only [x]; split_ifs <;> omega
      have h2d'_le : 2 * d' ≤ (2 * d) ^ 2 := by
        dsimp only [d']; nlinarith
      -- Recurse on (k, a', d', x, i + 1)!
      have hstop' : 2 ^ (2 ^ (i + 1 + k)) ≥ 2 * b := by
        have : i + 1 + k = i + (k + 1) := by omega
        rwa [this]
      obtain ⟨S', a_r, d_r, hS'_mem, hdr_pos, hS'_sum, har_lt_b, har_lt_6, har_lt_S', hdr_le, hS'_pow⟩ :=
        ih a' d' x (i + 1) hd'_pos h6a' hy'_pow (Or.inr ⟨by omega, hy'_lt_x⟩) hstop'
      have hx_not_S' : x ∉ S' := fun hxS => by
        have := (hS'_mem x hxS).1; omega
      refine ⟨insert x S', a_r, d_r, ?_, hdr_pos, ?_, har_lt_b, har_lt_6, ?_, ?_, Or.inr ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hzS
        · exact ⟨hx_gt_prev, hx_ge7, hx_ne_b⟩
        · obtain ⟨h1, h2, h3⟩ := hS'_mem z hzS
          exact ⟨lt_trans hx_gt_prev h1, h2, h3⟩
      · rw [sum_insert hx_not_S']
        linarith
      · intro z hz
        rcases mem_insert.mp hz with rfl | hzS
        · have hS'_nn : 0 ≤ ∑ y ∈ S', (1 : ℚ) / y :=
            sum_nonneg fun y hy => by have := (hS'_mem y hy).2.1; positivity
          linarith
        · exact har_lt_S' z hzS
      · rw [card_insert_of_notMem hx_not_S', _root_.pow_succ', pow_mul]
        exact hdr_le.trans (Nat.pow_le_pow_left h2d'_le _)
      · rw [card_insert_of_notMem hx_not_S']
        rcases hS'_pow with h0 | hpow
        · simp only [h0, zero_add, Nat.add_sub_cancel]; exact h2i_lt_b
        · have hidx : i + (S'.card + 1) - 1 = i + 1 + S'.card - 1 := by omega
          rwa [hidx]

/-- Every integer `b ≥ 2` occurs as a denominator in some distinct unit fraction representation
of `1` with at most `C * log (log b) + C` terms. -/
theorem occurs_in_short_rep :
    ∃ C : ℝ, 0 < C ∧
      ∀ b : ℕ, 2 ≤ b →
        ∃ k : ℕ, 3 ≤ k ∧ (k : ℝ) ≤ C * Real.log (Real.log (max b 3 : ℕ)) + C ∧
          OccursAsDenom k b := by
  obtain ⟨C_eg, hCeg_pos, heg⟩ := short_egyptian
  let C : ℝ := 6 * C_eg + 20
  refine ⟨C, by positivity, fun b hb => ?_⟩
  have hlog3_nn : 0 ≤ Real.log (Real.log ((max b 3 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    have h3 : (3 : ℝ) ≤ (max b 3 : ℕ) := by exact_mod_cast le_max_right b 3
    have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((max b 3 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  by_cases hb7 : b < 7
  · -- Explicit representations for b ∈ {2, 3, 4, 5, 6} with k ∈ {3, 4}.
    have hcases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨3, le_rfl, by norm_num at hlog3_nn ⊢; dsimp only [C]; nlinarith,
        ⟨{2, 3, 6}, by decide, by decide, by norm_num, by decide⟩⟩
    · refine ⟨3, le_rfl, by norm_num at hlog3_nn ⊢; dsimp only [C]; nlinarith,
        ⟨{2, 3, 6}, by decide, by decide, by norm_num, by decide⟩⟩
    · refine ⟨4, by norm_num, by norm_num at hlog3_nn ⊢; dsimp only [C]; nlinarith,
        ⟨{2, 4, 6, 12}, by decide, by decide, by norm_num, by decide⟩⟩
    · refine ⟨4, by norm_num, by norm_num at hlog3_nn ⊢; dsimp only [C]; nlinarith,
        ⟨{2, 4, 5, 20}, by decide, by decide, by norm_num, by decide⟩⟩
    · refine ⟨3, le_rfl, by norm_num at hlog3_nn ⊢; dsimp only [C]; nlinarith,
        ⟨{2, 3, 6}, by decide, by decide, by norm_num, by decide⟩⟩
  · push Not at hb7
    have hmax_eq : max b 3 = b := max_eq_left (by omega)
    rw [hmax_eq]
    rw [hmax_eq] at hlog3_nn
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
    -- Start greedy avoiding b from y0 = (b - 1) / b - 1/2 - 1/3 = (b - 6) / (6 * b).
    set a0 := b - 6
    set d0 := 6 * b
    have hd0_pos : 0 < d0 := by omega
    have h6a0 : 6 * a0 < d0 := by omega
    have hy0_eq : (1 : ℚ) / 2 + (1 : ℚ) / 3 + (a0 : ℚ) / d0 + (1 : ℚ) / b = 1 := by
      have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have ha0Q : (a0 : ℚ) = (b : ℚ) - 6 := by dsimp only [a0]; rw [Nat.cast_sub (by omega)]; norm_num
      dsimp only [d0]; push_cast; rw [ha0Q]; field_simp [hbQ]; ring
    have hy0_pow : (a0 : ℚ) / d0 < (1 / 2 : ℚ) ^ (2 ^ 0 + 1) := by
      have h1 : (a0 : ℚ) / d0 < 1 / 6 := by
        rw [div_lt_div_iff₀ (by exact_mod_cast hd0_pos) (by norm_num)]
        have : (6 * a0 : ℚ) < d0 := by exact_mod_cast h6a0
        linarith
      norm_num; linarith
    have hstop : 2 ^ (2 ^ (0 + b)) ≥ 2 * b := by
      have h1 : b < 2 ^ b := Nat.lt_two_pow_self
      have h2 : 2 * b ≤ 2 ^ (b + 1) := by
        rw [_root_.pow_succ']; exact Nat.mul_le_mul_left 2 (le_of_lt h1)
      have h3 : b + 1 ≤ 2 ^ b := by omega
      calc 2 * b ≤ 2 ^ (b + 1) := h2
        _ ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by norm_num) h3
        _ = 2 ^ (2 ^ (0 + b)) := by rw [zero_add]
    obtain ⟨S, a_r, d_r, hS_mem, hdr_pos, hS_sum, har_lt_b, har_lt_6, har_lt_S, hdr_le, hS_pow⟩ :=
      greedy_avoiding_b b hb7 b a0 d0 0 0 hd0_pos h6a0 hy0_pow (Or.inl rfl) hstop
    -- Bound S.card ≤ 2 * log (log b) + 3.
    have hS_card_le : (S.card : ℝ) ≤ 2 * Real.log (Real.log (b : ℝ)) + 3 := by
      rcases hS_pow with h0 | hpow
      · rw [h0]; norm_num; linarith
      · have hpow' : 2 ^ (2 ^ (S.card - 1)) < b := by simpa only [zero_add] using hpow
        have h2p : (2 : ℝ) ^ (2 ^ (S.card - 1)) < (b : ℝ) := by exact_mod_cast hpow'
        have hlog1 := Real.log_lt_log (by positivity) h2p
        rw [Real.log_pow] at hlog1
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have h2k : ((2 ^ (S.card - 1) : ℕ) : ℝ) ≤ 2 * Real.log (b : ℝ) := by
          have : ((2 ^ (S.card - 1) : ℕ) : ℝ) * (1 / 2) ≤ ((2 ^ (S.card - 1) : ℕ) : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2.le (by positivity)
          nlinarith
        have hlog2nd := Real.log_le_log (by positivity) h2k
        rw [Nat.cast_pow, Real.log_pow, Real.log_mul (by norm_num) hlogb_pos.ne'] at hlog2nd
        norm_num at hlog2nd
        have hlog2_ub : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hcard1 : ((S.card - 1 : ℕ) : ℝ) * (1 / 2) ≤ Real.log (Real.log (b : ℝ)) + 1 := by
          have : ((S.card - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((S.card - 1 : ℕ) : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2.le (by positivity)
          linarith
        by_cases hS0 : S.card = 0
        · rw [hS0]; norm_num; linarith
        · have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hS0), Nat.cast_one]
          rw [hsub] at hcard1
          linarith
    -- Construct the base set S_base = {2, 3, b} ∪ S (disjoint!).
    have h2_not_S : 2 ∉ S := fun h => by have := (hS_mem 2 h).2.1; omega
    have h3_not_S : 3 ∉ S := fun h => by have := (hS_mem 3 h).2.1; omega
    have hb_not_S : b ∉ S := fun h => (hS_mem b h).2.2 rfl
    set S_base := insert 2 (insert 3 (insert b S))
    have hSbase_card : S_base.card = S.card + 3 := by
      rw [card_insert_of_notMem (by simp [h2_not_S]; omega),
          card_insert_of_notMem (by simp [h3_not_S]; omega),
          card_insert_of_notMem hb_not_S]
    have hSbase_pos : ∀ n ∈ S_base, 0 < n := by
      intro n hn
      simp only [S_base, mem_insert] at hn
      rcases hn with rfl | rfl | rfl | hnS
      · norm_num
      · norm_num
      · omega
      · have := (hS_mem n hnS).2.1; omega
    have hSbase_sum : ∑ n ∈ S_base, (1 : ℚ) / n + (a_r : ℚ) / d_r = 1 := by
      rw [sum_insert (by simp [h2_not_S]; omega),
          sum_insert (by simp [h3_not_S]; omega),
          sum_insert hb_not_S]
      have h2Q : (1 : ℚ) / (2 : ℕ) = 1 / 2 := by norm_num
      have h3Q : (1 : ℚ) / (3 : ℕ) = 1 / 3 := by norm_num
      rw [h2Q, h3Q]
      linarith [hS_sum, hy0_eq]
    have hb_mem_base : b ∈ S_base := by simp [S_base]
    rcases eq_or_ne a_r 0 with har0 | har_ne
    · refine ⟨S_base.card, by omega, ?_, ⟨S_base, rfl, hSbase_pos, ?_, hb_mem_base⟩⟩
      · rw [hSbase_card]; push_cast; dsimp only [C]; nlinarith
      · rw [har0] at hSbase_sum; simpa using hSbase_sum
    · have har_pos : 0 < a_r := Nat.pos_of_ne_zero har_ne
      have har_lt_dr : a_r < d_r := by
        have h1 : (a_r : ℚ) / d_r < 1 := by linarith
        rw [div_lt_one (by exact_mod_cast hdr_pos)] at h1
        exact_mod_cast h1
      have hdr_ge3 : 3 ≤ d_r := by
        have h1 : (a_r : ℚ) * 6 < d_r := by
          have := (div_lt_div_iff₀ (by exact_mod_cast hdr_pos) (by norm_num)).mp har_lt_6; linarith
        have h1n : 6 * a_r < d_r := by exact_mod_cast (show (6 * a_r : ℚ) < d_r by linarith)
        omega
      obtain ⟨T, hT_card, hT_pos, hT_sum⟩ := heg a_r d_r hdr_ge3 har_pos har_lt_dr
      -- Show T is disjoint from S_base: every z ∈ T has 1/z ≤ a_r/d_r < min(1/6, 1/b, 1/x).
      have hdisj : Disjoint S_base T := by
        rw [Finset.disjoint_left]
        intro z hzB hzT
        have h1z_le : (1 : ℚ) / z ≤ (a_r : ℚ) / d_r := by
          rw [← hT_sum]
          exact single_le_sum (f := fun m : ℕ => (1 : ℚ) / m)
            (fun m hm => by have := hT_pos m hm; positivity) hzT
        simp only [S_base, mem_insert] at hzB
        rcases hzB with rfl | rfl | rfl | hzS
        · have : (1 : ℚ) / 6 < (1 : ℚ) / (2 : ℕ) := by norm_num
          linarith
        · have : (1 : ℚ) / 6 < (1 : ℚ) / (3 : ℕ) := by norm_num
          linarith
        · linarith
        · linarith [har_lt_S z hzS]
      -- Bound log (log d_r) ≤ S.card * log 2 + log (log (12 * b)) ≤ 2 * log (log b) + 4.
      have hloglog_dr : Real.log (Real.log (d_r : ℝ)) ≤ (S.card : ℝ) * Real.log 2 + Real.log (Real.log (b : ℝ)) + 2 := by
        have hdr_le_R : (d_r : ℝ) ≤ (12 * (b : ℝ)) ^ (2 ^ S.card) := by
          have h1 : d_r ≤ (12 * b) ^ (2 ^ S.card) := by
            calc d_r ≤ 2 * d_r := by omega
              _ ≤ (2 * d0) ^ (2 ^ S.card) := hdr_le
              _ = (12 * b) ^ (2 ^ S.card) := by dsimp only [d0]; congr 1; ring
          exact_mod_cast h1
        have hlog_dr : Real.log (d_r : ℝ) ≤ ((2 ^ S.card : ℕ) : ℝ) * Real.log (12 * (b : ℝ)) := by
          calc Real.log (d_r : ℝ) ≤ Real.log ((12 * (b : ℝ)) ^ (2 ^ S.card)) :=
                Real.log_le_log (by exact_mod_cast hdr_pos) hdr_le_R
            _ = ((2 ^ S.card : ℕ) : ℝ) * Real.log (12 * (b : ℝ)) := by rw [Real.log_pow]
        have hlog12b : Real.log (12 * (b : ℝ)) ≤ 3 * Real.log (b : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity)]
          have hlog12 : Real.log 12 ≤ 3 := by
            have : Real.log (12 : ℝ) ≤ Real.log (Real.exp 3) := by
              apply Real.log_le_log (by norm_num)
              have he : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              calc (12 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
                _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            rwa [Real.log_exp] at this
          have hlogb_ge1 : (1.5 : ℝ) ≤ Real.log (b : ℝ) := by
            have h1 : Real.exp (3 / 2 : ℝ) ≤ 7 := by
              have he : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
              have h3 : Real.exp 3 ≤ 21 := by
                calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                  _ ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
                  _ ≤ 21 := by norm_num
              have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
                rw [sq, ← Real.exp_add]; norm_num
              nlinarith [Real.exp_pos (3 / 2 : ℝ)]
            have h2 : (7 : ℝ) ≤ b := by exact_mod_cast hb7
            have h3 := Real.log_le_log (Real.exp_pos _) (h1.trans h2)
            rw [Real.log_exp] at h3; linarith
          linarith
        have hlog_dr_pos : 0 < Real.log (d_r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d_r))
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
        calc Real.log (Real.log (d_r : ℝ))
            ≤ Real.log (((2 ^ S.card : ℕ) : ℝ) * (3 * Real.log (b : ℝ))) :=
              Real.log_le_log hlog_dr_pos (hlog_dr.trans (mul_le_mul_of_nonneg_left hlog12b (by positivity)))
          _ = (S.card : ℝ) * Real.log 2 + Real.log 3 + Real.log (Real.log (b : ℝ)) := by
              rw [Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
                Real.log_pow, Real.log_mul (by norm_num) hlogb_pos.ne']; ring
          _ ≤ (S.card : ℝ) * Real.log 2 + Real.log (Real.log (b : ℝ)) + 2 := by linarith
      refine ⟨(S_base ∪ T).card, ?_, ?_, ⟨S_base ∪ T, rfl, ?_, ?_, mem_union_left T hb_mem_base⟩⟩
      · rw [card_union_of_disjoint hdisj, hSbase_card]; omega
      · rw [card_union_of_disjoint hdisj, hSbase_card]; push_cast
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hSlog2 : (S.card : ℝ) * Real.log 2 ≤ (S.card : ℝ) :=
          mul_le_of_le_one_right (by positivity) hlog2_le
        dsimp only [C]
        nlinarith [hT_card, hloglog_dr, hS_card_le, hSlog2]
      · intro n hn
        rcases mem_union.mp hn with h | h
        · exact hSbase_pos n h
        · exact hT_pos n h
      · rw [sum_union hdisj, hT_sum, hSbase_sum]

/-- Lower bound for Erdős Problem #293 (Bloom–van Doorn Theorem 3):
there exists `c > 0` such that eventually `exp (exp (c * k)) ≤ v k` (equivalently `c * k ≤ log (log (v k))`). -/
theorem erdos_293_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (k : ℕ) in Filter.atTop,
      Real.exp (Real.exp (c * (k : ℝ))) ≤ (v k : ℝ) := by
  obtain ⟨C, hC_pos, hshort⟩ := occurs_in_short_rep
  let c : ℝ := 1 / (2 * C)
  refine ⟨c, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  -- Choose k₀ ≥ 2 * (C + 1) and large enough that exp(exp(c * k)) ≥ 3.
  let k₀ : ℕ := max (Nat.ceil (2 * C + 4) + 1) (Nat.ceil (2 / c) + 1)
  refine ⟨k₀, fun k hk => ?_⟩
  have hk_ge_C : 2 * C + 4 ≤ (k : ℝ) := by
    have h1 : Nat.ceil (2 * C + 4) + 1 ≤ k := (le_max_left _ _).trans hk
    have h2 : 2 * C + 4 ≤ Nat.ceil (2 * C + 4) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 * C + 4) : ℝ) ≤ k := by exact_mod_cast (by omega : Nat.ceil (2 * C + 4) ≤ k)
    linarith
  have hk_ge_c : 2 / c ≤ (k : ℝ) := by
    have h1 : Nat.ceil (2 / c) + 1 ≤ k := (le_max_right _ _).trans hk
    have h2 : 2 / c ≤ Nat.ceil (2 / c) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 / c) : ℝ) ≤ k := by exact_mod_cast (by omega : Nat.ceil (2 / c) ≤ k)
    linarith
  -- Show v k ≥ exp (exp (c * k)) by contradiction: if v k < exp (exp (c * k)), then OccursAsDenom k (v k)!
  by_contra hlt
  push Not at hlt
  have hv_ne : { m : ℕ | 2 ≤ m ∧ ¬ OccursAsDenom k m }.Nonempty := by
    refine ⟨k ^ (2 ^ (k - 1)) + 1, ?_, ?_⟩
    · have hk1 : 1 ≤ k := by
        have : (4 : ℝ) ≤ k := by linarith
        exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
      have : 1 ≤ k ^ (2 ^ (k - 1)) := Nat.one_le_pow _ _ hk1
      omega
    · rintro ⟨S, hcard, hpos, hsum, hmem⟩
      have hle := finset_denom_le_bound hpos hsum hmem
      rw [hcard] at hle; omega
  have hv_mem := Nat.sInf_mem hv_ne
  have hv_ge2 : 2 ≤ v k := hv_mem.1
  have hv_not : ¬ OccursAsDenom k (v k) := hv_mem.2
  obtain ⟨k', hk'_ge3, hk'_le, hocc'⟩ := hshort (v k) hv_ge2
  -- Show k' ≤ k!
  have hmax_lt : ((max (v k) 3 : ℕ) : ℝ) ≤ Real.exp (Real.exp (c * (k : ℝ))) := by
    have h3_le : (3 : ℝ) ≤ Real.exp (Real.exp (c * (k : ℝ))) := by
      have hck_ge2 : 2 ≤ c * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_ge_c (by positivity : 0 ≤ c)
        have heq : c * (2 / c) = 2 := by field_simp [(by positivity : c ≠ 0)]
        linarith
      have hexp1 : (2 : ℝ) ≤ Real.exp (c * (k : ℝ)) := by
        have := Real.add_one_le_exp (c * (k : ℝ)); linarith
      calc (3 : ℝ) ≤ 2 + 1 := by norm_num
        _ ≤ Real.exp (c * (k : ℝ)) + 1 := by linarith
        _ ≤ Real.exp (Real.exp (c * (k : ℝ))) := Real.add_one_le_exp _
    push_cast
    exact max_le hlt.le h3_le
  have hloglog_le : Real.log (Real.log ((max (v k) 3 : ℕ) : ℝ)) ≤ c * (k : ℝ) := by
    have hlog1 : Real.log ((max (v k) 3 : ℕ) : ℝ) ≤ Real.exp (c * (k : ℝ)) := by
      have h := Real.log_le_log (by positivity) hmax_lt
      rwa [Real.log_exp] at h
    have hlog_pos : 0 < Real.log ((max (v k) 3 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < max (v k) 3 by omega))
    have h := Real.log_le_log hlog_pos hlog1
    rwa [Real.log_exp] at h
  have hk'_le_k : k' ≤ k := by
    have hR : (k' : ℝ) ≤ (k : ℝ) := by
      calc (k' : ℝ) ≤ C * Real.log (Real.log ((max (v k) 3 : ℕ) : ℝ)) + C := hk'_le
        _ ≤ C * (c * (k : ℝ)) + C := by nlinarith
        _ = (k : ℝ) / 2 + C := by dsimp only [c]; field_simp [hC_pos.ne']
        _ ≤ (k : ℝ) := by linarith
    exact_mod_cast hR
  exact hv_not (occursAsDenom_mono (by omega) hk'_le_k hocc')

/-- Combined Main Theorem for Erdős Problem #293 (`JSP-000249`):
`log (log (v k)) ≍ k` as `k → ∞`. -/
theorem erdos_293 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ (k : ℕ) in Filter.atTop,
        c₁ * (k : ℝ) ≤ Real.log (Real.log (v k : ℝ)) ∧
        Real.log (Real.log (v k : ℝ)) ≤ c₂ * (k : ℝ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := erdos_293_lower
  obtain ⟨c₂, hc₂, hup⟩ := erdos_293_upper
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  filter_upwards [hlow, hup] with k hk_low hk_up
  refine ⟨?_, hk_up⟩
  have hlog1 : Real.exp (c₁ * (k : ℝ)) ≤ Real.log (v k : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hk_low
    rwa [Real.log_exp] at h
  have hlog2 : c₁ * (k : ℝ) ≤ Real.log (Real.log (v k : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlog1
    rwa [Real.log_exp] at h
  exact hlog2

end Erdos293
