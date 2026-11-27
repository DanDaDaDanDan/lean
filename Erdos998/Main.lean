import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Erdős Problem #998 — Harry Kesten's Bounded Remainder Theorem (1966)

Let `α` be an irrational real number and `0 ≤ u < v ≤ 1`. Consider the discrepancy
of the Kronecker sequence `{j * α}` (`j = 1, ..., n`) in the half-open interval `[u, v)`:
`D_n(α; u, v) = #{1 ≤ j ≤ n : {j * α} ∈ [u, v)} - n * (v - u)`.

We prove Kesten's Theorem (1966) (combining the sufficiency of Hecke 1922 / Ostrowski 1927
and the necessity of Kesten 1966, proved via the spectral / L² cohomological method of
Furstenberg–Keynes–Shapiro 1973 and Petersen 1973):

`∃ C, ∀ n, |D_n(α; u, v)| ≤ C  ↔  ∃ k m : ℤ, v - u = k * α + m`.

## Main definitions and results
- `Erdos998.countInIco`: count of `j ∈ {1, ..., n}` with `{j * α} ∈ [u, v)`.
- `Erdos998.HasBoundedRemainder`: uniform boundedness of `countInIco α u v n - n * (v - u)`.
- `Erdos998.hasBoundedRemainder_iff_eventually`: equivalence with eventual boundedness.
- `Erdos998.erdos_998_kesten` / `Erdos998.kesten_bounded_remainder_iff`: Kesten's theorem for `0 ≤ u < v ≤ 1`.
- `Erdos998.erdos_998_kesten_le`: corollary for all `0 ≤ u ≤ v ≤ 1`.
-/

namespace Erdos998

open scoped ENNReal Real ComplexConjugate
open MeasureTheory Set Filter Topology AddCircle

/-! ### 1. Definitions and Basic Bridges -/

/-- The number of `j ∈ {1, ..., n}` such that the fractional part `{(j : ℝ) * α}` lies in `[u, v)`. -/
noncomputable def countInIco (α u v : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j ↦
    u ≤ Int.fract ((j + 1 : ℕ) * α) ∧ Int.fract ((j + 1 : ℕ) * α) < v).card

/-- Equivalent formulation of `countInIco` indexed over `Finset.Icc 1 n`. -/
theorem countInIco_eq_Icc (α u v : ℝ) (n : ℕ) :
    countInIco α u v n =
      ((Finset.Icc 1 n).filter fun j : ℕ ↦
        u ≤ Int.fract ((j : ℝ) * α) ∧ Int.fract ((j : ℝ) * α) < v).card := by
  unfold countInIco
  refine Finset.card_bij (fun j _ ↦ j + 1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨Nat.succ_pos j, hj.1⟩, hj.2⟩
  · intro j₁ _ j₂ _ h
    exact Nat.succ_injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
    refine ⟨j - 1, ⟨?_, ?_⟩, Nat.sub_add_cancel hj.1.1⟩
    · omega
    · simpa [Nat.sub_add_cancel hj.1.1] using hj.2

/-- The interval `[u, v)` has bounded remainder with respect to irrational rotation by `α`. -/
def HasBoundedRemainder (α u v : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, |(countInIco α u v n : ℝ) - (n : ℝ) * (v - u)| ≤ C

/-- Bounded remainder holds for all `n : ℕ` iff it holds eventually as `n → ∞`. -/
theorem hasBoundedRemainder_iff_eventually (α u v : ℝ) :
    HasBoundedRemainder α u v ↔
      ∃ C : ℝ, ∀ᶠ n in atTop, |(countInIco α u v n : ℝ) - (n : ℝ) * (v - u)| ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, Eventually.of_forall hC⟩
  · rintro ⟨C, hC⟩
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n ↦ |(countInIco α u v n : ℝ) - (n : ℝ) * (v - u)|)
    refine ⟨max C M, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left C M)
    · have hn' : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun k ↦ |(countInIco α u v k : ℝ) - (k : ℝ) * (v - u)|) hn').trans
        (le_max_right C M)

/-! ### 2. Indicator Cocycle and Hecke–Ostrowski Sufficiency -/

/-- Real indicator of `[u, v)` on fractional parts. -/
private noncomputable def indIco (u v x : ℝ) : ℝ :=
  if u ≤ Int.fract x ∧ Int.fract x < v then 1 else 0

/-- Mean-zero cocycle on `ℝ`: `1_{[u, v)}({x}) - (v - u)`. -/
private noncomputable def fReal (u v x : ℝ) : ℝ :=
  indIco u v x - (v - u)

private lemma fReal_periodic (u v : ℝ) : Function.Periodic (fReal u v) 1 := by
  intro x
  simp only [fReal, indIco, Int.fract_add_one]

private lemma fReal_add_int (u v x : ℝ) (k : ℤ) : fReal u v (x + k) = fReal u v x := by
  simp only [fReal, indIco, Int.fract_add_intCast]

private lemma sum_fReal_eq_discrepancy (α u v : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, fReal u v (((j + 1 : ℕ) : ℝ) * α) =
      (countInIco α u v n : ℝ) - (n : ℝ) * (v - u) := by
  unfold fReal
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  simp only [indIco, countInIco, Finset.sum_boole]

/-- For `w ∈ [0, 1]` and `r ∈ [0, 1)`, `{r - w}` equals `r - w` if `w ≤ r` and `r - w + 1` if `r < w`. -/
private lemma fract_sub_of_mem_Ico {r w : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Int.fract (r - w) = if w ≤ r then r - w else r - w + 1 := by
  split_ifs with h
  · rw [Int.fract_eq_self]
    exact ⟨by linarith, by linarith⟩
  · push Not at h
    have h1 : Int.fract (r - w) = Int.fract (r - w + (1 : ℤ)) := (Int.fract_add_intCast (r - w) 1).symm
    rw [h1, Int.cast_one, Int.fract_eq_self]
    exact ⟨by linarith, by linarith⟩

/-- Key Hecke identity: for `0 ≤ u ≤ v ≤ 1`,
`1_{[u, v)}({x}) - (v - u) = {x - v} - {x - u}` for every `x : ℝ`. -/
private lemma fReal_eq_fract_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (x : ℝ) :
    fReal u v x = Int.fract (x - v) - Int.fract (x - u) := by
  unfold fReal indIco
  set r := Int.fract x
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r < 1 := Int.fract_lt_one x
  have hx_sub : ∀ w : ℝ, Int.fract (x - w) = Int.fract (r - w) := fun w ↦ by
    have h : x - w = (r - w) + (⌊x⌋ : ℤ) := by
      dsimp [r]
      rw [Int.fract]
      ring
    rw [h, Int.fract_add_intCast]
  rw [hx_sub v, hx_sub u, fract_sub_of_mem_Ico hr0 hr1 (hu.trans huv) hv,
    fract_sub_of_mem_Ico hr0 hr1 hu (huv.trans hv)]
  by_cases h1 : u ≤ r
  · by_cases h2 : r < v
    · have h2' : ¬ v ≤ r := not_le.mpr h2
      simp only [h1, h2, h2', and_self, ↓reduceIte]
      ring
    · have h2' : v ≤ r := not_lt.mp h2
      simp only [h1, h2, h2', and_false, ↓reduceIte]
      ring
  · have h2 : ¬ v ≤ r := fun hv_le ↦ h1 (huv.trans hv_le)
    simp only [h1, h2, false_and, ↓reduceIte]
    ring

/-- Sufficiency (Hecke 1922 / Ostrowski 1927): if `v - u = k * α + m` with `k, m : ℤ`,
then `[u, v)` has bounded remainder with explicit bound `|k|`. -/
theorem hasBoundedRemainder_of_eq_mul_add {α u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (k m : ℤ) (hkm : v - u = (k : ℝ) * α + (m : ℝ)) :
    HasBoundedRemainder α u v := by
  by_cases hk : 0 ≤ k
  · set p : ℕ := k.toNat
    have hp : (p : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk
    let h : ℝ → ℝ := fun x ↦ ∑ r ∈ Finset.range p, Int.fract (x + (r : ℝ) * α - v)
    have hh_bounds : ∀ x : ℝ, 0 ≤ h x ∧ h x ≤ (p : ℝ) := fun x ↦ by
      constructor
      · exact Finset.sum_nonneg fun r _ ↦ Int.fract_nonneg _
      · calc h x ≤ ∑ _r ∈ Finset.range p, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ (Int.fract_lt_one _).le
          _ = (p : ℝ) := by simp
    have hh_step : ∀ x : ℝ, h (x + α) - h x = -fReal u v x := fun x ↦ by
      have h1 : h (x + α) - h x =
          ∑ r ∈ Finset.range p,
            (Int.fract (x + ((r + 1 : ℕ) : ℝ) * α - v) - Int.fract (x + (r : ℝ) * α - v)) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring_nf
      rw [h1, Finset.sum_range_sub (fun r ↦ Int.fract (x + (r : ℝ) * α - v)) p]
      have hend : x + (p : ℝ) * α - v = (x - u) + (-m : ℤ) := by
        rw [hp]
        push_cast
        linarith
      rw [hend, Int.fract_add_intCast, Nat.cast_zero, zero_mul, add_zero, fReal_eq_fract_sub hu huv hv]
      ring
    refine ⟨(p : ℝ), fun n ↦ ?_⟩
    rw [← sum_fReal_eq_discrepancy]
    have htele : ∑ j ∈ Finset.range n, fReal u v (((j + 1 : ℕ) : ℝ) * α) =
        h α - h (((n + 1 : ℕ) : ℝ) * α) := by
      have hsub : ∀ j ∈ Finset.range n,
          fReal u v (((j + 1 : ℕ) : ℝ) * α) =
            -(h (((j + 1 + 1 : ℕ) : ℝ) * α) - h (((j + 1 : ℕ) : ℝ) * α)) := fun j _ ↦ by
        have harg : (((j + 1 + 1 : ℕ) : ℝ) * α) = (((j + 1 : ℕ) : ℝ) * α) + α := by
          push_cast; ring
        rw [harg, hh_step, neg_neg]
      rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib,
        Finset.sum_range_sub (fun j ↦ h (((j + 1 : ℕ) : ℝ) * α)) n]
      simp only [zero_add, Nat.cast_one, one_mul, neg_sub]
    rw [htele, abs_le]
    have hb1 := hh_bounds α
    have hb2 := hh_bounds (((n + 1 : ℕ) : ℝ) * α)
    exact ⟨by linarith, by linarith⟩
  · push Not at hk
    set p : ℕ := (-k).toNat
    have hp : (p : ℝ) = -(k : ℝ) := by
      have h0 : 0 ≤ -k := by omega
      exact_mod_cast Int.toNat_of_nonneg h0
    let h : ℝ → ℝ := fun x ↦ ∑ r ∈ Finset.range p, Int.fract (x + (r : ℝ) * α - u)
    have hh_bounds : ∀ x : ℝ, 0 ≤ h x ∧ h x ≤ (p : ℝ) := fun x ↦ by
      constructor
      · exact Finset.sum_nonneg fun r _ ↦ Int.fract_nonneg _
      · calc h x ≤ ∑ _r ∈ Finset.range p, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ (Int.fract_lt_one _).le
          _ = (p : ℝ) := by simp
    have hh_step : ∀ x : ℝ, h (x + α) - h x = fReal u v x := fun x ↦ by
      have h1 : h (x + α) - h x =
          ∑ r ∈ Finset.range p,
            (Int.fract (x + ((r + 1 : ℕ) : ℝ) * α - u) - Int.fract (x + (r : ℝ) * α - u)) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring_nf
      rw [h1, Finset.sum_range_sub (fun r ↦ Int.fract (x + (r : ℝ) * α - u)) p]
      have hend : x + (p : ℝ) * α - u = (x - v) + (m : ℤ) := by
        rw [hp]
        linarith
      rw [hend, Int.fract_add_intCast, Nat.cast_zero, zero_mul, add_zero, fReal_eq_fract_sub hu huv hv]
    refine ⟨(p : ℝ), fun n ↦ ?_⟩
    rw [← sum_fReal_eq_discrepancy]
    have htele : ∑ j ∈ Finset.range n, fReal u v (((j + 1 : ℕ) : ℝ) * α) =
        h (((n + 1 : ℕ) : ℝ) * α) - h α := by
      have hsub : ∀ j ∈ Finset.range n,
          fReal u v (((j + 1 : ℕ) : ℝ) * α) =
            h (((j + 1 + 1 : ℕ) : ℝ) * α) - h (((j + 1 : ℕ) : ℝ) * α) := fun j _ ↦ by
        have harg : (((j + 1 + 1 : ℕ) : ℝ) * α) = (((j + 1 : ℕ) : ℝ) * α) + α := by
          push_cast; ring
        rw [harg, hh_step]
      rw [Finset.sum_congr rfl hsub,
        Finset.sum_range_sub (fun j ↦ h (((j + 1 : ℕ) : ℝ) * α)) n]
      simp only [zero_add, Nat.cast_one, one_mul]
    rw [htele, abs_le]
    have hb1 := hh_bounds α
    have hb2 := hh_bounds (((n + 1 : ℕ) : ℝ) * α)
    exact ⟨by linarith, by linarith⟩

/-! ### 3. Kronecker Density and Uniform Birkhoff Bound -/

/-- Elementary pigeonhole Kronecker density: for irrational `α`, any `x : ℝ` and `δ > 0`,
there exists `m ≥ 1` such that `{m * α - x} ∈ (0, δ)`. -/
private lemma exists_nat_pos_fract_sub_mem_Ioo {α : ℝ} (hα : Irrational α)
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < Int.fract ((m : ℝ) * α - x) ∧ Int.fract ((m : ℝ) * α - x) < δ := by
  set δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ')
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN
    have : (0 : ℝ) < 1 / δ' := by positivity
    linarith
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ' := by
    rw [div_lt_iff₀ hN_real_pos]
    have := (div_lt_iff₀ hδ'_pos).mp hN
    linarith
  -- Pigeonhole on `j ∈ {0, ..., N}` mapped to `⌊N * {j * α}⌋₊ ∈ {0, ..., N - 1}`
  let bucket : ℕ → ℕ := fun j ↦ ⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊
  have hmaps : Set.MapsTo bucket (↑(Finset.range (N + 1))) (↑(Finset.range N)) := by
    intro j _
    simp only [Finset.mem_coe, Finset.mem_range, bucket]
    exact (Nat.floor_lt (by positivity)).mpr
      (by nlinarith [Int.fract_lt_one ((j : ℝ) * α)])
  have hcard : (Finset.range N).card < (Finset.range (N + 1)).card := by
    simp
  obtain ⟨j₁, hj₁, j₂, hj₂, hj_ne, hbuck⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- Ensure `i₁ < i₂` by symmetry
  wlog hi : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hj_ne.symm hbuck.symm (lt_of_le_of_ne (not_lt.mp hi) hj_ne.symm)
  set q : ℕ := j₂ - j₁
  have hq_pos : 1 ≤ q := by omega
  have hq_cast : (q : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := Nat.cast_sub hi.le
  -- Fractional parts of `j₁ * α` and `j₂ * α` are distinct (by irrationality) and within `1 / N`
  have hfract_ne : Int.fract ((j₁ : ℝ) * α) ≠ Int.fract ((j₂ : ℝ) * α) := by
    intro heq
    have hdiff : ((q : ℝ)) * α = (⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋ : ℤ) := by
      have h1 : (j₁ : ℝ) * α = ⌊(j₁ : ℝ) * α⌋ + Int.fract ((j₁ : ℝ) * α) := by
        rw [Int.fract]; ring
      have h2 : (j₂ : ℝ) * α = ⌊(j₂ : ℝ) * α⌋ + Int.fract ((j₂ : ℝ) * α) := by
        rw [Int.fract]; ring
      push_cast
      rw [hq_cast]
      linarith
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : α = (((⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋ : ℤ) : ℚ) / (q : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hq_ne, mul_comm]
      push_cast at hdiff
      exact hdiff
    exact hα.ne_rat _ hrat
  have hclose : |Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α)| < 1 / (N : ℝ) := by
    set b : ℕ := bucket j₁
    have hb1 : (b : ℝ) ≤ (N : ℝ) * Int.fract ((j₁ : ℝ) * α) :=
      Nat.floor_le (by positivity)
    have hb1' : (N : ℝ) * Int.fract ((j₁ : ℝ) * α) < (b : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb2 : (b : ℝ) ≤ (N : ℝ) * Int.fract ((j₂ : ℝ) * α) := by
      rw [hbuck]; exact Nat.floor_le (by positivity)
    have hb2' : (N : ℝ) * Int.fract ((j₂ : ℝ) * α) < (b : ℝ) + 1 := by
      rw [hbuck]; exact Nat.lt_floor_add_one _
    rw [abs_lt, lt_div_iff₀ hN_real_pos, ← neg_div, div_lt_iff₀ hN_real_pos]
    constructor <;> nlinarith
  set a : ℝ := Int.fract x
  have ha0 : 0 ≤ a := Int.fract_nonneg x
  have ha1 : a < 1 := Int.fract_lt_one x
  rcases lt_or_gt_of_ne hfract_ne with hlt | hgt
  · -- Case 1: `{j₁ * α} < {j₂ * α}`, so `q * α ≡ ε (mod 1)` with `0 < ε < δ'`
    set ε : ℝ := Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α)
    have hε_pos : 0 < ε := sub_pos.mpr hlt
    have hε_lt : ε < δ' := by
      have : ε < 1 / (N : ℝ) := by
        simpa [ε, abs_of_pos hε_pos] using hclose
      exact this.trans hinv_lt
    have hqα_int : (q : ℝ) * α - ε = ((⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋ : ℤ) : ℝ) := by
      dsimp [ε]
      rw [hq_cast, Int.fract, Int.fract]
      push_cast
      ring
    set t : ℕ := ⌊a / ε⌋₊ + 1
    have ht_pos : 1 ≤ t := Nat.succ_pos _
    have ht_gt : a < (t : ℝ) * ε := by
      have := Nat.lt_floor_add_one (a / ε)
      have hcast : (t : ℝ) = (⌊a / ε⌋₊ : ℝ) + 1 := by simp [t]
      rw [hcast]
      exact (div_lt_iff₀ hε_pos).mp this
    have ht_le : (t : ℝ) * ε ≤ a + ε := by
      have := Nat.floor_le (div_nonneg ha0 hε_pos.le)
      have hcast : (t : ℝ) = (⌊a / ε⌋₊ : ℝ) + 1 := by simp [t]
      rw [hcast, add_mul, one_mul]
      have := (le_div_iff₀ hε_pos).mp this
      linarith
    have hdiff_pos : 0 < (t : ℝ) * ε - a := sub_pos.mpr ht_gt
    have hdiff_lt_δ : (t : ℝ) * ε - a < δ := by linarith
    have hdiff_lt_one : (t : ℝ) * ε - a < 1 := by linarith
    have hdecomp : ((t * q : ℕ) : ℝ) * α - x =
        ((t : ℝ) * ε - a) +
          (((t : ℤ) * (⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋) - ⌊x⌋ : ℤ) : ℝ) := by
      have hx : x - (⌊x⌋ : ℝ) = a := rfl
      have hqα : (q : ℝ) * α = ((⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋ : ℤ) : ℝ) + ε := by
        linarith
      push_cast
      rw [mul_assoc, hqα]
      push_cast
      linarith
    refine ⟨t * q, Nat.mul_pos ht_pos hq_pos, ?_, ?_⟩
    · rw [hdecomp, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hdiff_pos.le, hdiff_lt_one⟩]
      exact hdiff_pos
    · rw [hdecomp, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hdiff_pos.le, hdiff_lt_one⟩]
      exact hdiff_lt_δ
  · -- Case 2: `{j₂ * α} < {j₁ * α}`, so `q * α ≡ -ε (mod 1)` with `0 < ε < δ' ≤ 1/2`
    set ε : ℝ := Int.fract ((j₁ : ℝ) * α) - Int.fract ((j₂ : ℝ) * α)
    have hε_pos : 0 < ε := sub_pos.mpr hgt
    have hε_lt : ε < δ' := by
      have : ε < 1 / (N : ℝ) := by
        have hneg : -(Int.fract ((j₂ : ℝ) * α) - Int.fract ((j₁ : ℝ) * α)) = ε := by ring
        rw [abs_lt] at hclose
        linarith
      exact this.trans hinv_lt
    have hqα_int : (q : ℝ) * α + ε = ((⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋ : ℤ) : ℝ) := by
      dsimp [ε]
      rw [hq_cast, Int.fract, Int.fract]
      push_cast
      ring
    have hratio_gt : (2 : ℝ) < (2 - a) / ε := by
      rw [lt_div_iff₀ hε_pos]
      linarith
    set c : ℕ := ⌈(2 - a) / ε⌉₊
    have hc_ge : 3 ≤ c := by
      have h2 : (2 : ℕ) < c := Nat.lt_ceil.mpr (by simpa using hratio_gt)
      omega
    set t : ℕ := c - 1
    have ht_pos : 1 ≤ t := by omega
    have ht_lt_c : t < c := by omega
    have ht_lt : (t : ℝ) * ε < 2 - a := by
      have h1 : (t : ℝ) < (2 - a) / ε := Nat.lt_ceil.mp ht_lt_c
      exact (lt_div_iff₀ hε_pos).mp h1
    have ht_ge : 2 - a ≤ (t : ℝ) * ε + ε := by
      have hc_eq : (c : ℝ) = (t : ℝ) + 1 := by
        have : c = t + 1 := by omega
        exact_mod_cast this
      have h1 : (2 - a) / ε ≤ (c : ℝ) := Nat.le_ceil _
      rw [hc_eq] at h1
      have h2 := (div_le_iff₀ hε_pos).mp h1
      linarith
    have hdiff_pos : 0 < 2 - a - (t : ℝ) * ε := sub_pos.mpr ht_lt
    have hdiff_lt_δ : 2 - a - (t : ℝ) * ε < δ := by linarith
    have hdiff_lt_one : 2 - a - (t : ℝ) * ε < 1 := by linarith
    have hdecomp : ((t * q : ℕ) : ℝ) * α - x =
        (2 - a - (t : ℝ) * ε) +
          (((t : ℤ) * (⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋) - ⌊x⌋ - 2 : ℤ) : ℝ) := by
      have hx : x - (⌊x⌋ : ℝ) = a := rfl
      have hqα : (q : ℝ) * α = ((⌊(j₂ : ℝ) * α⌋ - ⌊(j₁ : ℝ) * α⌋ : ℤ) : ℝ) - ε := by
        linarith
      push_cast
      rw [mul_assoc, hqα]
      push_cast
      linarith
    refine ⟨t * q, Nat.mul_pos ht_pos hq_pos, ?_, ?_⟩
    · rw [hdecomp, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hdiff_pos.le, hdiff_lt_one⟩]
      exact hdiff_pos
    · rw [hdecomp, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨hdiff_pos.le, hdiff_lt_one⟩]
      exact hdiff_lt_δ

/-- Birkhoff sum on `ℝ`: `∑_{j=0}^{n-1} fReal u v (x + j * α)`. -/
private noncomputable def birkhoffReal (α u v : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, fReal u v (x + (j : ℝ) * α)

/-- Right-continuity of `x ↦ fReal u v x` at every `y : ℝ` when `0 ≤ u` and `v ≤ 1`. -/
private lemma fReal_right_const {u v : ℝ} (hv : v ≤ 1) (y : ℝ) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → fReal u v (y + ε) = fReal u v y := by
  set r := Int.fract y with hr_def
  have hr0 : 0 ≤ r := Int.fract_nonneg y
  have hr1 : r < 1 := Int.fract_lt_one y
  have hfract_add : ∀ ε : ℝ, 0 < ε → r + ε < 1 → Int.fract (y + ε) = r + ε := fun ε hε hlt ↦ by
    have hy : y + ε = (r + ε) + (⌊y⌋ : ℤ) := by
      dsimp [r]; rw [Int.fract]; ring
    rw [hy, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨by linarith, hlt⟩
  by_cases h1 : r < u
  · refine ⟨min (u - r) (1 - r), lt_min (sub_pos.mpr h1) (sub_pos.mpr hr1), fun ε hε hδ ↦ ?_⟩
    have hlt1 : r + ε < 1 := by linarith [lt_of_lt_of_le hδ (min_le_right _ _)]
    have hltu : r + ε < u := by linarith [lt_of_lt_of_le hδ (min_le_left _ _)]
    simp only [fReal, indIco, hfract_add ε hε hlt1, ← hr_def]
    have ha : ¬ u ≤ r := not_le.mpr h1
    have hb : ¬ u ≤ r + ε := not_le.mpr hltu
    simp only [ha, hb, false_and, ↓reduceIte]
  · push Not at h1
    by_cases h2 : r < v
    · refine ⟨v - r, sub_pos.mpr h2, fun ε hε hδ ↦ ?_⟩
      have hltv : r + ε < v := by linarith
      have hlt1 : r + ε < 1 := hltv.trans_le hv
      simp only [fReal, indIco, hfract_add ε hε hlt1, ← hr_def]
      have ha : u ≤ r + ε := by linarith
      simp only [h1, h2, ha, hltv, and_self, ↓reduceIte]
    · push Not at h2
      refine ⟨1 - r, sub_pos.mpr hr1, fun ε hε hδ ↦ ?_⟩
      have hlt1 : r + ε < 1 := by linarith
      simp only [fReal, indIco, hfract_add ε hε hlt1, ← hr_def]
      have ha : ¬ r < v := not_lt.mpr h2
      have hb : ¬ r + ε < v := not_lt.mpr (by linarith)
      simp only [ha, hb, and_false, ↓reduceIte]

/-- Right-constancy of the `n`-th Birkhoff sum at any `x : ℝ`. -/
private lemma birkhoffReal_right_const {α u v : ℝ} (hv : v ≤ 1) (n : ℕ) (x : ℝ) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → birkhoffReal α u v n (x + ε) = birkhoffReal α u v n x := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [birkhoffReal]⟩
  | succ n ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ₂, hδ₂, h₂⟩ := fReal_right_const hv (x + (n : ℝ) * α)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hδ ↦ ?_⟩
    simp only [birkhoffReal, Finset.sum_range_succ]
    have hstep1 : ∑ j ∈ Finset.range n, fReal u v (x + ε + (j : ℝ) * α) =
        ∑ j ∈ Finset.range n, fReal u v (x + (j : ℝ) * α) :=
      h₁ ε hε (lt_of_lt_of_le hδ (min_le_left _ _))
    have hstep2 : fReal u v (x + ε + (n : ℝ) * α) = fReal u v (x + (n : ℝ) * α) := by
      have : x + ε + (n : ℝ) * α = (x + (n : ℝ) * α) + ε := by ring
      rw [this]
      exact h₂ ε hε (lt_of_lt_of_le hδ (min_le_right _ _))
    rw [hstep1, hstep2]

/-- Uniform bound on all shifted Birkhoff sums `|S_n(x)| ≤ 2 * C` from bounded remainder at `0`. -/
private lemma abs_birkhoffReal_le {α u v C : ℝ} (hα : Irrational α) (hv : v ≤ 1)
    (hC : ∀ n : ℕ, |(countInIco α u v n : ℝ) - (n : ℝ) * (v - u)| ≤ C) (n : ℕ) (x : ℝ) :
    |birkhoffReal α u v n x| ≤ 2 * C := by
  obtain ⟨δ, hδ, hconst⟩ := birkhoffReal_right_const (α := α) (u := u) hv n x
  obtain ⟨m, hm, hε_pos, hε_lt⟩ := exists_nat_pos_fract_sub_mem_Ioo hα x hδ
  set ε : ℝ := Int.fract ((m : ℝ) * α - x)
  have hshift : birkhoffReal α u v n ((m : ℝ) * α) = birkhoffReal α u v n (x + ε) := by
    unfold birkhoffReal
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : (m : ℝ) * α + (j : ℝ) * α = (x + ε + (j : ℝ) * α) + (⌊(m : ℝ) * α - x⌋ : ℤ) := by
      dsimp [ε]; rw [Int.fract]; ring
    rw [harg, fReal_add_int]
  rw [← hconst ε hε_pos hε_lt, ← hshift]
  -- Write `m = m' + 1` so `birkhoffReal n ((m' + 1) * α) = D_{m' + n} - D_{m'}`
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hsplit : birkhoffReal α u v n (((m' + 1 : ℕ) : ℝ) * α) =
      ((countInIco α u v (m' + n) : ℝ) - ((m' + n : ℕ) : ℝ) * (v - u)) -
        ((countInIco α u v m' : ℝ) - (m' : ℝ) * (v - u)) := by
    rw [← sum_fReal_eq_discrepancy, ← sum_fReal_eq_discrepancy, Finset.sum_range_add,
      add_sub_cancel_left]
    unfold birkhoffReal
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hsplit]
  calc |((countInIco α u v (m' + n) : ℝ) - ((m' + n : ℕ) : ℝ) * (v - u)) -
          ((countInIco α u v m' : ℝ) - (m' : ℝ) * (v - u))|
      ≤ |(countInIco α u v (m' + n) : ℝ) - ((m' + n : ℕ) : ℝ) * (v - u)| +
          |(countInIco α u v m' : ℝ) - (m' : ℝ) * (v - u)| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC (m' + n)) (hC m')
    _ = 2 * C := by ring

/-! ### 4. Fourier Analysis on `AddCircle (1 : ℝ)` and Cesàro Averaging -/

private local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Multiplicativity of `fourier n` in the circle argument. -/
private lemma fourier_apply_add (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Power law for `fourier k` evaluated at `j • a`. -/
private lemma fourier_apply_nsmul (k : ℤ) (a : AddCircle (1 : ℝ)) (j : ℕ) :
    fourier k (j • a) = (fourier k a) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, fourier_apply_add, pow_succ, ih]

/-- Translation formula for Fourier coefficients on `AddCircle 1`:
`fourierCoeff (fun x ↦ h (x + a)) k = fourier k a * fourierCoeff h k`. -/
private lemma fourierCoeff_translate (h : AddCircle (1 : ℝ) → ℂ) (a : AddCircle (1 : ℝ)) (k : ℤ) :
    fourierCoeff (fun x ↦ h (x + a)) k = fourier k a * fourierCoeff h k := by
  unfold fourierCoeff
  simp only [smul_eq_mul]
  have harg : ∀ x : AddCircle (1 : ℝ),
      fourier (-k) x * h (x + a) = fourier k a * (fourier (-k) (x + a) * h (x + a)) := fun x ↦ by
    have h1 : fourier (-k) x = fourier (-k) (x + a) * fourier k a := by
      have : x = (x + a) + (-a) := by abel
      conv_lhs => rw [this, fourier_apply_add]
      congr 1
      simp only [fourier_apply, smul_neg, neg_smul, neg_neg]
    rw [h1]
    ring
  simp_rw [harg]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (μ := haarAddCircle) (fun x ↦ fourier (-k) x * h x) a

/-- For irrational `α` and `k ≠ 0`, `fourier k (α : AddCircle 1) ≠ 1`. -/
private lemma fourier_irrational_ne_one {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    fourier k (α : AddCircle (1 : ℝ)) ≠ 1 := by
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have h2piI : (2 : ℂ) * ↑π * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (2 : ℂ) * ↑π * Complex.I * ((k : ℂ) * (α : ℂ)) =
      (2 : ℂ) * ↑π * Complex.I * (m : ℂ) := by
    linear_combination hm
  have h2 : (k : ℂ) * (α : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI h1
  have h3 : (k : ℝ) * α = (m : ℝ) := by
    have := congr_arg Complex.re h2
    simpa using this
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hrat : α = (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hk', mul_comm]
    exact h3
  exact hα.ne_rat _ hrat

/-- Cesàro average of `‖w ^ n - 1‖ ^ 2` tends to `2` for any unit-modulus `w ≠ 1`. -/
private lemma tendsto_cesaro_norm_pow_sub_one_sq {w : ℂ} (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ‖w ^ n - 1‖ ^ 2) atTop (nhds 2) := by
  have hterm : ∀ n : ℕ, ‖w ^ n - 1‖ ^ 2 = 2 - 2 * (w ^ n).re := fun n ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hnorm : (w ^ n).re * (w ^ n).re + (w ^ n).im * (w ^ n).im = 1 := by
      have : ‖w ^ n‖ ^ 2 = 1 := by rw [norm_pow, hw_norm, one_pow, one_pow]
      rwa [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith
  have hw_sub_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / (ε * ‖w - 1‖))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)
  have hsum : ∑ n ∈ Finset.range N, ‖w ^ n - 1‖ ^ 2 =
      2 * (N : ℝ) - 2 * (∑ n ∈ Finset.range N, w ^ n).re := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Complex.re_sum]
    ring
  rw [Real.dist_eq, hsum]
  have hsimpl : (1 / (N : ℝ)) * (2 * (N : ℝ) - 2 * (∑ n ∈ Finset.range N, w ^ n).re) - 2 =
      -(2 / (N : ℝ)) * (∑ n ∈ Finset.range N, w ^ n).re := by
    field_simp
    ring
  rw [hsimpl, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have hgeom : ‖∑ n ∈ Finset.range N, w ^ n‖ ≤ 2 / ‖w - 1‖ := by
    have hg : (∑ n ∈ Finset.range N, w ^ n) * (w - 1) = w ^ N - 1 := geom_sum_mul w N
    have hnorm_eq : ‖∑ n ∈ Finset.range N, w ^ n‖ * ‖w - 1‖ = ‖w ^ N - 1‖ := by
      rw [← norm_mul, hg]
    rw [le_div_iff₀ hw_sub_pos, hnorm_eq]
    calc ‖w ^ N - 1‖ ≤ ‖w ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw_norm, one_pow, norm_one]; norm_num
  have hre : |(∑ n ∈ Finset.range N, w ^ n).re| ≤ 2 / ‖w - 1‖ :=
    (Complex.abs_re_le_norm _).trans hgeom
  calc (2 / (N : ℝ)) * |(∑ n ∈ Finset.range N, w ^ n).re|
      ≤ (2 / (N : ℝ)) * (2 / ‖w - 1‖) := by gcongr
    _ = 4 / ((N : ℝ) * ‖w - 1‖) := by ring
    _ < ε := by
        rw [div_lt_iff₀ (mul_pos hN_pos hw_sub_pos)]
        have h1 : 4 / (ε * ‖w - 1‖) < (N : ℝ) := lt_of_lt_of_le hN₀ hN_ge
        have h2 := (div_lt_iff₀ (mul_pos hε hw_sub_pos)).mp h1
        linarith

/-- Lift of the real cocycle `fReal u v` to `AddCircle (1 : ℝ)` taking values in `ℂ`. -/
private noncomputable def fCirc (u v : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (fun x ↦ (fReal u v x : ℂ))

private lemma fCirc_coe (u v x : ℝ) : fCirc u v (x : AddCircle (1 : ℝ)) = (fReal u v x : ℂ) := by
  have hcoe : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    change -(x : ℝ) + Int.fract x ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨-⌊x⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract]
    ring
  rw [hcoe, fCirc, AddCircle.liftIco_coe_apply]
  · simp only [fReal, indIco, Int.fract_fract]
  · exact ⟨Int.fract_nonneg x, by simpa using Int.fract_lt_one x⟩

private lemma measurable_fReal (u v : ℝ) : Measurable (fReal u v) := by
  unfold fReal indIco
  have hfract : Measurable (Int.fract : ℝ → ℝ) := by
    change Measurable (fun x : ℝ ↦ x - (⌊x⌋ : ℝ))
    have hfloor : Measurable (fun x : ℝ ↦ ⌊x⌋) := Monotone.measurable fun _ _ h ↦ Int.floor_mono h
    exact measurable_id.sub (measurable_from_top.comp hfloor)
  have hset : MeasurableSet {x : ℝ | u ≤ Int.fract x ∧ Int.fract x < v} := by
    change MeasurableSet (Int.fract ⁻¹' Set.Ico u v)
    exact measurableSet_Ico.preimage hfract
  exact (Measurable.ite hset measurable_const measurable_const).sub measurable_const

private lemma measurable_fCirc (u v : ℝ) : Measurable (fCirc u v) := by
  have hcomp : fCirc u v =
      (fun r : ℝ ↦ (fReal u v r : ℂ)) ∘ Subtype.val ∘ (AddCircle.measurableEquivIco (1 : ℝ) 0) := by
    rfl
  rw [hcomp]
  exact (Complex.continuous_ofReal.measurable.comp (measurable_fReal u v)).comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

private lemma norm_fCirc_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (z : AddCircle (1 : ℝ)) : ‖fCirc u v z‖ ≤ 2 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [fCirc_coe, Complex.norm_real, Real.norm_eq_abs]
    unfold fReal indIco
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma memLp_fCirc {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    MemLp (fCirc u v) 2 haarAddCircle :=
  MemLp.of_bound (measurable_fCirc u v).aestronglyMeasurable 2
    (ae_of_all _ (norm_fCirc_le hu huv hv))

/-- The 0-th Fourier coefficient of `fCirc u v` vanishes for `0 ≤ u ≤ v ≤ 1`. -/
private lemma fourierCoeff_fCirc_zero {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    fourierCoeff (fCirc u v) 0 = 0 := by
  rw [fourierCoeff_eq_intervalIntegral (fCirc u v) 0 0]
  simp only [div_one, one_smul, neg_zero, fourier_zero, smul_eq_mul, one_mul, zero_add]
  have hcongr : ∫ x in (0 : ℝ)..1, fCirc u v (x : AddCircle (1 : ℝ)) =
      ∫ x in (0 : ℝ)..1, ((Set.Ioc u v).indicator (fun _ : ℝ ↦ (1 : ℂ)) x - ((v - u : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne_u : ∀ᵐ x : ℝ ∂volume, x ≠ u := ae_iff.mpr (by simp)
    have hne_v : ∀ᵐ x : ℝ ∂volume, x ≠ v := ae_iff.mpr (by simp)
    have hne_1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne_u, hne_v, hne_1] with x hxu hxv hx1 hx
    rw [fCirc_coe]
    have hx0 : 0 ≤ x := hx.1.le
    have hxlt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hxlt1⟩
    unfold fReal indIco
    rw [hfr, Complex.ofReal_sub]
    congr 1
    by_cases hmem : x ∈ Set.Ioc u v
    · have h1 : u ≤ x ∧ x < v := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hxv⟩
      simp [h1, hmem]
    · have h1 : ¬ (u ≤ x ∧ x < v) := by
        intro ⟨hux, hxv'⟩
        exact hmem ⟨lt_of_le_of_ne hux hxu.symm, hxv'.le⟩
      simp [h1, hmem]
  rw [hcongr, intervalIntegral.integral_of_le zero_le_one]
  have hint1 : IntegrableOn ((Set.Ioc u v).indicator (fun _ : ℝ ↦ (1 : ℂ))) (Set.Ioc 0 1) volume :=
    (integrableOn_const (by simp)).indicator measurableSet_Ioc
  have hint2 : IntegrableOn (fun _ : ℝ ↦ ((v - u : ℝ) : ℂ)) (Set.Ioc 0 1) volume :=
    integrableOn_const (by simp)
  rw [integral_sub hint1 hint2, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hu hv)]
  simp only [setIntegral_const, Measure.real, Real.volume_Ioc, mul_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv), sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
    Complex.real_smul, Complex.ofReal_one, one_mul, sub_self]

/-- Circle-lifted Birkhoff sum `S_n(x) = ∑_{j=0}^{n-1} fCirc (x + j • α)`. -/
private noncomputable def birkhoffCirc (α u v : ℝ) (n : ℕ) : AddCircle (1 : ℝ) → ℂ :=
  fun x ↦ ∑ j ∈ Finset.range n, fCirc u v (x + (j : ℕ) • (α : AddCircle (1 : ℝ)))

private lemma birkhoffCirc_coe (α u v : ℝ) (n : ℕ) (r : ℝ) :
    birkhoffCirc α u v n (r : AddCircle (1 : ℝ)) = (birkhoffReal α u v n r : ℂ) := by
  unfold birkhoffCirc birkhoffReal
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (r : AddCircle (1 : ℝ)) + (j : ℕ) • (α : AddCircle (1 : ℝ)) =
      ((r + (j : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add, nsmul_eq_mul]
  rw [harg, fCirc_coe]

private lemma measurable_birkhoffCirc (α u v : ℝ) (n : ℕ) :
    Measurable (birkhoffCirc α u v n) := by
  unfold birkhoffCirc
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_fCirc u v).comp (measurable_id.add measurable_const)

private lemma fourierCoeff_birkhoffCirc {α u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (n : ℕ) (k : ℤ) :
    fourierCoeff (birkhoffCirc α u v n) k =
      (∑ j ∈ Finset.range n, (fourier k (α : AddCircle (1 : ℝ))) ^ j) *
        fourierCoeff (fCirc u v) k := by
  have hint : ∀ j ∈ Finset.range n,
      Integrable (fun x : AddCircle (1 : ℝ) ↦ fCirc u v (x + j • (α : AddCircle (1 : ℝ))))
        haarAddCircle := fun j _ ↦ by
    have hmp := measurePreserving_add_right haarAddCircle (j • (α : AddCircle (1 : ℝ)))
    exact ((memLp_fCirc hu huv hv).comp_measurePreserving hmp).integrable one_le_two
  have hsum : birkhoffCirc α u v n =
      ∑ j ∈ Finset.range n, (fun x : AddCircle (1 : ℝ) ↦
        fCirc u v (x + j • (α : AddCircle (1 : ℝ)))) := by
    ext x
    simp [birkhoffCirc]
  rw [hsum, fourierCoeff.sum _ _ hint, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierCoeff_translate, fourier_apply_nsmul]

/-! ### 5. Kesten's Necessity Proof (Furstenberg–Keynes–Shapiro / Petersen) -/

/-- Necessity (Kesten 1966): if `α` is irrational and `[u, v)` (`0 ≤ u ≤ v ≤ 1`) has bounded
remainder, then `v - u = k * α + m` for some integers `k, m : ℤ`. -/
theorem exists_eq_mul_add_of_hasBoundedRemainder {α u v : ℝ} (hα : Irrational α)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hbr : HasBoundedRemainder α u v) :
    ∃ k m : ℤ, v - u = (k : ℝ) * α + (m : ℝ) := by
  obtain ⟨C, hC⟩ := hbr
  have hC_nonneg : 0 ≤ C := by
    have := hC 0
    simp only [countInIco, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_mul, sub_zero, abs_zero] at this
    exact this
  -- Step 1: Uniform bound `‖S_n x‖ ≤ 2 * C` on `AddCircle 1`
  have hS_bound : ∀ (n : ℕ) (x : AddCircle (1 : ℝ)), ‖birkhoffCirc α u v n x‖ ≤ 2 * C := by
    intro n x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [birkhoffCirc_coe, Complex.norm_real, Real.norm_eq_abs]
      exact abs_birkhoffReal_le hα hv hC n r
  -- Step 2: Define candidate `ℓ²` Fourier coefficients `c` of the transfer function `g`
  let z : ℤ → ℂ := fun k ↦ fourier k (α : AddCircle (1 : ℝ))
  let c : ℤ → ℂ := fun k ↦ if k = 0 then 0 else fourierCoeff (fCirc u v) k / (z k - 1)
  have hz_norm : ∀ k : ℤ, ‖z k‖ = 1 := fun k ↦ Circle.norm_coe _
  have hz_ne : ∀ {k : ℤ}, k ≠ 0 → z k ≠ 1 := fun hk ↦ fourier_irrational_ne_one hα hk
  -- Step 3: Finite Bessel inequality for each `S_n`, then Cesàro average as `N → ∞`
  have hc_finset : ∀ F : Finset ℤ, ∑ k ∈ F, ‖c k‖ ^ 2 ≤ 2 * C ^ 2 := by
    intro F
    set F' : Finset ℤ := F.erase 0
    have hF_eq : ∑ k ∈ F, ‖c k‖ ^ 2 = ∑ k ∈ F', ‖c k‖ ^ 2 := by
      by_cases h0 : (0 : ℤ) ∈ F
      · rw [← Finset.add_sum_erase F _ h0]
        simp [c, F']
      · simp [F', Finset.erase_eq_of_notMem h0]
    rw [hF_eq]
    -- For each `n`, `∑ k ∈ F', ‖(z k)^n - 1‖^2 * ‖c k‖^2 ≤ (2 * C)^2`
    have hBessel : ∀ n : ℕ,
        ∑ k ∈ F', ‖(z k) ^ n - 1‖ ^ 2 * ‖c k‖ ^ 2 ≤ (2 * C) ^ 2 := by
      intro n
      have hSn_mem : MemLp (birkhoffCirc α u v n) 2 haarAddCircle :=
        MemLp.of_bound (measurable_birkhoffCirc α u v n).aestronglyMeasurable (2 * C)
          (ae_of_all _ (hS_bound n))
      have hparseval := hasSum_sq_fourierCoeff hSn_mem.toLp
      have hsum_le : ∑ k ∈ F', ‖fourierCoeff (hSn_mem.toLp : AddCircle (1 : ℝ) → ℂ) k‖ ^ 2 ≤
          ∫ t : AddCircle (1 : ℝ), ‖(hSn_mem.toLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂haarAddCircle :=
        sum_le_hasSum F' (fun _ _ ↦ sq_nonneg _) hparseval
      have hint_le :
          ∫ t : AddCircle (1 : ℝ), ‖(hSn_mem.toLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂haarAddCircle ≤
            (2 * C) ^ 2 := by
        have hcongr :
            ∫ t : AddCircle (1 : ℝ), ‖(hSn_mem.toLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂haarAddCircle =
              ∫ t : AddCircle (1 : ℝ), ‖birkhoffCirc α u v n t‖ ^ 2 ∂haarAddCircle := by
          refine integral_congr_ae ?_
          filter_upwards [hSn_mem.coeFn_toLp] with t ht
          rw [ht]
        rw [hcongr]
        calc ∫ t : AddCircle (1 : ℝ), ‖birkhoffCirc α u v n t‖ ^ 2 ∂haarAddCircle
            ≤ ∫ _t : AddCircle (1 : ℝ), (2 * C) ^ 2 ∂haarAddCircle := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun t ↦ ?_)
              exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound n t) 2
          _ = (2 * C) ^ 2 := by simp
      have hterm_eq : ∀ k ∈ F',
          ‖(z k) ^ n - 1‖ ^ 2 * ‖c k‖ ^ 2 =
            ‖fourierCoeff (hSn_mem.toLp : AddCircle (1 : ℝ) → ℂ) k‖ ^ 2 := fun k hk ↦ by
        have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
        have hfc : fourierCoeff (hSn_mem.toLp : AddCircle (1 : ℝ) → ℂ) k =
            fourierCoeff (birkhoffCirc α u v n) k :=
          congr_fun (fourierCoeff_congr_ae hSn_mem.coeFn_toLp) k
        rw [hfc, fourierCoeff_birkhoffCirc hu huv hv n k]
        have hgeom : ∑ j ∈ Finset.range n, (z k) ^ j = ((z k) ^ n - 1) / (z k - 1) := by
          rw [eq_div_iff (sub_ne_zero.mpr (hz_ne hk0))]
          exact geom_sum_mul (z k) n
        change ‖(z k) ^ n - 1‖ ^ 2 * ‖c k‖ ^ 2 =
          ‖(∑ j ∈ Finset.range n, (z k) ^ j) * fourierCoeff (fCirc u v) k‖ ^ 2
        rw [hgeom, div_mul_eq_mul_div, mul_div_assoc, norm_mul, mul_pow]
        simp only [c, hk0, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm_eq]
      exact hsum_le.trans hint_le
    -- Average over `n ∈ Finset.range N`
    have hAvg_le : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ F', ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ‖(z k) ^ n - 1‖ ^ 2) * ‖c k‖ ^ 2 ≤
          (2 * C) ^ 2 := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hrew : ∑ k ∈ F',
            ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ‖(z k) ^ n - 1‖ ^ 2) * ‖c k‖ ^ 2 =
          (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ k ∈ F', ‖(z k) ^ n - 1‖ ^ 2 * ‖c k‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
      rw [hrew]
      calc (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ k ∈ F', ‖(z k) ^ n - 1‖ ^ 2 * ‖c k‖ ^ 2
          ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.range N, (2 * C) ^ 2 := by
            gcongr with n _
            exact hBessel n
        _ = (2 * C) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
    -- Take the limit as `N → ∞`
    have htend : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ F',
          ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ‖(z k) ^ n - 1‖ ^ 2) * ‖c k‖ ^ 2)
        atTop (nhds (∑ k ∈ F', 2 * ‖c k‖ ^ 2)) := by
      refine tendsto_finsetSum F' fun k hk ↦ ?_
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      exact (tendsto_cesaro_norm_pow_sub_one_sq (hz_norm k) (hz_ne hk0)).mul_const _
    have hlim_le : ∑ k ∈ F', 2 * ‖c k‖ ^ 2 ≤ (2 * C) ^ 2 :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨1, hAvg_le⟩)
    rw [← Finset.mul_sum] at hlim_le
    linarith
  -- Step 4: Construct `g ∈ L²(AddCircle 1)` with Fourier coefficients `c`
  have hc_memℓp : Memℓp c 2 := by
    apply memℓp_gen' (C := 2 * C ^ 2)
    intro F
    simpa [ENNReal.toReal_ofNat] using hc_finset F
  let c_lp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨c, hc_memℓp⟩
  let g_lp : Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))) := fourierBasis.repr.symm c_lp
  let g : AddCircle (1 : ℝ) → ℂ := g_lp
  have hg_coeff : ∀ k : ℤ, fourierCoeff g k = c k := fun k ↦ by
    have h1 := fourierBasis_repr g_lp k
    have h2 : fourierBasis.repr g_lp = c_lp := LinearIsometryEquiv.apply_symm_apply _ c_lp
    rw [h2] at h1
    exact h1.symm
  -- Step 5: Verify `g (x + α) - g x =ᵐ fCirc u v x` via equality of Fourier coefficients in `L²`
  have hg_mem : MemLp g 2 haarAddCircle := Lp.memLp g_lp
  have hg_shift_mem : MemLp (fun x ↦ g (x + (α : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hg_mem.comp_measurePreserving (measurePreserving_add_right haarAddCircle (α : AddCircle (1 : ℝ)))
  have hdiff_mem : MemLp (fun x ↦ g (x + (α : AddCircle (1 : ℝ))) - g x) 2 haarAddCircle :=
    hg_shift_mem.sub hg_mem
  have hf_mem : MemLp (fCirc u v) 2 haarAddCircle := memLp_fCirc hu huv hv
  have hLp_eq : hdiff_mem.toLp = hf_mem.toLp := by
    apply fourierBasis.repr.injective
    ext k
    rw [fourierBasis_repr, fourierBasis_repr]
    rw [congr_fun (fourierCoeff_congr_ae hdiff_mem.coeFn_toLp) k,
      congr_fun (fourierCoeff_congr_ae hf_mem.coeFn_toLp) k]
    have hsub_coeff :
        fourierCoeff (fun x ↦ g (x + (α : AddCircle (1 : ℝ))) - g x) k =
          fourierCoeff (fun x ↦ g (x + (α : AddCircle (1 : ℝ)))) k - fourierCoeff g k := by
      have hi1 : Integrable (fun x ↦ g (x + (α : AddCircle (1 : ℝ)))) haarAddCircle :=
        hg_shift_mem.integrable one_le_two
      have hi2 : Integrable g haarAddCircle := hg_mem.integrable one_le_two
      unfold fourierCoeff
      simp only [smul_eq_mul, mul_sub]
      exact integral_sub (by simpa [smul_eq_mul] using hi1.fourier_smul (-k))
        (by simpa [smul_eq_mul] using hi2.fourier_smul (-k))
    rw [hsub_coeff, fourierCoeff_translate, hg_coeff]
    by_cases hk0 : k = 0
    · subst hk0
      simp [c, fourierCoeff_fCirc_zero hu huv hv]
    · simp only [c, hk0, ↓reduceIte]
      change z k * (fourierCoeff (fCirc u v) k / (z k - 1)) -
          fourierCoeff (fCirc u v) k / (z k - 1) = fourierCoeff (fCirc u v) k
      have hne : z k - 1 ≠ 0 := sub_ne_zero.mpr (hz_ne hk0)
      field_simp [hne]
  have hcohom_ae : ∀ᵐ x ∂haarAddCircle,
      g (x + (α : AddCircle (1 : ℝ))) - g x = fCirc u v x := by
    have h1 := hdiff_mem.coeFn_toLp
    have h2 := hf_mem.coeFn_toLp
    have h3 : (hdiff_mem.toLp : AddCircle (1 : ℝ) → ℂ) = (hf_mem.toLp : AddCircle (1 : ℝ) → ℂ) :=
      congr_arg (fun F : Lp ℂ 2 haarAddCircle ↦ (F : AddCircle (1 : ℝ) → ℂ)) hLp_eq
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx1, h3, hx2]
  -- Step 6: Take real part `gReal x = (g x).re` and form the eigenfunction `φ x = exp(2πi gReal x)`
  let gReal : AddCircle (1 : ℝ) → ℝ := fun x ↦ (g x).re
  let φ : AddCircle (1 : ℝ) → ℂ := fun x ↦ Complex.exp (2 * ↑π * Complex.I * (gReal x : ℂ))
  have hφ_norm : ∀ x : AddCircle (1 : ℝ), ‖φ x‖ = 1 := fun x ↦ by
    dsimp [φ]
    have harg : (2 : ℂ) * ↑π * Complex.I * (gReal x : ℂ) = (((2 * π * gReal x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hφ_meas : AEStronglyMeasurable φ haarAddCircle := by
    have hgReal_meas : AEStronglyMeasurable gReal haarAddCircle :=
      Complex.reCLM.continuous.comp_aestronglyMeasurable hg_mem.aestronglyMeasurable
    have hexp_cont : Continuous (fun r : ℝ ↦ Complex.exp (2 * ↑π * Complex.I * (r : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hexp_cont.comp_aestronglyMeasurable hgReal_meas
  have hφ_mem : MemLp φ 2 haarAddCircle :=
    MemLp.of_bound hφ_meas 1 (ae_of_all _ fun x ↦ (hφ_norm x).le)
  -- Since `‖φ‖_{L²} = 1 ≠ 0`, some Fourier coefficient `fourierCoeff φ k` is nonzero
  have hex_k : ∃ k : ℤ, fourierCoeff φ k ≠ 0 := by
    by_contra hall
    push Not at hall
    have htsum := tsum_sq_fourierCoeff hφ_mem.toLp
    have hzero : ∑' k : ℤ, ‖fourierCoeff (hφ_mem.toLp : AddCircle (1 : ℝ) → ℂ) k‖ ^ 2 = 0 := by
      have : ∀ k : ℤ, ‖fourierCoeff (hφ_mem.toLp : AddCircle (1 : ℝ) → ℂ) k‖ ^ 2 = 0 := fun k ↦ by
        rw [congr_fun (fourierCoeff_congr_ae hφ_mem.coeFn_toLp) k, hall k, norm_zero, zero_pow two_ne_zero]
      simp [this]
    have hone : ∫ t : AddCircle (1 : ℝ), ‖(hφ_mem.toLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂haarAddCircle = 1 := by
      have hcongr :
          ∫ t : AddCircle (1 : ℝ), ‖(hφ_mem.toLp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂haarAddCircle =
            ∫ t : AddCircle (1 : ℝ), ‖φ t‖ ^ 2 ∂haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [hφ_mem.coeFn_toLp] with t ht
        rw [ht]
      rw [hcongr]
      simp [hφ_norm]
    rw [hzero, hone] at htsum
    exact zero_ne_one htsum
  obtain ⟨k, hk_ne⟩ := hex_k
  -- Step 7: Eigenfunction identity `φ (x + α) =ᵐ exp(-2πi(v - u)) * φ x`
  have hφ_shift_ae : ∀ᵐ x ∂haarAddCircle,
      φ (x + (α : AddCircle (1 : ℝ))) =
        Complex.exp (-(2 * ↑π * Complex.I * ((v - u : ℝ) : ℂ))) * φ x := by
    filter_upwards [hcohom_ae] with x hx
    have hre : gReal (x + (α : AddCircle (1 : ℝ))) - gReal x = (fCirc u v x).re := by
      dsimp [gReal]
      rw [← Complex.sub_re, hx]
    have h_ind_int : ∃ n : ℤ, (fCirc u v x).re = (n : ℝ) - (v - u) := by
      induction x using QuotientAddGroup.induction_on with
      | H r =>
        rw [fCirc_coe, Complex.ofReal_re]
        unfold fReal indIco
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    obtain ⟨n, hn⟩ := h_ind_int
    have hg_eq : gReal (x + (α : AddCircle (1 : ℝ))) = gReal x + (n : ℝ) - (v - u) := by
      linarith
    dsimp [φ]
    rw [hg_eq]
    have harg : (2 : ℂ) * ↑π * Complex.I * (((gReal x + (n : ℝ) - (v - u) : ℝ) : ℂ)) =
        -(2 * ↑π * Complex.I * ((v - u : ℝ) : ℂ)) +
          (2 * ↑π * Complex.I * (gReal x : ℂ)) +
            ((n : ℂ) * (2 * ↑π * Complex.I)) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Compare `k`-th Fourier coefficients of both sides
  have hcoeff_eq :
      fourier k (α : AddCircle (1 : ℝ)) * fourierCoeff φ k =
        Complex.exp (-(2 * ↑π * Complex.I * ((v - u : ℝ) : ℂ))) * fourierCoeff φ k := by
    rw [← fourierCoeff_translate, ← fourierCoeff.const_mul]
    exact congr_fun (fourierCoeff_congr_ae hφ_shift_ae) k
  have hexp_eq :
      Complex.exp (2 * ↑π * Complex.I * (k : ℂ) * (α : ℂ)) =
        Complex.exp (-(2 * ↑π * Complex.I * ((v - u : ℝ) : ℂ))) := by
    have hcancel := mul_right_cancel₀ hk_ne hcoeff_eq
    simpa [fourier_coe_apply, div_one] using hcancel
  have hexp_one :
      Complex.exp (2 * ↑π * Complex.I * ((k : ℂ) * (α : ℂ) + ((v - u : ℝ) : ℂ))) = 1 := by
    have harg : (2 : ℂ) * ↑π * Complex.I * ((k : ℂ) * (α : ℂ) + ((v - u : ℝ) : ℂ)) =
        (2 * ↑π * Complex.I * (k : ℂ) * (α : ℂ)) +
          (2 * ↑π * Complex.I * ((v - u : ℝ) : ℂ)) := by ring
    rw [harg, Complex.exp_add, hexp_eq, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [Complex.exp_eq_one_iff] at hexp_one
  obtain ⟨m, hm⟩ := hexp_one
  have h2piI : (2 : ℂ) * ↑π * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 : ℂ) * ↑π * Complex.I * ((k : ℂ) * (α : ℂ) + ((v - u : ℝ) : ℂ)) =
      (2 : ℂ) * ↑π * Complex.I * (m : ℂ) := by
    linear_combination hm
  have hc_eq : (k : ℂ) * (α : ℂ) + ((v - u : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI hmul
  have hr_eq : (k : ℝ) * α + (v - u) = (m : ℝ) := by
    have := congr_arg Complex.re hc_eq
    simpa using this
  refine ⟨-k, m, ?_⟩
  push_cast
  linarith

/-! ### 6. Main Theorems (Kesten 1966 / Erdős Problem #998) -/

/-- **Kesten's Bounded Remainder Theorem (1966) / Erdős Problem #998**:
For irrational `α` and `0 ≤ u < v ≤ 1`, the interval `[u, v)` has bounded remainder with
respect to the Kronecker sequence `{j * α}` if and only if `v - u = k * α + m` for some
integers `k, m : ℤ`. -/
theorem erdos_998_kesten {α u v : ℝ} (hα : Irrational α)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    HasBoundedRemainder α u v ↔ ∃ k m : ℤ, v - u = (k : ℝ) * α + (m : ℝ) :=
  ⟨exists_eq_mul_add_of_hasBoundedRemainder hα hu huv.le hv,
    fun ⟨k, m, hkm⟩ ↦ hasBoundedRemainder_of_eq_mul_add hu huv.le hv k m hkm⟩

/-- Alias for `erdos_998_kesten`. -/
theorem kesten_bounded_remainder_iff {α u v : ℝ} (hα : Irrational α)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    HasBoundedRemainder α u v ↔ ∃ k m : ℤ, v - u = (k : ℝ) * α + (m : ℝ) :=
  erdos_998_kesten hα hu huv hv

/-- Corollary for all `0 ≤ u ≤ v ≤ 1` (including the degenerate case `u = v`). -/
theorem erdos_998_kesten_le {α u v : ℝ} (hα : Irrational α)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    HasBoundedRemainder α u v ↔ ∃ k m : ℤ, v - u = (k : ℝ) * α + (m : ℝ) :=
  ⟨exists_eq_mul_add_of_hasBoundedRemainder hα hu huv hv,
    fun ⟨k, m, hkm⟩ ↦ hasBoundedRemainder_of_eq_mul_add hu huv hv k m hkm⟩

end Erdos998
