import Erdos293.SumProduct
import Erdos293.GoldbachSieve
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Nat Real

namespace Erdos293

/-!
# Bounded Schnirelmann Theorem and Semipractical Representations

This file proves:
1. `schnirelmann_step`, `schnirelmann_iter`, `schnirelmann_cover`: elementary bounded
   Schnirelmann theorem on `[1, N]`.
2. `exists_semipractical_params`: there exist absolute constants `K, y₀, C_N > 0, c_B > 0`
   such that for all `y ≥ y₀`, setting
   `N_y = (Nat.lcmUpto y) ^ 2 * (2 ^ Nat.log 2 y) ^ 6` and `B_y = 2 ^ Nat.primeCounting y`:
   - `N_y ≤ exp (C_N * y)`,
   - `B_y ≥ exp (c_B * y / log y)`,
   - every `m ∈ [1, B_y]` can be written as a sum of at most `K` fractions `u / w` with
     `u ∣ N_y`, `u > 0`, `w > 0`.
-/

/-! ### Part 1: Semipractical Representation Predicate -/

/-- `IsSemipractical N K m` means `m` can be written as a sum of at most `K` positive fractions
`u / w` whose numerators `u` divide `N`. -/
def IsSemipractical (N K m : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), L.length ≤ K ∧
    (∀ p ∈ L, p.1 ∣ N ∧ 0 < p.1 ∧ 0 < p.2) ∧
    (L.map (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)).sum = (m : ℚ)

lemma isSemipractical_zero (N K : ℕ) : IsSemipractical N K 0 :=
  ⟨[], Nat.zero_le K, fun _ h => absurd h (List.not_mem_nil), by simp⟩

lemma isSemipractical_mono {N K₁ K₂ m : ℕ} (hle : K₁ ≤ K₂) (h : IsSemipractical N K₁ m) :
    IsSemipractical N K₂ m := by
  obtain ⟨L, hlen, hmem, hsum⟩ := h
  exact ⟨L, hlen.trans hle, hmem, hsum⟩

lemma isSemipractical_add {N K₁ K₂ m₁ m₂ : ℕ}
    (h1 : IsSemipractical N K₁ m₁) (h2 : IsSemipractical N K₂ m₂) :
    IsSemipractical N (K₁ + K₂) (m₁ + m₂) := by
  obtain ⟨L₁, hlen₁, hmem₁, hsum₁⟩ := h1
  obtain ⟨L₂, hlen₂, hmem₂, hsum₂⟩ := h2
  refine ⟨L₁ ++ L₂, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hmem₁ p h
    · exact hmem₂ p h
  · rw [List.map_append, List.sum_append, hsum₁, hsum₂, Nat.cast_add]

lemma isSemipractical_of_dvd {N m : ℕ} (hm : 0 < m) (hdvd : m ∣ N) :
    IsSemipractical N 1 m := by
  refine ⟨[(m, 1)], le_rfl, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hdvd, hm, by norm_num⟩
  · simp

/-- Base-`D` representation shows every `m < D ^ 6` is a sum of at most `6` divisors of `N`
provided `D ≤ y` and `Nat.lcmUpto y * D ^ 6 ∣ N`. -/
private lemma isSemipractical_small {y D N m : ℕ}
    (hD_pos : 0 < D) (hD_le : D ≤ y) (hN : Nat.lcmUpto y * D ^ 6 ∣ N) (hm : m < D ^ 6) :
    IsSemipractical N 6 m := by
  -- Prove by induction on k ≤ 6 that any m < D ^ k is a sum of ≤ k terms dividing lcmUpto y * D ^ k.
  suffices ∀ k : ℕ, k ≤ 6 → ∀ x < D ^ k, IsSemipractical N k x by
    exact this 6 le_rfl m hm
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; exact isSemipractical_zero N 0
  | succ k ih =>
    intro hk x hx
    -- Write x = (x % D) + D * (x / D) — wait: better, write x = q * D ^ k + r with q < D, r < D ^ k!
    have hDk_pos : 0 < D ^ k := pow_pos hD_pos k
    set q := x / D ^ k
    set r := x % D ^ k
    have hx_eq : r + q * D ^ k = x := by
      have h1 := Nat.div_add_mod x (D ^ k)
      dsimp only [q, r]
      linarith [mul_comm (D ^ k) (x / D ^ k)]
    have hr_lt : r < D ^ k := Nat.mod_lt x hDk_pos
    have hq_lt : q < D := by
      have : q * D ^ k < D * D ^ k := by
        calc q * D ^ k ≤ x := Nat.div_mul_le_self x (D ^ k)
          _ < D ^ (k + 1) := hx
          _ = D * D ^ k := _root_.pow_succ' D k
      exact (Nat.mul_lt_mul_right hDk_pos).mp this
    have hr_rep : IsSemipractical N k r := ih (by omega) r hr_lt
    rw [← hx_eq]
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, add_zero]
      exact isSemipractical_mono (by omega) hr_rep
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      have hq_dvd_lcm : q ∣ Nat.lcmUpto y := by
        unfold Nat.lcmUpto
        exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hq_pos, le_trans (le_of_lt hq_lt) hD_le⟩)
      have hDk_dvd : D ^ k ∣ D ^ 6 := Nat.pow_dvd_pow D (by omega)
      have hterm_dvd : q * D ^ k ∣ N :=
        dvd_trans (mul_dvd_mul hq_dvd_lcm hDk_dvd) hN
      exact isSemipractical_add hr_rep (isSemipractical_of_dvd (Nat.mul_pos hq_pos hDk_pos) hterm_dvd)

/-- Every `y`-good prime `p` is `IsSemipractical N 3 p` whenever `(primorial y) ^ 2 ∣ N`. -/
private lemma isSemipractical_of_good_prime {y N p : ℕ}
    (hN : (primorial y) ^ 2 ∣ N) (hgood : IsGoodPrime y p) :
    IsSemipractical N 3 p := by
  obtain ⟨u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂, hdvd⟩ := hgood
  obtain ⟨w, hw⟩ := hdvd
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    rw [hw0, mul_zero] at hw
    omega
  have hu₁_pos : 0 < u₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero y) (Nat.dvd_of_mem_divisors hu₁))
  have hv₁_pos : 0 < v₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero y) (Nat.dvd_of_mem_divisors hv₁))
  have hu₂_pos : 0 < u₂ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero y) (Nat.dvd_of_mem_divisors hu₂))
  have hv₂_pos : 0 < v₂ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero y) (Nat.dvd_of_mem_divisors hv₂))
  have h1_dvd : u₁ * v₁ ∣ N := by
    refine dvd_trans ?_ hN
    rw [sq]; exact mul_dvd_mul (Nat.dvd_of_mem_divisors hu₁) (Nat.dvd_of_mem_divisors hv₁)
  have h2_dvd : u₂ * v₂ ∣ N := by
    refine dvd_trans ?_ hN
    rw [sq]; exact mul_dvd_mul (Nat.dvd_of_mem_divisors hu₂) (Nat.dvd_of_mem_divisors hv₂)
  refine ⟨[(u₁ * v₁, w), (u₂ * v₂, w), (1, w)], le_rfl, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨h1_dvd, Nat.mul_pos hu₁_pos hv₁_pos, hw_pos⟩
    · exact ⟨h2_dvd, Nat.mul_pos hu₂_pos hv₂_pos, hw_pos⟩
    · exact ⟨one_dvd N, by norm_num, hw_pos⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hw_ne : (w : ℚ) ≠ 0 := by exact_mod_cast hw_pos.ne'
    have hwQ : ((u₁ * v₁ : ℕ) : ℚ) + ((u₂ * v₂ : ℕ) : ℚ) + (1 : ℕ) = (p : ℚ) * w := by
      exact_mod_cast hw
    field_simp [hw_ne]
    linarith

/-! ### Part 2: Bounded Schnirelmann Theorem -/

/-- Finset sumset `A ⊕ B = {a + b | a ∈ A, b ∈ B}`. -/
def finsetAdd (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

/-- Iterated `t`-fold sumset of `A` (with `iterSum A 0 = {0}`). -/
def iterSum (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 => finsetAdd (iterSum A t) A

private lemma zero_mem_finsetAdd {A B : Finset ℕ} (hA : 0 ∈ A) (hB : 0 ∈ B) :
    0 ∈ finsetAdd A B := by
  exact mem_image.mpr ⟨(0, 0), mem_product.mpr ⟨hA, hB⟩, zero_add 0⟩

private lemma zero_mem_iterSum {A : Finset ℕ} (hA : 0 ∈ A) (t : ℕ) :
    0 ∈ iterSum A t := by
  induction t with
  | zero => exact mem_singleton_self 0
  | succ k ih => exact zero_mem_finsetAdd ih hA

/-- Bounded Schnirelmann inequality on `[1, N]`:
if `0 ∈ A`, `0 ∈ B`, `|A ∩ [1, n]| ≥ α n` and `|B ∩ [1, n]| ≥ β n` for all `n ≤ N`,
then `|(A + B) ∩ [1, n]| ≥ (α + β - α β) n` for all `n ≤ N`. -/
lemma schnirelmann_step {A B : Finset ℕ} {N : ℕ} {α β : ℝ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (hβ1 : β ≤ 1)
    (hA : ∀ n ≤ N, α * (n : ℝ) ≤ ((A.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ))
    (hB : ∀ n ≤ N, β * (n : ℝ) ≤ ((B.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ)) :
    ∀ n ≤ N, (α + β - α * β) * (n : ℝ) ≤
      (((finsetAdd A B).filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := by
  intro n hn
  set An := A.filter (· ≤ n)
  let L := An.sort (· ≤ ·)
  have hL_len : L.length = An.card := length_sort _
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ An := fun x => mem_sort (· ≤ ·)
  have hL_strict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp (An.pairwise_sort (· ≤ ·)) i j hi hj hij
    have hne : L[i] ≠ L[j] := List.pairwise_iff_getElem.mp (An.sort_nodup (· ≤ ·)) i j hi hj hij
    omega
  have h0An : 0 ∈ An := mem_filter.mpr ⟨hA0, Nat.zero_le n⟩
  have hL_pos : 0 < L.length := by rw [hL_len]; exact card_pos.mpr ⟨0, h0An⟩
  have hL0 : L[0]'hL_pos = 0 := by
    by_contra hne
    have h0L : 0 ∈ L := (hL_mem 0).mpr h0An
    obtain ⟨j, hj, hj0⟩ := List.getElem_of_mem h0L
    have hj_pos : 0 < j := by
      by_contra h
      have hjz : j = 0 := by omega
      subst hjz
      exact hne hj0
    have hlt := List.pairwise_iff_getElem.mp hL_strict 0 j hL_pos hj hj_pos
    omega
  set A1 := A.filter (fun x => 1 ≤ x ∧ x ≤ n)
  have hAn_eq : An = insert 0 A1 := by
    ext x
    simp only [An, A1, mem_filter, mem_insert]
    by_cases hx0 : x = 0
    · subst hx0; simp [hA0]
    · simp [hx0]; omega
  have h0_not_A1 : 0 ∉ A1 := by simp [A1]
  have hL_len_eq : L.length = A1.card + 1 := by
    rw [hL_len, hAn_eq, card_insert_of_notMem h0_not_A1]
  -- Define endpoint function e(i) = if i < L.length then L[i] else n + 1.
  let e : ℕ → ℕ := fun i => if h : i < L.length then L[i] else n + 1
  have he_lt : ∀ i < L.length, e i < e (i + 1) := by
    intro i hi
    dsimp only [e]
    simp only [hi, ↓reduceDIte]
    split_ifs with hi1
    · exact List.pairwise_iff_getElem.mp hL_strict i (i + 1) hi hi1 (Nat.lt_succ_self i)
    · have hmem : L[i] ∈ An := (hL_mem _).mp (List.getElem_mem hi)
      have hle : L[i] ≤ n := (mem_filter.mp hmem).2
      omega
  have he_mono : ∀ i j, i < j → j ≤ L.length → e i < e j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ k ih =>
      rcases (show i = k ∨ i < k by omega) with rfl | hlt
      · exact he_lt i (by omega)
      · exact lt_trans (ih hlt (by omega)) (he_lt k (by omega))
  -- Gap lengths g(i) = e(i + 1) - e(i) - 1.
  let g : ℕ → ℕ := fun i => e (i + 1) - e i - 1
  have hg_sum : ∑ i ∈ range L.length, g i = n - A1.card := by
    -- ∑ (e(i+1) - e(i)) = e(L.length) - e(0) = (n + 1) - 0 = n + 1, and subtracting 1 L.length times gives n + 1 - (A1.card + 1) = n - A1.card.
    have htel : ∑ i ∈ range L.length, (g i + 1) = n + 1 := by
      have h1 : ∀ i ∈ range L.length, g i + 1 = e (i + 1) - e i := by
        intro i hi
        have hlt := he_lt i (mem_range.mp hi)
        dsimp only [g]; omega
      rw [sum_congr rfl h1]
      have h2 : ∀ k ≤ L.length, ∑ i ∈ range k, (e (i + 1) - e i) = e k - e 0 := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [sum_range_succ, ih (by omega)]
          have h0m : e 0 ≤ e m := by
            rcases eq_or_ne m 0 with rfl | hm0
            · exact le_rfl
            · exact le_of_lt (he_mono 0 m (Nat.pos_of_ne_zero hm0) (by omega))
          have hm1 : e m ≤ e (m + 1) := le_of_lt (he_lt m (by omega))
          omega
      have h3 := h2 L.length le_rfl
      have he0 : e 0 = 0 := by dsimp only [e]; simp [hL_pos, hL0]
      have heL : e L.length = n + 1 := by dsimp only [e]; simp
      rw [he0, heL] at h3
      omega
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, hL_len_eq] at htel
    have hA1_le : A1.card ≤ n := by
      calc A1.card ≤ (Icc 1 n).card := card_le_card fun x hx => mem_Icc.mpr (mem_filter.mp hx).2
        _ = n := by simp
    rw [hL_len_eq]
    omega
  -- Shifted B-sets inside each gap: G i = (B ∩ [1, g i]).image (e i + ·).
  let G : ℕ → Finset ℕ := fun i =>
    (B.filter (fun b => 1 ≤ b ∧ b ≤ g i)).image (fun b => e i + b)
  set target := (finsetAdd A B).filter (fun x => 1 ≤ x ∧ x ≤ n)
  have hA1_sub : A1 ⊆ target := by
    intro x hx
    simp only [A1, target, mem_filter] at hx ⊢
    exact ⟨mem_image.mpr ⟨(x, 0), mem_product.mpr ⟨hx.1, hB0⟩, add_zero x⟩, hx.2⟩
  have hG_sub : ∀ i ∈ range L.length, G i ⊆ target := by
    intro i hi x hx
    have hi' : i < L.length := mem_range.mp hi
    rw [mem_image] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [mem_filter] at hb
    have heiA : e i ∈ A := by
      dsimp only [e]; simp only [hi', ↓reduceDIte]
      exact (mem_filter.mp ((hL_mem _).mp (List.getElem_mem hi'))).1
    have hlt_next : e i + b < e (i + 1) := by
      have hlt := he_lt i hi'
      dsimp only [g] at hb; omega
    have hle_n : e i + b ≤ n := by
      have he_le : e (i + 1) ≤ n + 1 := by
        dsimp only [e]
        split_ifs with hi1
        · have := (mem_filter.mp ((hL_mem _).mp (List.getElem_mem hi1))).2; omega
        · exact le_rfl
      omega
    simp only [target, mem_filter]
    exact ⟨mem_image.mpr ⟨(e i, b), mem_product.mpr ⟨heiA, hb.1⟩, rfl⟩, by omega, hle_n⟩
  have hG_disj_A1 : Disjoint A1 ((range L.length).biUnion G) := by
    rw [Finset.disjoint_left]
    intro x hxA hxG
    rw [mem_biUnion] at hxG
    obtain ⟨i, hi, hxGi⟩ := hxG
    have hi' : i < L.length := mem_range.mp hi
    rw [mem_image] at hxGi
    obtain ⟨b, hb, rfl⟩ := hxGi
    simp only [mem_filter] at hb
    have hxAn : e i + b ∈ An := by
      simp only [A1, mem_filter] at hxA
      exact mem_filter.mpr ⟨hxA.1, hxA.2.2⟩
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((hL_mem _).mpr hxAn)
    have hlt1 : e i < e j := by
      dsimp only [e]; simp only [hi', hj, ↓reduceDIte]
      have : e i = L[i] := by dsimp only [e]; simp [hi']
      omega
    have hlt2 : e j < e (i + 1) := by
      have hlt := he_lt i hi'
      have hej : e j = e i + b := by
        calc e j = L[j] := by simp only [e, hj, ↓reduceDIte]
          _ = e i + b := hj_eq
      dsimp only [g] at hb; omega
    have hij : i < j := by
      by_contra hle
      rcases (show j = i ∨ j < i by omega) with rfl | hji
      · omega
      · have := he_mono j i hji (le_of_lt hi'); omega
    have hji1 : j < i + 1 := by
      by_contra hge
      rcases (show j = i + 1 ∨ i + 1 < j by omega) with rfl | hgt
      · omega
      · have := he_mono (i + 1) j hgt (le_of_lt hj); omega
    omega
  have hG_pair : Set.PairwiseDisjoint (range L.length : Set ℕ) G := by
    intro i hi j hj hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hi' : i < L.length := mem_range.mp hi
    have hj' : j < L.length := mem_range.mp hj
    rw [mem_image] at hx1 hx2
    obtain ⟨b₁, hb₁, rfl⟩ := hx1
    obtain ⟨b₂, hb₂, heq⟩ := hx2
    simp only [mem_filter] at hb₁ hb₂
    have h1_lt : e i + b₁ < e (i + 1) := by have := he_lt i hi'; dsimp only [g] at hb₁; omega
    have h2_lt : e j + b₂ < e (j + 1) := by have := he_lt j hj'; dsimp only [g] at hb₂; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : e (i + 1) ≤ e j := by
        rcases (show i + 1 = j ∨ i + 1 < j by omega) with rfl | h
        · exact le_rfl
        · exact le_of_lt (he_mono (i + 1) j h (le_of_lt hj'))
      omega
    · have : e (j + 1) ≤ e i := by
        rcases (show j + 1 = i ∨ j + 1 < i by omega) with rfl | h
        · exact le_rfl
        · exact le_of_lt (he_mono (j + 1) i h (le_of_lt hi'))
      omega
  have hcard_ge : A1.card + ∑ i ∈ range L.length, (G i).card ≤ target.card := by
    rw [← card_biUnion hG_pair, ← card_union_of_disjoint hG_disj_A1]
    exact card_le_card (union_subset hA1_sub (biUnion_subset.mpr hG_sub))
  have hG_card : ∀ i ∈ range L.length, β * (g i : ℝ) ≤ ((G i).card : ℝ) := by
    intro i hi
    have hi' : i < L.length := mem_range.mp hi
    have hgi_le : g i ≤ n := by
      have he_le : e (i + 1) ≤ n + 1 := by
        dsimp only [e]
        split_ifs with hi1
        · have := (mem_filter.mp ((hL_mem _).mp (List.getElem_mem hi1))).2; omega
        · exact le_rfl
      dsimp only [g]; omega
    have hinj : (G i).card = (B.filter (fun b => 1 ≤ b ∧ b ≤ g i)).card :=
      card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    rw [hinj]
    exact hB (g i) (hgi_le.trans hn)
  have hA1_le_n : A1.card ≤ n := by
    calc A1.card ≤ (Icc 1 n).card := card_le_card fun x hx => mem_Icc.mpr (mem_filter.mp hx).2
      _ = n := by simp
  have hsum_G : β * ((n : ℝ) - (A1.card : ℝ)) ≤ ∑ i ∈ range L.length, ((G i).card : ℝ) := by
    calc β * ((n : ℝ) - (A1.card : ℝ))
        = β * ((n - A1.card : ℕ) : ℝ) := by rw [Nat.cast_sub hA1_le_n]
      _ = β * (∑ i ∈ range L.length, (g i : ℝ)) := by rw [← hg_sum, Nat.cast_sum]
      _ = ∑ i ∈ range L.length, β * (g i : ℝ) := mul_sum _ _ _
      _ ≤ ∑ i ∈ range L.length, ((G i).card : ℝ) := sum_le_sum hG_card
  have hcard_R : (A1.card : ℝ) + ∑ i ∈ range L.length, ((G i).card : ℝ) ≤ (target.card : ℝ) := by
    exact_mod_cast hcard_ge
  have hA_n := hA n hn
  nlinarith

/-- Iterated Schnirelmann density: if `0 ∈ S` and `S` has density `≥ δ` on `[1, N]`,
then `iterSum S t` has density `≥ 1 - (1 - δ) ^ t` on `[1, N]`. -/
lemma schnirelmann_iter {S : Finset ℕ} {N : ℕ} {δ : ℝ}
    (hS0 : 0 ∈ S) (hδ1 : δ ≤ 1)
    (hS : ∀ n ≤ N, δ * (n : ℝ) ≤ ((S.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ)) :
    ∀ t : ℕ, ∀ n ≤ N, (1 - (1 - δ) ^ t) * (n : ℝ) ≤
      (((iterSum S t).filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro n _
    simp
  | succ k ih =>
    intro n hn
    have hstep := schnirelmann_step (zero_mem_iterSum hS0 k) hS0 hδ1 ih hS n hn
    have halg : (1 - (1 - δ) ^ k) + δ - (1 - (1 - δ) ^ k) * δ = 1 - (1 - δ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rwa [halg] at hstep

/-- Doubling lemma: if `0 ∈ U` and `|U ∩ [1, n]| > n / 2` for all `1 ≤ n ≤ N`,
then every `n ∈ [1, N]` belongs to `finsetAdd U U`. -/
lemma schnirelmann_cover {U : Finset ℕ} {N : ℕ}
    (hU0 : 0 ∈ U)
    (hU : ∀ n ∈ Icc 1 N, (n : ℝ) / 2 < ((U.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ)) :
    ∀ n ∈ Icc 1 N, n ∈ finsetAdd U U := by
  intro n hn
  by_cases hnU : n ∈ U
  · exact mem_image.mpr ⟨(n, 0), mem_product.mpr ⟨hnU, hU0⟩, add_zero n⟩
  · set A := U.filter (fun x => 1 ≤ x ∧ x ≤ n - 1)
    have hA_eq : A = U.filter (fun x => 1 ≤ x ∧ x ≤ n) := by
      ext x; simp only [A, mem_filter]
      constructor
      · rintro ⟨hxU, h1, h2⟩; exact ⟨hxU, h1, by omega⟩
      · rintro ⟨hxU, h1, h2⟩
        have hne : x ≠ n := fun h => hnU (h ▸ hxU)
        exact ⟨hxU, h1, by omega⟩
    have hA_gt : (n : ℝ) / 2 < (A.card : ℝ) := by rw [hA_eq]; exact hU n hn
    have hA_nat : n < 2 * A.card := by
      have : (n : ℝ) < 2 * (A.card : ℝ) := by linarith
      exact_mod_cast this
    set B := A.image (fun x => n - x)
    have hB_card : B.card = A.card := by
      refine card_image_of_injOn fun x hx y hy heq => ?_
      simp only [A, mem_coe, mem_filter] at hx hy
      omega
    have hsub : A ∪ B ⊆ Icc 1 (n - 1) := by
      intro x hx
      simp only [mem_union, A, B, mem_filter, mem_image, mem_Icc] at hx ⊢
      rcases hx with ⟨_, h1, h2⟩ | ⟨y, ⟨_, h1, h2⟩, rfl⟩
      · exact ⟨h1, h2⟩
      · omega
    have hnot_disj : ¬ Disjoint A B := by
      intro hdisj
      have hle : A.card + B.card ≤ (Icc 1 (n - 1)).card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card hsub
      have hcard_Icc : (Icc 1 (n - 1)).card = n - 1 := by simp
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨u, huA, huB⟩ := hnot_disj
    rw [mem_image] at huB
    obtain ⟨v, hvA, hvu⟩ := huB
    have huU : u ∈ U := (mem_filter.mp huA).1
    have hvU : v ∈ U := (mem_filter.mp hvA).1
    have hv_le : v ≤ n := by have := (mem_filter.mp hvA).2.2; omega
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨huU, hvU⟩, by omega⟩

/-! ### Part 3: Main Semipractical Theorem -/

/-- Sum of `IsSemipractical` propagates along `finsetAdd` and `iterSum`. -/
private lemma isSemipractical_of_mem_iterSum {N K : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, IsSemipractical N K x) :
    ∀ t : ℕ, ∀ x ∈ iterSum S t, IsSemipractical N (t * K) x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    rw [iterSum, mem_singleton] at hx
    subst hx; simpa using isSemipractical_zero N 0
  | succ k ih =>
    intro x hx
    rw [iterSum, finsetAdd, mem_image] at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
    rw [mem_product] at hab
    have h := isSemipractical_add (ih a hab.1) (hS b hab.2)
    rwa [show k * K + K = (k + 1) * K by ring] at h

/-- Cauchy–Schwarz sumset lower bound from the Goldbach second moment:
if `G_X ⊆ Nat.primesLE X` has `|G_X| ≥ (1/8) * X / log X` and
`∑_{m=1}^{2X} goldbachCount X m ^ 2 ≤ Cgold * X^3 / (log X)^4`, then
`|finsetAdd G_X G_X| ≥ X / (4096 * Cgold)`. -/
private lemma card_sumset_ge_of_goldbach {X : ℕ} {G_X : Finset ℕ} {Cgold : ℝ}
    (hX2 : 2 ≤ X) (hCgold_pos : 0 < Cgold)
    (hG_sub : G_X ⊆ Nat.primesLE X)
    (hGX_ge : (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ (G_X.card : ℝ))
    (hgold : ∑ m ∈ Icc 1 (2 * X), (goldbachCount X m : ℝ) ^ 2 ≤ Cgold * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) :
    (1 / (4096 * Cgold)) * (X : ℝ) ≤ ((finsetAdd G_X G_X).card : ℝ) := by
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set GG := finsetAdd G_X G_X
  let rep : ℕ → ℕ := fun m => ((G_X ×ˢ G_X).filter (fun pq => pq.1 + pq.2 = m)).card
  have hsum_rep : ∑ m ∈ GG, (rep m : ℝ) = (G_X.card : ℝ) ^ 2 := by
    have hnat : ∑ m ∈ GG, rep m = (G_X ×ˢ G_X).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun pq : ℕ × ℕ => pq.1 + pq.2)
        (s := G_X ×ˢ G_X) (t := GG) (fun pq hpq => mem_image_of_mem _ hpq)
      exact this.symm
    rw [← Nat.cast_sum, hnat, card_product, Nat.cast_mul, sq]
  have hrep_le_gold : ∀ m ∈ GG, rep m ≤ goldbachCount X m := by
    intro m _
    dsimp only [rep, goldbachCount]
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨p, q⟩ hpq
      simp only [mem_coe, mem_filter, mem_product] at hpq ⊢
      have hpP := Nat.mem_primesLE.mp (hG_sub hpq.1.1)
      have hqP := Nat.mem_primesLE.mp (hG_sub hpq.1.2)
      have hq_pos : 0 < q := hqP.2.pos
      have hmp : m - p = q := by omega
      exact ⟨Nat.mem_primesLE.mpr hpP, by omega, hmp ▸ hqP.2, hmp ▸ hqP.1⟩
    · intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
      simp only [mem_coe, mem_filter] at h₁ h₂
      dsimp only at heq
      exact Prod.ext heq (by omega)
  have hGG_sub_Icc : GG ⊆ Icc 1 (2 * X) := by
    intro m hm
    dsimp only [GG, finsetAdd] at hm
    rw [mem_image] at hm
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hm
    rw [mem_product] at hpq
    have hpP := Nat.mem_primesLE.mp (hG_sub hpq.1)
    have hqP := Nat.mem_primesLE.mp (hG_sub hpq.2)
    have hp2 : 2 ≤ p := hpP.2.two_le
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hcs : ((G_X.card : ℝ) ^ 2) ^ 2 ≤ (GG.card : ℝ) * ∑ m ∈ GG, (rep m : ℝ) ^ 2 := by
    rw [← hsum_rep]
    have hnonneg : 0 ≤ ∑ a ∈ GG, ∑ b ∈ GG, ((rep a : ℝ) - (rep b : ℝ)) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ GG, ∑ b ∈ GG, ((rep a : ℝ) - (rep b : ℝ)) ^ 2 =
        2 * ((GG.card : ℝ) * ∑ a ∈ GG, (rep a : ℝ) ^ 2 - (∑ a ∈ GG, (rep a : ℝ)) ^ 2) := by
      have h1 : ∀ a b, ((rep a : ℝ) - (rep b : ℝ)) ^ 2 =
          (rep a : ℝ) ^ 2 + (rep b : ℝ) ^ 2 - 2 * ((rep a : ℝ) * (rep b : ℝ)) := fun _ _ => by ring
      simp_rw [h1, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    linarith
  have hsum_sq_le : ∑ m ∈ GG, (rep m : ℝ) ^ 2 ≤ Cgold * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4 := by
    calc ∑ m ∈ GG, (rep m : ℝ) ^ 2
        ≤ ∑ m ∈ GG, (goldbachCount X m : ℝ) ^ 2 :=
          sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrep_le_gold m hm) 2
      _ ≤ ∑ m ∈ Icc 1 (2 * X), (goldbachCount X m : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hGG_sub_Icc fun _ _ _ => sq_nonneg _
      _ ≤ Cgold * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4 := hgold
  have hGX4_ge : ((1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 4 ≤ ((G_X.card : ℝ) ^ 2) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by positivity) hGX_ge 4
  have hdenom_pos : 0 < Cgold * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4 := by positivity
  have h1 : ((1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 4 ≤
      (GG.card : ℝ) * (Cgold * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) :=
    hGX4_ge.trans (hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)))
  have h2 : ((1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) ^ 4 =
      (1 / (4096 * Cgold)) * (X : ℝ) * (Cgold * (X : ℝ) ^ 3 / (Real.log (X : ℝ)) ^ 4) := by
    field_simp [hCgold_pos.ne', hlogX_pos.ne']; ring
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 hdenom_pos

private lemma good_primes_ge_eighth {y X D : ℕ}
    (hX_ge100 : 100 ≤ X)
    (hX_le_B : X ≤ 2 ^ Nat.primeCounting y)
    (hpi_y_ge16 : 16 ≤ Nat.primeCounting y)
    (hD_gt : y < 2 * D)
    (hD6_le_nat : D ^ 6 ≤ 2 * X + 1)
    (hpi_low_X : (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) ≥ (1 / 4 : ℝ) * (X : ℝ))
    (hbad_small_X : 32 * (X : ℝ) ^ (11 / 12 : ℝ) * Real.log (X : ℝ) ≤ (1 / 8 : ℝ) * (X : ℝ)) :
    (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      (((Nat.primesLE X).filter (fun p => p ≤ y ∨ IsGoodPrime y p)).card : ℝ) := by
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set G_X := (Nat.primesLE X).filter (fun p => p ≤ y ∨ IsGoodPrime y p)
  set Bad_X := (Nat.primesLE X).filter (fun p => y < p ∧ ¬ IsGoodPrime y p)
  have hGX_part : (Nat.primesLE X).card = G_X.card + Bad_X.card := by
    have h1 := card_filter_add_card_filter_not (s := Nat.primesLE X) (p := fun p => p ≤ y ∨ IsGoodPrime y p)
    rw [← h1]; congr 2; ext p; simp only [Bad_X, mem_filter, not_or, not_le]
  set R := Nat.ceil ((X : ℝ) ^ (3 / 4 : ℝ))
  have hR_ge : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (Real.rpow_nonneg hX_pos.le _))
  have hR_pow : X ^ 3 ≤ R ^ 4 := by
    have h1 : (X : ℝ) ^ 3 ≤ (R : ℝ) ^ 4 := by
      calc (X : ℝ) ^ 3 = ((X : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ (R : ℝ) ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) hR_ge 4
    exact_mod_cast h1
  have h2R_le : 2 * R ≤ 2 ^ Nat.primeCounting y := by
    have hX_le_BR : (X : ℝ) ≤ (2 : ℝ) ^ (Nat.primeCounting y) := by exact_mod_cast hX_le_B
    have h1 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (Nat.primeCounting y : ℝ)) := by
      calc (X : ℝ) ^ (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ (Nat.primeCounting y)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hX_pos.le hX_le_BR (by norm_num)
        _ = (2 : ℝ) ^ ((Nat.primeCounting y : ℝ) * (3 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((3 / 4 : ℝ) * (Nat.primeCounting y : ℝ)) := by ring_nf
    have h2 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 : ℝ) * (Nat.primeCounting y : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (16 : ℝ) ≤ (Nat.primeCounting y : ℝ) := by exact_mod_cast hpi_y_ge16
      linarith
    have h3 : (2 : ℝ) ^ ((3 / 4 : ℝ) * (Nat.primeCounting y : ℝ)) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (Nat.primeCounting y : ℝ)) =
        (2 : ℝ) ^ (Nat.primeCounting y) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : (3 / 4 : ℝ) * (Nat.primeCounting y : ℝ) + (1 / 4 : ℝ) * (Nat.primeCounting y : ℝ) =
          (Nat.primeCounting y : ℝ) := by ring
      rw [this, Real.rpow_natCast]
    have h4 : (2 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) + 1) ≤ (2 : ℝ) ^ (Nat.primeCounting y) := by
      have hpow4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (Nat.primeCounting y : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith
    have h5 : (2 * R : ℝ) ≤ (2 : ℝ) ^ (Nat.primeCounting y) := by linarith [hR_le]
    exact_mod_cast h5
  have hbad_le : Bad_X.card ≤ 4 * R * y := bad_primes_card_le y X R hR_pow h2R_le
  have hy_le_X16 : (y : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 6 : ℝ) := by
    have hD6_le : (D : ℝ) ^ 6 ≤ 2 * (X : ℝ) + 1 := by exact_mod_cast hD6_le_nat
    have h2X1 : 2 * (X : ℝ) + 1 ≤ 3 * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
      linarith
    have hD_le_pow : (D : ℝ) ≤ (3 * (X : ℝ)) ^ (1 / 6 : ℝ) := by
      calc (D : ℝ) = ((D : ℝ) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (3 * (X : ℝ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3_le2 : (3 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      calc (3 : ℝ) ^ (1 / 6 : ℝ) ≤ ((2 : ℝ) ^ 6) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]; norm_num
    have hy_le_2D : (y : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast le_of_lt hD_gt
    calc (y : ℝ) ≤ 2 * (D : ℝ) := hy_le_2D
      _ ≤ 2 * (3 * (X : ℝ)) ^ (1 / 6 : ℝ) := by linarith
      _ = 2 * ((3 : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hX_pos.le]
      _ ≤ 2 * (2 * (X : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
      _ = 4 * (X : ℝ) ^ (1 / 6 : ℝ) := by ring
  have hBad_R : (Bad_X.card : ℝ) ≤ (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by
    have hR_le2 : (R : ℝ) ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have : (1 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith
    have hprod_pow : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) = (X : ℝ) ^ (11 / 12 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have h1 : (Bad_X.card : ℝ) ≤ 32 * (X : ℝ) ^ (11 / 12 : ℝ) := by
      calc (Bad_X.card : ℝ) ≤ (4 * R * y : ℕ) := by exact_mod_cast hbad_le
        _ = 4 * (R : ℝ) * (y : ℝ) := by push_cast; rfl
        _ ≤ 4 * (2 * (X : ℝ) ^ (3 / 4 : ℝ)) * (4 * (X : ℝ) ^ (1 / 6 : ℝ)) := by gcongr
        _ = 32 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ)) := by ring
        _ = 32 * (X : ℝ) ^ (11 / 12 : ℝ) := by rw [hprod_pow]
    rw [le_div_iff₀ hlogX_pos]
    nlinarith [hlogX_pos]
  have hpiX : (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
    calc (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ)
        ≤ ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) :=
          div_le_div_of_nonneg_right hpi_low_X hlogX_pos.le
      _ ≤ (Nat.primeCounting X : ℝ) := Chebyshev.pi_ge X
  have hcard_eq : (Nat.primeCounting X : ℝ) = (G_X.card : ℝ) + (Bad_X.card : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting, hGX_part]; push_cast; rfl
  have hhalf : (1 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) - (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
      (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring
  linarith

private lemma semipractical_N_le {y : ℕ} (hy0 : y ≠ 0) (hy6 : (y : ℝ) ^ 6 ≤ Real.exp (y : ℝ)) :
    (((Nat.lcmUpto y) ^ 2 * (2 ^ Nat.log 2 y) ^ 6 : ℕ) : ℝ) ≤ Real.exp (15 * (y : ℝ)) := by
  set D := 2 ^ Nat.log 2 y
  have hD_le : D ≤ y := Nat.pow_log_le_self 2 hy0
  have hlcm_le : (Nat.lcmUpto y : ℝ) ≤ Real.exp (6 * (y : ℝ)) := by
    have hpsi_eq : Chebyshev.psi (y : ℝ) = Real.log (Nat.lcmUpto y : ℝ) :=
      Chebyshev.psi_eq_log_lcmUpto y
    have hpsi_le : Chebyshev.psi (y : ℝ) ≤ (Real.log 4 + 4) * (y : ℝ) :=
      Chebyshev.psi_le_const_mul_self (by positivity)
    have hlog4 : Real.log 4 ≤ 2 := by
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hlog_le : Real.log (Nat.lcmUpto y : ℝ) ≤ 6 * (y : ℝ) := by nlinarith
    have hlcm_pos : (0 : ℝ) < Nat.lcmUpto y := by exact_mod_cast Nat.lcmUpto_pos y
    calc (Nat.lcmUpto y : ℝ) = Real.exp (Real.log (Nat.lcmUpto y : ℝ)) := (Real.exp_log hlcm_pos).symm
      _ ≤ Real.exp (6 * (y : ℝ)) := Real.exp_le_exp.mpr hlog_le
  have hD6_le : ((D ^ 6 : ℕ) : ℝ) ≤ Real.exp (y : ℝ) := by
    have h1 : ((D ^ 6 : ℕ) : ℝ) ≤ (y : ℝ) ^ 6 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD_le) 6
    exact h1.trans hy6
  calc (((Nat.lcmUpto y) ^ 2 * D ^ 6 : ℕ) : ℝ)
      = (Nat.lcmUpto y : ℝ) ^ 2 * ((D ^ 6 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (Real.exp (6 * (y : ℝ))) ^ 2 * Real.exp (y : ℝ) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hlcm_le 2) hD6_le (by positivity) (by positivity)
    _ = Real.exp (13 * (y : ℝ)) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (15 * (y : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Main semipracticality theorem: for all sufficiently large `y`, every `m ∈ [1, 2 ^ π(y)]`
is a sum of at most `K` fractions `u / w` with `u ∣ (lcmUpto y)^2 * (2 ^ Nat.log 2 y)^6`,
where `N_y ≤ exp(C_N * y)` and `2 ^ π(y) ≥ exp(c_B * y / log y)`. -/
theorem exists_semipractical_params :
    ∃ K : ℕ, ∃ y₀ : ℕ, ∃ C_N c_B : ℝ, 0 < C_N ∧ 0 < c_B ∧
      ∀ y : ℕ, y₀ ≤ y →
        let N : ℕ := (Nat.lcmUpto y) ^ 2 * (2 ^ Nat.log 2 y) ^ 6
        let B : ℕ := 2 ^ Nat.primeCounting y
        (N : ℝ) ≤ Real.exp (C_N * (y : ℝ)) ∧
        Real.exp (c_B * (y : ℝ) / Real.log (y : ℝ)) ≤ (B : ℝ) ∧
        ∀ m ∈ Icc 1 B, IsSemipractical N K m := by
  obtain ⟨Cgold, hCgold_pos, X_gold, hgold⟩ := goldbach_second_moment
  -- Choose positive density δ = min (1 / 2) (1 / (4 * 8^4 * Cgold)).
  set δ : ℝ := min (1 / 2) (1 / (16384 * Cgold))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_gold : δ ≤ 1 / (16384 * Cgold) := min_le_right _ _
  -- Choose T : ℕ so that (1 - δ) ^ T < 1 / 2.
  have h1mδ_lt1 : 1 - δ < 1 := by linarith
  have h1mδ_nonneg : 0 ≤ 1 - δ := by linarith
  have hpow_tend : Filter.Tendsto (fun t : ℕ => (1 - δ) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1mδ_nonneg h1mδ_lt1
  have hev_T : ∀ᶠ t : ℕ in Filter.atTop, (1 - δ) ^ t < 1 / 2 :=
    hpow_tend.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨T, hT⟩ := (Filter.eventually_atTop.mp hev_T)
  have hT_half : (1 - δ) ^ T < 1 / 2 := hT T le_rfl
  -- Choose analytic thresholds:
  -- (a) For X ≥ X₁: (X * log 2 - log (X + 1)) / log X ≥ (1/4) * X / log X
  -- (b) For X ≥ X₂: 32 * X^(11/12) ≤ (1/8) * X / log X
  have hpi_low : ∀ᶠ x : ℝ in Filter.atTop, (x * Real.log 2 - Real.log (x + 1)) ≥ (1 / 4 : ℝ) * x := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlo := isLittleO_log_id_atTop.comp_tendsto
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
    filter_upwards [hlo.bound (show (0 : ℝ) < 1 / 8 by norm_num), Filter.eventually_ge_atTop (10 : ℝ)] with x hx hx10
    simp only [Function.comp_apply, id_eq] at hx
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (by linarith)] at hx
    nlinarith
  have hbad_small : ∀ᶠ x : ℝ in Filter.atTop, 32 * x ^ (11 / 12 : ℝ) * Real.log x ≤ (1 / 8 : ℝ) * x := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)
    filter_upwards [hlo.bound (show (0 : ℝ) < 1 / 256 by norm_num), Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    have hmul : x ^ (11 / 12 : ℝ) * x ^ (1 / 12 : ℝ) = x := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) (11 / 12 : ℝ)]
  obtain ⟨X_r1, hX_r1⟩ := Filter.eventually_atTop.mp hpi_low
  obtain ⟨X_r2, hX_r2⟩ := Filter.eventually_atTop.mp hbad_small
  -- Also ensure y ≥ y_pi gives (y / 2)^6 / 2 ≥ max(X_gold, X_r1, X_r2, 100) and π(y) ≥ 16 and y^6 ≤ exp(y).
  let X_thr : ℕ := max (max X_gold 100) (max (Nat.ceil X_r1 + 1) (Nat.ceil X_r2 + 1))
  have hy_log : ∀ᶠ y : ℝ in Filter.atTop, (1 / 4 : ℝ) * y / Real.log y ≥ 16 ∧ y ^ 6 ≤ Real.exp y := by
    have h1 := isLittleO_log_id_atTop
    have h2 := isLittleO_pow_exp_atTop (n := 6)
    filter_upwards [h1.bound (show (0 : ℝ) < 1 / 64 by norm_num),
      h2.bound (show (0 : ℝ) < 1 by norm_num), Filter.eventually_ge_atTop (2 : ℝ)] with y hy1 hy2 hy_ge2
    simp only [id_eq] at hy1
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (by linarith)] at hy1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos y).le, one_mul] at hy2
    constructor
    · rw [ge_iff_le, le_div_iff₀ (Real.log_pos (by linarith))]; linarith
    · exact hy2
  obtain ⟨y_r, hy_r⟩ := Filter.eventually_atTop.mp hy_log
  let y₀ : ℕ := max (max (Nat.ceil y_r + 1) (Nat.ceil X_r1 + 1)) (max 100 (4 * X_thr))
  -- Parameters: K = 2 * T * 12, C_N = 15, c_B = 1 / 8.
  refine ⟨2 * (T * 12), y₀, 15, 1 / 8, by norm_num, by norm_num, fun y hy => ?_⟩
  intro N B
  have hy_ge100 : 100 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy_ge_X1 : X_r1 ≤ (y : ℝ) := by
    have h1 : Nat.ceil X_r1 + 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
    have h2 : X_r1 ≤ Nat.ceil X_r1 := Nat.le_ceil X_r1
    have h3 : (Nat.ceil X_r1 : ℝ) ≤ y := by exact_mod_cast (by omega : Nat.ceil X_r1 ≤ y)
    linarith
  have hy_ge_yr : y_r ≤ (y : ℝ) := by
    have h1 : Nat.ceil y_r + 1 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
    have h2 : y_r ≤ Nat.ceil y_r := Nat.le_ceil y_r
    have h3 : (Nat.ceil y_r : ℝ) ≤ y := by exact_mod_cast (by omega : Nat.ceil y_r ≤ y)
    linarith
  have hy_ge_4X : 4 * X_thr ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  -- Bound 1: N ≤ exp(15 * y).
  set D := 2 ^ Nat.log 2 y
  have hD_pos : 0 < D := pow_pos (by norm_num) _
  have hD_le : D ≤ y := Nat.pow_log_le_self 2 (by omega)
  have hD_gt : y < 2 * D := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
    rw [_root_.pow_succ'] at this; exact this
  have hN_le : (N : ℝ) ≤ Real.exp (15 * (y : ℝ)) :=
    semipractical_N_le (by omega) (hy_r (y : ℝ) hy_ge_yr).2
  -- Bound 2: B = 2 ^ π(y) ≥ exp((1/8) * y / log y), and π(y) ≥ 16.
  have hpi_y_ge : (1 / 4 : ℝ) * (y : ℝ) / Real.log (y : ℝ) ≤ (Nat.primeCounting y : ℝ) := by
    have h1 := Chebyshev.pi_ge y
    have h2 := hX_r1 (y : ℝ) hy_ge_X1
    calc (1 / 4 : ℝ) * (y : ℝ) / Real.log (y : ℝ)
        ≤ ((y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1)) / Real.log (y : ℝ) :=
          div_le_div_of_nonneg_right h2 hlogy_pos.le
      _ ≤ (Nat.primeCounting y : ℝ) := h1
  have hpi_y_ge16 : 16 ≤ Nat.primeCounting y := by
    have h1 : (16 : ℝ) ≤ (Nat.primeCounting y : ℝ) :=
      le_trans (hy_r (y : ℝ) hy_ge_yr).1 hpi_y_ge
    exact_mod_cast h1
  have hB_ge : Real.exp ((1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ)) ≤ (B : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    calc Real.exp ((1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ))
        ≤ Real.exp (Real.log 2 * (Nat.primeCounting y : ℝ)) := by
          apply Real.exp_le_exp.mpr
          calc (1 / 8 : ℝ) * (y : ℝ) / Real.log (y : ℝ)
              = (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (y : ℝ) / Real.log (y : ℝ)) := by ring
            _ ≤ Real.log 2 * (Nat.primeCounting y : ℝ) :=
                mul_le_mul hlog2.le hpi_y_ge (by positivity) (by linarith)
      _ = (2 : ℝ) ^ (Nat.primeCounting y) := by
          rw [Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      _ = (B : ℝ) := by dsimp only [B]; push_cast; rfl
  -- Bound 3: Construct the density-≥ δ base set S ⊆ Icc 0 B of integers with IsSemipractical N 12.
  set S₀ : Finset ℕ :=
    insert 0 (Icc 1 (D ^ 6 - 1) ∪ (Nat.primesLE B).filter (fun p => p ≤ y ∨ IsGoodPrime y p))
  have hS₀_rep : ∀ x ∈ S₀, IsSemipractical N 6 x := by
    intro x hx
    simp only [S₀, mem_insert, mem_union, mem_Icc, mem_filter, Nat.mem_primesLE] at hx
    rcases hx with rfl | ⟨hx1, hx2⟩ | ⟨⟨_, hp_prime⟩, hpy | hgood⟩
    · exact isSemipractical_zero N 6
    · have hN_small : Nat.lcmUpto y * D ^ 6 ∣ N := by
        dsimp only [N]; rw [sq]; exact mul_dvd_mul_right (dvd_mul_left _ _) _
      have hD6_pos : 1 ≤ D ^ 6 := Nat.one_le_pow 6 D hD_pos
      exact isSemipractical_small hD_pos hD_le hN_small (by omega)
    · have hp_dvd : x ∣ N := by
        have h1 : x ∣ Nat.lcmUpto y := by
          unfold Nat.lcmUpto; exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hp_prime.one_le, hpy⟩)
        dsimp only [N]; rw [sq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
      exact isSemipractical_mono (by omega) (isSemipractical_of_dvd hp_prime.pos hp_dvd)
    · have hprim_N : (primorial y) ^ 2 ∣ N := by
        dsimp only [N]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.primorial_dvd_lcmUpto y) 2) _
      exact isSemipractical_mono (by omega) (isSemipractical_of_good_prime hprim_N hgood)
  set S : Finset ℕ := finsetAdd S₀ S₀
  have hS0 : 0 ∈ S := zero_mem_finsetAdd (mem_insert_self 0 _) (mem_insert_self 0 _)
  have hS_rep : ∀ x ∈ S, IsSemipractical N 12 x := by
    intro x hx
    dsimp only [S, finsetAdd] at hx
    rw [mem_image] at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
    rw [mem_product] at hab
    exact isSemipractical_add (hS₀_rep a hab.1) (hS₀_rep b hab.2)
  -- Show S has Schnirelmann density ≥ δ on [1, B].
  have hS_dens : ∀ n ≤ B, δ * (n : ℝ) ≤ ((S.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := by
    intro n hnB
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    by_cases hsmall : n < D ^ 6
    · -- Every x ∈ Icc 1 n lies in S₀ ⊆ S!
      have hsub : Icc 1 n ⊆ S.filter (fun x => 1 ≤ x ∧ x ≤ n) := by
        intro x hx
        simp only [mem_Icc] at hx
        simp only [mem_filter]
        refine ⟨?_, hx⟩
        have hxS0 : x ∈ S₀ := by
          simp only [S₀, mem_insert, mem_union, mem_Icc]
          right; left; omega
        exact mem_image.mpr ⟨(x, 0), mem_product.mpr ⟨hxS0, mem_insert_self 0 _⟩, add_zero x⟩
      have hcard : n ≤ (S.filter (fun x => 1 ≤ x ∧ x ≤ n)).card := by
        simpa [Nat.card_Icc] using card_le_card hsub
      have hcardR : (n : ℝ) ≤ ((S.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := by exact_mod_cast hcard
      nlinarith [hδ_le_half]
    · -- Large case: D ^ 6 ≤ n ≤ B. Set X = n / 2.
      push Not at hsmall
      set X := n / 2
      have hX_ge_D6 : D ^ 6 / 2 ≤ X := Nat.div_le_div_right hsmall
      have hD_ge : y / 2 ≤ D := by omega
      -- Check X ≥ X_thr: D ≥ y / 2 ≥ 2 * X_thr ≥ 200, so D^6 / 2 ≥ D * 200^5 / 2 ≥ X_thr!
      have hD_ge200 : 200 ≤ D := by
        have : 100 ≤ X_thr := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      have hD_ge_2Xt : 2 * X_thr ≤ D := by omega
      have hX_ge_thr : X_thr ≤ X := by
        have h1 : D * 2 ≤ D ^ 6 := by
          have : 2 ≤ D ^ 5 := by
            calc 2 ≤ 200 ^ 5 := by norm_num
              _ ≤ D ^ 5 := Nat.pow_le_pow_left hD_ge200 5
          calc D * 2 ≤ D * D ^ 5 := Nat.mul_le_mul_left D this
            _ = D ^ 6 := by ring
        have h2 : D ≤ D ^ 6 / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
        omega
      have hX_ge_gold : X_gold ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_thr
      have hX_ge100 : 100 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_thr
      have hX_ge_r1 : X_r1 ≤ (X : ℝ) := by
        have h1 : Nat.ceil X_r1 + 1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_ge_thr
        have h2 : X_r1 ≤ Nat.ceil X_r1 := Nat.le_ceil X_r1
        have h3 : (Nat.ceil X_r1 : ℝ) ≤ X := by exact_mod_cast (by omega : Nat.ceil X_r1 ≤ X)
        linarith
      have hX_ge_r2 : X_r2 ≤ (X : ℝ) := by
        have h1 : Nat.ceil X_r2 + 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge_thr
        have h2 : X_r2 ≤ Nat.ceil X_r2 := Nat.le_ceil X_r2
        have h3 : (Nat.ceil X_r2 : ℝ) ≤ X := by exact_mod_cast (by omega : Nat.ceil X_r2 ≤ X)
        linarith
      -- Bound good primes G_X ≤ X.
      set G_X := (Nat.primesLE X).filter (fun p => p ≤ y ∨ IsGoodPrime y p)
      have hX_le_B_nat : X ≤ B := le_trans (Nat.div_le_self n 2) hnB
      have hGX_ge : (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ (G_X.card : ℝ) :=
        good_primes_ge_eighth hX_ge100 hX_le_B_nat hpi_y_ge16 hD_gt (by omega)
          (hX_r1 (X : ℝ) hX_ge_r1) (hX_r2 (X : ℝ) hX_ge_r2)
      -- Cauchy-Schwarz on G_X + G_X ⊆ S ∩ [1, n] using goldbach_second_moment!
      set GG := finsetAdd G_X G_X
      have h2X_le_n : 2 * X ≤ n := Nat.mul_div_le n 2
      have hGG_sub : GG ⊆ S.filter (fun x => 1 ≤ x ∧ x ≤ n) := by
        intro m hm
        dsimp only [GG, finsetAdd] at hm
        rw [mem_image] at hm
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hm
        rw [mem_product] at hpq
        have hp_f := mem_filter.mp hpq.1
        have hq_f := mem_filter.mp hpq.2
        have hp_le := Nat.mem_primesLE.mp hp_f.1
        have hq_le := Nat.mem_primesLE.mp hq_f.1
        have hp_mem : p ∈ S₀ := by
          simp only [S₀, mem_insert, mem_union, mem_filter, Nat.mem_primesLE]
          exact Or.inr (Or.inr ⟨⟨hp_le.1.trans hX_le_B_nat, hp_le.2⟩, hp_f.2⟩)
        have hq_mem : q ∈ S₀ := by
          simp only [S₀, mem_insert, mem_union, mem_filter, Nat.mem_primesLE]
          exact Or.inr (Or.inr ⟨⟨hq_le.1.trans hX_le_B_nat, hq_le.2⟩, hq_f.2⟩)
        have hp1 : 1 ≤ p := hp_le.2.one_le
        have hpq_le : p + q ≤ n := le_trans (Nat.add_le_add hp_le.1 hq_le.1) (by linarith)
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp_mem, hq_mem⟩, rfl⟩,
          Nat.le_add_right_of_le hp1, hpq_le⟩
      have hGG_ge : (1 / (4096 * Cgold)) * (X : ℝ) ≤ (GG.card : ℝ) :=
        card_sumset_ge_of_goldbach (by linarith [hX_ge100]) hCgold_pos (filter_subset _ _) hGX_ge (hgold X hX_ge_gold)
      have hn_le_4X : (n : ℝ) ≤ 4 * (X : ℝ) := by
        have : n ≤ 4 * X := by
          have h1 : n ≤ 2 * X + 1 := by
            have := Nat.div_add_mod n 2; have := Nat.mod_lt n (by norm_num : 0 < 2); omega
          linarith [hX_ge100]
        exact_mod_cast this
      have hcard_le : (GG.card : ℝ) ≤ ((S.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := by
        exact_mod_cast card_le_card hGG_sub
      calc δ * (n : ℝ) ≤ (1 / (16384 * Cgold)) * (4 * (X : ℝ)) := by
            exact mul_le_mul hδ_le_gold hn_le_4X (by positivity) (by positivity)
        _ = (1 / (4096 * Cgold)) * (X : ℝ) := by ring
        _ ≤ (GG.card : ℝ) := hGG_ge
        _ ≤ ((S.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := hcard_le
  -- Apply Schnirelmann iteration T times, then double to cover all of [1, B]!
  refine ⟨hN_le, hB_ge, fun m hm => ?_⟩
  set U := iterSum S T
  have hU0 : 0 ∈ U := zero_mem_iterSum hS0 T
  have hU_dens : ∀ n ∈ Icc 1 B, (n : ℝ) / 2 < ((U.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := by
    intro n hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have hiter := schnirelmann_iter hS0 (by linarith) hS_dens T n (mem_Icc.mp hn).2
    have hcoeff : (1 / 2 : ℝ) < 1 - (1 - δ) ^ T := by linarith
    calc (n : ℝ) / 2 = (1 / 2) * (n : ℝ) := by ring
      _ < (1 - (1 - δ) ^ T) * (n : ℝ) := mul_lt_mul_of_pos_right hcoeff hn1
      _ ≤ ((U.filter (fun x => 1 ≤ x ∧ x ≤ n)).card : ℝ) := hiter
  have hm_mem : m ∈ finsetAdd U U := schnirelmann_cover hU0 hU_dens m hm
  rw [finsetAdd, mem_image] at hm_mem
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hm_mem
  rw [mem_product] at hab
  have ha_rep : IsSemipractical N (T * 12) a := isSemipractical_of_mem_iterSum hS_rep T a hab.1
  have hb_rep : IsSemipractical N (T * 12) b := isSemipractical_of_mem_iterSum hS_rep T b hab.2
  have h := isSemipractical_add ha_rep hb_rep
  rwa [show T * 12 + T * 12 = 2 * (T * 12) by ring] at h

end Erdos293
