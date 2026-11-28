import Jsp0083.BipartiteExpander
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# JSP-000083: Core Sublinear Expansion Lemmas (Liu–Montgomery 2023, Section 3.1–3.4)

Proves unconditionally:
- Elementary analytic/asymptotic lemmas (`exp_half_le_one_add`, `mul_rho_mono`,
  `eventually_mul_log_pow_le_rpow`, `eventually_log_pow_le_exp_log_log_sq`,
  `eventually_exp_log_log_pow_le_rpow`, `prop_easy`)
- `limit_contact` (Liu–Montgomery Lemma 3.3): expanding a set `A` while avoiding `X`, `Y`, `Z`
- `new_connect` (Liu–Montgomery Lemma 3.4): connecting two sets `A`, `B` avoiding `W`
- `lem_newbit` (Liu–Montgomery Lemma 3.5 / MMPS26 Lemma A.4): union bound on non-expanding
  small sets in `G - U` (non-bipartite, with `(1 - 2 * ε₂) * d` degree bound into `U`)
- `lem_newbit_other` (Liu–Montgomery Lemma 3.7 / MMPS26 Lemma A.5): one of `n^{1/8}` sets
  expands to `log^k n` in `(log log n)^20` steps
- `prop_trimming` (Liu–Montgomery Prop. 3.10): trimming a `(D, m)`-expansion to `(D', m)`.
-/

open Finset Function Filter

namespace Jsp0083

section AnalyticHelpers

/-- For `0 ≤ u ≤ 1/2`, `exp u ≤ 1 + 2 * u`. -/
lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  have h3 : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h1u : 0 < 1 - u := by linarith
  nlinarith

/-- For `0 ≤ x ≤ 1`, `exp (x / 2) ≤ 1 + x`. -/
lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have := exp_le_one_add_two_mul (u := x / 2) (by linarith) (by linarith)
  linarith

/-- For `α ≥ 1`, `(log α)^5 / α ≤ 120`. -/
lemma log_pow_five_div_le {α : ℝ} (hα : 1 ≤ α) :
    (Real.log α) ^ 5 / α ≤ 120 := by
  have hlog : 0 ≤ Real.log α := Real.log_nonneg hα
  have h5 := Real.pow_div_factorial_le_exp (Real.log α) hlog 5
  rw [Real.exp_log (by linarith : 0 < α)] at h5
  have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h5
  rw [div_le_iff₀ (by linarith : 0 < α)]
  have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mp h5
  linarith

/-- For `t > 0`, `ε₁ > 0`, `x ↦ x * rho x ε₁ t` is monotone increasing on `x ≥ t / 2`. -/
lemma mul_rho_mono {ε₁ t x y : ℝ} (hε₁ : 0 < ε₁) (ht : 0 < t)
    (hx : t / 2 ≤ x) (hxy : x ≤ y) :
    x * rho x ε₁ t ≤ y * rho y ε₁ t := by
  have hx_ge : ¬ (x < t / 5) := by linarith
  have hy_ge : ¬ (y < t / 5) := by linarith
  dsimp [rho]
  rw [if_neg hx_ge, if_neg hy_ge]
  set u : ℝ := 15 * x / t
  set v : ℝ := 15 * y / t
  have hu_ge : (15 / 2 : ℝ) ≤ u := by rw [le_div_iff₀ ht]; linarith
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) ht.le
  have hlu : 2 < Real.log u :=
    two_lt_log_fifteen_halves.trans_le (Real.log_le_log (by norm_num) hu_ge)
  have hlv : 2 < Real.log v :=
    hlu.trans_le (Real.log_le_log (by linarith) huv)
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hs_nonneg : 0 ≤ Real.log (v / u) :=
    Real.log_nonneg ((one_le_div hu_pos).mpr huv)
  set s : ℝ := Real.log (v / u)
  have hlogv : Real.log v = Real.log u + s := by
    dsimp [s]; rw [Real.log_div hv_pos.ne' hu_pos.ne']; ring
  have hexp_s : 1 + s + s ^ 2 / 2 ≤ v / u := by
    have hsum := Real.sum_le_exp_of_nonneg hs_nonneg 3
    rw [Real.exp_log (div_pos hv_pos hu_pos)] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hsq : (1 + s / 2) ^ 2 ≤ v / u := by nlinarith
  have hratio : Real.log v / Real.log u ≤ 1 + s / 2 := by
    rw [hlogv, add_div, div_self (by linarith)]
    have : s / Real.log u ≤ s / 2 :=
      div_le_div_of_nonneg_left hs_nonneg (by norm_num) hlu.le
    linarith
  have hratio_nonneg : 0 ≤ Real.log v / Real.log u := by positivity
  have hsq2 : (Real.log v / Real.log u) ^ 2 ≤ v / u :=
    (pow_le_pow_left₀ hratio_nonneg hratio 2).trans hsq
  have huv_ineq : u / (Real.log u) ^ 2 ≤ v / (Real.log v) ^ 2 := by
    rw [div_pow] at hsq2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := (div_le_div_iff₀ (by positivity) hu_pos).mp hsq2
    nlinarith
  have hux : x * (ε₁ / (Real.log u) ^ 2) = (t * ε₁ / 15) * (u / (Real.log u) ^ 2) := by
    dsimp [u]; field_simp
  have hvy : y * (ε₁ / (Real.log v) ^ 2) = (t * ε₁ / 15) * (v / (Real.log v) ^ 2) := by
    dsimp [v]; field_simp
  rw [hux, hvy]
  exact mul_le_mul_of_nonneg_left huv_ineq (by positivity)

/-- `rho x ε₁ t` is antitone on `x ≥ t / 5`. -/
lemma rho_anti {ε₁ t x y : ℝ} (hε₁ : 0 < ε₁) (ht : 0 < t)
    (hx : t / 5 ≤ x) (hxy : x ≤ y) :
    rho y ε₁ t ≤ rho x ε₁ t := by
  dsimp [rho]
  rw [if_neg (by linarith), if_neg (by linarith)]
  have hx_arg : (3 : ℝ) ≤ 15 * x / t := by rw [le_div_iff₀ ht]; linarith
  have hlog_pos : 0 < Real.log (15 * x / t) :=
    lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hx_arg))
  have hlog_le : Real.log (15 * x / t) ≤ Real.log (15 * y / t) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ht.le)
  exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2) (pow_le_pow_left₀ hlog_pos.le hlog_le 2)

/-- Eventually `M ≤ log x`. -/
lemma eventually_log_ge (M : ℝ) : ∀ᶠ x : ℝ in atTop, M ≤ Real.log x := by
  filter_upwards [eventually_ge_atTop (Real.exp M)] with x hx
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos M) hx)).mpr hx

/-- Eventually `M ≤ log (log x)`. -/
lemma eventually_log_log_ge (M : ℝ) : ∀ᶠ x : ℝ in atTop, M ≤ Real.log (Real.log x) := by
  filter_upwards [eventually_log_ge (Real.exp M)] with x hx
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos M) hx)).mpr hx

/-- Asymptotic domination: for any `p : ℕ`, `a > 0`, `C : ℝ`, eventually `C * (log x)^p ≤ x^a`. -/
lemma eventually_mul_log_pow_le_rpow (p : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ p ≤ x ^ a := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop C)] with x hx
    simpa using hx
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ p / x ^ a) atTop (nhds 0) := by
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < a / (p + 1 : ℕ) by positivity)
    have hpow := ho.pow hp
    have hten : Tendsto (fun x : ℝ => (Real.log x) ^ p / (x ^ (a / (p + 1 : ℕ))) ^ p) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hpow.tendsto_div_nhds_zero
    refine squeeze_zero_norm' ?_ hten
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← Real.rpow_natCast (x ^ (a / (p + 1 : ℕ))) p, ← Real.rpow_mul hxpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    have hp1 : (0 : ℝ) < (p + 1 : ℕ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hp1]
    have : (p : ℝ) ≤ (p + 1 : ℕ) := by push_cast; linarith
    nlinarith
  have hlim2 : Tendsto (fun x : ℝ => |C| * ((Real.log x) ^ p / x ^ a)) atTop (nhds 0) := by
    simpa using hlim.const_mul |C|
  filter_upwards [hlim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
                  eventually_ge_atTop (1 : ℝ)] with x hx1 hx2
  have hxpos : 0 < x := by linarith
  have hxp : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
  have hlognn : 0 ≤ (Real.log x) ^ p := pow_nonneg (Real.log_nonneg hx2) p
  have h1 : |C| * (Real.log x) ^ p ≤ x ^ a := by
    have hlt : |C| * (Real.log x) ^ p / x ^ a < 1 := by simpa [mul_div_assoc] using hx1
    exact ((div_lt_one hxp).mp hlt).le
  have h2 : C * (Real.log x) ^ p ≤ |C| * (Real.log x) ^ p :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hlognn
  linarith

/-- For any `p : ℕ`, `C : ℝ`, eventually `C * (log x)^p ≤ exp ((log (log x))^2)`. -/
lemma eventually_log_pow_le_exp_log_log_sq (p : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ p ≤ Real.exp ((Real.log (Real.log x)) ^ 2) := by
  have hC_pos : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  let M : ℝ := Real.log (max C 1) + (p : ℝ) + 1
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (max M 1)))] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : Real.exp (max M 1) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hll : max M 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hlogx_pos).mpr hlogx_ge
  have hll_M : M ≤ Real.log (Real.log x) := (le_max_left M 1).trans hll
  have hll_1 : 1 ≤ Real.log (Real.log x) := (le_max_right M 1).trans hll
  have hlogC_nn : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
  have hlog_bound : Real.log (max C 1) + p * Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2 := by
    nlinarith
  have hexp : max C 1 * (Real.log x) ^ p ≤ Real.exp ((Real.log (Real.log x)) ^ 2) := by
    have h1 : max C 1 * (Real.log x) ^ p =
        Real.exp (Real.log (max C 1) + p * Real.log (Real.log x)) := by
      rw [Real.exp_add, Real.exp_log hC_pos, Real.exp_nat_mul, Real.exp_log hlogx_pos]
    rw [h1]
    exact Real.exp_le_exp.mpr hlog_bound
  have h2 : C * (Real.log x) ^ p ≤ max C 1 * (Real.log x) ^ p :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
  linarith

/-- For any `p : ℕ`, `a > 0`, `C : ℝ`, eventually `C * exp ((log (log x))^p) ≤ x^a`. -/
lemma eventually_exp_log_log_pow_le_rpow (p : ℕ) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp ((Real.log (Real.log x)) ^ p) ≤ x ^ a := by
  have hC : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  have hsub := eventually_mul_log_pow_le_rpow p (a := 1) zero_lt_one (2 / a)
  filter_upwards [Real.tendsto_log_atTop.eventually hsub,
                  eventually_ge_atTop (Real.exp (max (2 * Real.log (max C 1) / a) 1))] with x h1 hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : max (2 * Real.log (max C 1) / a) 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hC_term : Real.log (max C 1) ≤ (a / 2) * Real.log x := by
    have h := (le_max_left (2 * Real.log (max C 1) / a) 1).trans hlogx
    rw [div_le_iff₀ ha] at h
    linarith
  have hll_term : (Real.log (Real.log x)) ^ p ≤ (a / 2) * Real.log x := by
    rw [Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a / 2)
    have hsimp : a / 2 * (2 / a * (Real.log (Real.log x)) ^ p) = (Real.log (Real.log x)) ^ p := by
      field_simp
    linarith
  have hexp : max C 1 * Real.exp ((Real.log (Real.log x)) ^ p) ≤ x ^ a := by
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log hC, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hle : C * Real.exp ((Real.log (Real.log x)) ^ p) ≤
      max C 1 * Real.exp ((Real.log (Real.log x)) ^ p) :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le
  linarith

/-- Proposition 3.6 of Liu–Montgomery (2023): for `i : ℕ` and `l ≥ 1`,
`l^(2^(-i)) - (l - 1)^(2^(-i)) ≤ l^(-1 + 2^(-i))`. -/
lemma prop_easy (i : ℕ) {l : ℝ} (hl : 1 ≤ l) :
    l ^ ((2 : ℝ) ^ (-(i : ℤ))) - (l - 1) ^ ((2 : ℝ) ^ (-(i : ℤ))) ≤
      l ^ (-1 + (2 : ℝ) ^ (-(i : ℤ))) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Real.rpow_one]
    norm_num
  | succ i ih =>
    set e₁ : ℝ := (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))
    set e₀ : ℝ := (2 : ℝ) ^ (-(i : ℤ))
    have he : e₀ = 2 * e₁ := by
      dsimp [e₀, e₁]
      rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    have hl_pos : 0 < l := by linarith
    have hl1_nn : 0 ≤ l - 1 := by linarith
    have hsq1 : (l ^ e₁) ^ 2 = l ^ e₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl_pos.le, he]; push_cast; ring_nf
    have hsq2 : ((l - 1) ^ e₁) ^ 2 = (l - 1) ^ e₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl1_nn, he]; push_cast; ring_nf
    have hdiff_nn : 0 ≤ l ^ e₁ - (l - 1) ^ e₁ := by
      have he1_nn : 0 ≤ e₁ := by positivity
      have := Real.rpow_le_rpow hl1_nn (by linarith : l - 1 ≤ l) he1_nn
      linarith
    have hsum_ge : l ^ e₁ ≤ l ^ e₁ + (l - 1) ^ e₁ := by
      have : 0 ≤ (l - 1) ^ e₁ := Real.rpow_nonneg hl1_nn e₁
      linarith
    have hprod : l ^ e₁ * (l ^ e₁ - (l - 1) ^ e₁) ≤ l ^ (-1 + e₀) := by
      calc l ^ e₁ * (l ^ e₁ - (l - 1) ^ e₁)
          ≤ (l ^ e₁ + (l - 1) ^ e₁) * (l ^ e₁ - (l - 1) ^ e₁) :=
            mul_le_mul_of_nonneg_right hsum_ge hdiff_nn
        _ = (l ^ e₁) ^ 2 - ((l - 1) ^ e₁) ^ 2 := by ring
        _ = l ^ e₀ - (l - 1) ^ e₀ := by rw [hsq1, hsq2]
        _ ≤ l ^ (-1 + e₀) := ih
    have hdiv : l ^ (-1 + e₀) = l ^ e₁ * l ^ (-1 + e₁) := by
      rw [← Real.rpow_add hl_pos]
      congr 1; linarith
    rw [hdiv] at hprod
    exact le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos hl_pos e₁)

end AnalyticHelpers

section LimitContactAndConnect

variable {V : Type*} [DecidableEq V]

/-- Helper: if `ball G (S \ (X ∪ Z)) A r` is disjoint from `Y`, then `ball G (S \ (X ∪ Y ∪ Z)) A r`
equals `ball G (S \ (X ∪ Z)) A r`. -/
lemma ball_sdiff_union_eq_of_disjoint (G : SimpleGraph V) (S A X Y Z : Finset V) (r : ℕ)
    (hdisj : Disjoint (ball G (S \ (X ∪ Z)) A r) Y) :
    ball G (S \ (X ∪ Y ∪ Z)) A r = ball G (S \ (X ∪ Z)) A r := by
  have hsub : S \ (X ∪ Y ∪ Z) ⊆ S \ (X ∪ Z) := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
    tauto
  apply Finset.Subset.antisymm (ball_mono_S hsub r)
  intro v hv
  rw [mem_ball_iff_exists_path] at hv ⊢
  rcases hv with ⟨u, hu, p, hp, hlen, hsup⟩
  have hu' : u ∈ A ∩ (S \ (X ∪ Y ∪ Z)) := by
    rw [Finset.mem_inter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have hu_ball : u ∈ ball G (S \ (X ∪ Z)) A r :=
      ball_mono_radius G (S \ (X ∪ Z)) A (Nat.zero_le r) (Finset.mem_inter.mpr hu)
    have hu_notY : u ∉ Y := Finset.disjoint_left.mp hdisj hu_ball
    simp only [Finset.mem_sdiff, Finset.mem_union] at hu ⊢
    tauto
  refine ⟨u, hu', p, hp, hlen, fun w hw => ?_⟩
  have hw1 : w ∈ S \ (X ∪ Z) := hsup w hw
  have hw_ball : w ∈ ball G (S \ (X ∪ Z)) A r := by
    rw [mem_ball_iff_exists_path]
    exact ⟨u, hu, p.takeUntil w hw, hp.takeUntil hw,
      (SimpleGraph.Walk.length_takeUntil_le_length p hw).trans hlen,
      fun z hz => hsup z (SimpleGraph.Walk.support_takeUntil_subset_support p hw hz)⟩
  have hw_notY : w ∉ Y := Finset.disjoint_left.mp hdisj hw_ball
  simp only [Finset.mem_sdiff, Finset.mem_union] at hw1 ⊢
  tauto

/-- Helper: external neighborhood in `S \ W` bounded below by external neighborhood in `S`
minus intersection with `W`. -/
lemma card_nbrSet_sdiff_ge (G : SimpleGraph V) (S W A : Finset V) :
    (nbrSet G S A).card ≤ (nbrSet G (S \ W) A).card + (nbrSet G S A ∩ W).card := by
  have hsub : nbrSet G S A ⊆ nbrSet G (S \ W) A ∪ (nbrSet G S A ∩ W) := by
    intro v hv
    rw [Finset.mem_union, Finset.mem_inter]
    by_cases hvW : v ∈ W
    · right; exact ⟨hv, hvW⟩
    · left
      rw [mem_nbrSet] at hv ⊢
      exact ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvW⟩, hv.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Helper: external neighborhood in `S \ (X ∪ Z)` bounded below using `X` and `Z` separately. -/
lemma card_nbrSet_sdiff_three (G : SimpleGraph V) (S X Y Z B : Finset V) :
    (nbrSet G S B).card ≤
      (nbrSet G (S \ (X ∪ Y ∪ Z)) B).card + X.card + Y.card + (nbrSet G S B ∩ Z).card := by
  have hsub : nbrSet G S B ⊆ nbrSet G (S \ (X ∪ Y ∪ Z)) B ∪ X ∪ Y ∪ (nbrSet G S B ∩ Z) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_inter]
    by_cases hvZ : v ∈ Z
    · right; exact ⟨hv, hvZ⟩
    · by_cases hvY : v ∈ Y
      · left; right; exact hvY
      · by_cases hvX : v ∈ X
        · left; left; right; exact hvX
        · left; left; left
          rw [mem_nbrSet] at hv ⊢
          refine ⟨?_, hv.2⟩
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨hv.1, by tauto⟩
  calc (nbrSet G S B).card
      ≤ (nbrSet G (S \ (X ∪ Y ∪ Z)) B ∪ X ∪ Y ∪ (nbrSet G S B ∩ Z)).card := Finset.card_le_card hsub
    _ ≤ (nbrSet G (S \ (X ∪ Y ∪ Z)) B ∪ X ∪ Y).card + (nbrSet G S B ∩ Z).card := Finset.card_union_le _ _
    _ ≤ (nbrSet G (S \ (X ∪ Y ∪ Z)) B ∪ X).card + Y.card + (nbrSet G S B ∩ Z).card := by
        linarith [Finset.card_union_le (nbrSet G (S \ (X ∪ Y ∪ Z)) B ∪ X) Y]
    _ ≤ (nbrSet G (S \ (X ∪ Y ∪ Z)) B).card + X.card + Y.card + (nbrSet G S B ∩ Z).card := by
        linarith [Finset.card_union_le (nbrSet G (S \ (X ∪ Y ∪ Z)) B) X]

set_option maxHeartbeats 800000 in
/-- Strengthened Lemma 3.3 of Liu–Montgomery (2023) (`limit-contact`):
Same conclusion as `limit_contact`, requiring the limited-contact bound only for balls
inside `S \ (X ∪ Y ∪ Z)`. -/
theorem limit_contact_avoid (ε₁ ε₂ : ℝ) (k : ℕ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) (hk : 1 ≤ k) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S A X Y Z : Finset V) (d : ℝ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      A ⊆ S → X ⊆ S \ A → Y ⊆ S \ A → Z ⊆ S \ A →
      ε₂ * d / 2 ≤ (A.card : ℝ) →
      (X.card : ℝ) ≤ (A.card : ℝ) * rho (A.card : ℝ) ε₁ (ε₂ * d) / 4 →
      let m : ℕ := Nat.floor (16 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)
      let ℓ₀ : ℕ := Nat.floor ((Real.log (Real.log (S.card : ℝ))) ^ 5)
      Disjoint (ball G (S \ (X ∪ Z)) A ℓ₀) Y →
      (Y.card : ℝ) ≤ (m : ℝ) ^ (300 * k) →
      (∀ i : ℕ, 1 ≤ i → (nbrSet G S (ball G (S \ (X ∪ Y ∪ Z)) A (i - 1)) ∩ Z).card ≤ k * i) →
      ((m : ℝ) ^ (400 * k) < (ball G (S \ (X ∪ Y ∪ Z)) A ℓ₀).card ∧
       (S.card : ℝ) / 2 < (ball G (S \ (X ∪ Y ∪ Z)) A m).card) := by
  -- Choose a single large threshold d₀ using Filter.Eventually.
  let M_ll : ℝ := max (100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ + 100) 20
  have hev_d : ∀ᶠ d : ℝ in atTop,
      100 ≤ d ∧
      15 / ε₂ ≤ d ∧
      (4 * (k : ℝ)) ≤ (ε₁ * ε₂ * d) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2) ∧
      (k : ℝ) * (1600 * 18 / (ε₂ * d * ε₁ ^ 2)) ≤ 1 / 4 ∧
      16 / ε₁ + 15 / ε₂ + 10 * (k : ℝ) / ε₁ + 100 ≤ Real.log d ∧
      M_ll ≤ Real.log (Real.log d) ∧
      (Real.log (Real.log d)) ^ 5 ≤ (16 / ε₁ * (Real.log d) ^ 3) / 4 ∧
      (16 / ε₁ * (Real.log d) ^ 3) * (4 * (k : ℝ)) ≤ (Real.log d) ^ (1200 * k - 2) * ε₁ := by
    have h_a1 : ∀ᶠ d : ℝ in atTop, (4 * (k : ℝ)) ≤ (ε₁ * ε₂ * d) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2) := by
      filter_upwards [eventually_ge_atTop (8 * (k : ℝ) * (Real.log (15 / 2 : ℝ)) ^ 2 / (ε₁ * ε₂))] with d hd
      have hpos : 0 < 2 * (Real.log (15 / 2 : ℝ)) ^ 2 := by
        have := two_lt_log_fifteen_halves; positivity
      rw [le_div_iff₀ hpos]
      have hmul := (div_le_iff₀ (mul_pos hε₁ hε₂)).mp hd
      linarith
    have h_a2 : ∀ᶠ d : ℝ in atTop, (k : ℝ) * (1600 * 18 / (ε₂ * d * ε₁ ^ 2)) ≤ 1 / 4 := by
      filter_upwards [eventually_ge_atTop (4 * (k : ℝ) * 1600 * 18 / (ε₂ * ε₁ ^ 2) + 1)] with d hd
      have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd
      have hden : 0 < ε₂ * d * ε₁ ^ 2 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      have hmul := (div_le_iff₀ (show 0 < ε₂ * ε₁ ^ 2 by positivity)).mp (by linarith : 4 * (k : ℝ) * 1600 * 18 / (ε₂ * ε₁ ^ 2) ≤ d)
      nlinarith
    have h_a3 : ∀ᶠ d : ℝ in atTop,
        (Real.log (Real.log d)) ^ 5 ≤ (16 / ε₁ * (Real.log d) ^ 3) / 4 := by
      have hsub := eventually_mul_log_pow_le_rpow 5 (a := 3) (by norm_num) (ε₁ / 4)
      filter_upwards [Real.tendsto_log_atTop.eventually hsub] with d hd
      rw [Real.rpow_ofNat] at hd
      have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 / ε₁)
      have hs1 : 4 / ε₁ * (ε₁ / 4 * (Real.log (Real.log d)) ^ 5) = (Real.log (Real.log d)) ^ 5 := by field_simp
      have hs2 : 4 / ε₁ * (Real.log d) ^ 3 = (16 / ε₁ * (Real.log d) ^ 3) / 4 := by ring
      linarith
    have h_a4 : ∀ᶠ d : ℝ in atTop,
        (16 / ε₁ * (Real.log d) ^ 3) * (4 * (k : ℝ)) ≤ (Real.log d) ^ (1200 * k - 2) * ε₁ := by
      filter_upwards [eventually_log_ge (max (128 * (k : ℝ) / ε₁ ^ 2 + 1) 2)] with d hd
      have hlog_ge2 : 2 ≤ Real.log d := (le_max_right _ _).trans hd
      have hlog_big : 128 * (k : ℝ) / ε₁ ^ 2 ≤ Real.log d := by linarith [(le_max_left _ _).trans hd]
      have hexp_ge4 : 4 ≤ 1200 * k - 2 := by omega
      have hpow : (Real.log d) ^ 4 ≤ (Real.log d) ^ (1200 * k - 2) :=
        pow_le_pow_right₀ (by linarith) hexp_ge4
      have h1 : (16 / ε₁ * (Real.log d) ^ 3) * (4 * (k : ℝ)) ≤ (Real.log d) ^ 4 * ε₁ := by
        have hmul : 128 * (k : ℝ) ≤ Real.log d * ε₁ ^ 2 := by
          have := (div_le_iff₀ (pow_pos hε₁ 2)).mp hlog_big
          linarith
        have h3 : (16 / ε₁ * (Real.log d) ^ 3) * (4 * (k : ℝ)) =
            (Real.log d) ^ 3 * (64 * (k : ℝ) / ε₁) := by ring
        have h4 : (Real.log d) ^ 4 * ε₁ = (Real.log d) ^ 3 * (Real.log d * ε₁) := by ring
        rw [h3, h4]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hε₁]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (15 / ε₂), h_a1, h_a2,
      eventually_log_ge (16 / ε₁ + 15 / ε₂ + 10 * (k : ℝ) / ε₁ + 100),
      eventually_log_log_ge M_ll, h_a3, h_a4] with d h1 h1b h2 h3 h4 h5 h6 h8
    exact ⟨h1, h1b, h2, h3, h4, h5, h6, h8⟩
  rw [eventually_atTop] at hev_d
  obtain ⟨d₀, hd₀_prop⟩ := hev_d
  refine ⟨max d₀ 100, le_max_right _ _, ?_⟩
  intro G S A X Y Z d hd_ge hd_le hexp hAS hXS hYS hZS hA_lo hX_hi m ℓ₀ hdisjY hY_hi hlimZ
  have hd_d₀ : d₀ ≤ d := (le_max_left d₀ 100).trans hd_ge
  have hn_d₀ : d₀ ≤ (S.card : ℝ) := hd_d₀.trans hd_le
  obtain ⟨hd_100, hd_15, hd_base, hd_r, _, _, _, _⟩ := hd₀_prop d hd_d₀
  obtain ⟨hn_100, _, _, _, hn_log, hn_ll, hn_l0_m, hn_km⟩ := hd₀_prop (S.card : ℝ) hn_d₀
  set n : ℝ := (S.card : ℝ)
  set t : ℝ := ε₂ * d
  have hd_pos : 0 < d := by linarith
  have hn_pos : 0 < n := by linarith
  have ht_pos : 0 < t := mul_pos hε₂ hd_pos
  have hlogn_ge : 16 / ε₁ + 15 / ε₂ + 10 * (k : ℝ) / ε₁ + 100 ≤ Real.log n := hn_log
  have hlogn_ge100 : 100 ≤ Real.log n := by
    have h1 : 0 < 16 / ε₁ := by positivity
    have h2 : 0 < 15 / ε₂ := by positivity
    have h3 : 0 ≤ 10 * (k : ℝ) / ε₁ := by positivity
    linarith only [hlogn_ge, h1, h2, h3]
  have hlogn_pos : 0 < Real.log n := by linarith only [hlogn_ge100]
  have hlln_ge : M_ll ≤ Real.log (Real.log n) := hn_ll
  have hlln_ge20 : 20 ≤ Real.log (Real.log n) := (le_max_right _ _).trans hlln_ge
  have hlln_big : 100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ + 100 ≤ Real.log (Real.log n) :=
    (le_max_left _ _).trans hlln_ge
  have hm_real_ge : (Real.log n) ^ 3 ≤ (m : ℝ) := by
    have hfl : 16 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 16 ≤ 16 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
    have h2 : 1 ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
    nlinarith only [hfl, h1, h2]
  have hm_real_le : (m : ℝ) ≤ 16 / ε₁ * (Real.log n) ^ 3 :=
    Nat.floor_le (by positivity)
  have hm_le_log4 : (m : ℝ) ≤ (Real.log n) ^ 4 := by
    have h16 : 16 / ε₁ ≤ Real.log n := by
      have : 0 < 15 / ε₂ := by positivity
      have : 0 ≤ 10 * (k : ℝ) / ε₁ := by positivity
      linarith only [hlogn_ge, this, ‹0 < 15 / ε₂›]
    have h2 : 16 / ε₁ * (Real.log n) ^ 3 ≤ (Real.log n) * (Real.log n) ^ 3 :=
      mul_le_mul_of_nonneg_right h16 (by positivity)
    have h3 : Real.log n * (Real.log n) ^ 3 = (Real.log n) ^ 4 := by ring
    linarith only [hm_real_le, h2, h3]
  have hℓ₀_ge : (Real.log (Real.log n)) ^ 5 / 2 ≤ (ℓ₀ : ℝ) := by
    have hfl : (Real.log (Real.log n)) ^ 5 - 1 < (ℓ₀ : ℝ) := Nat.sub_one_lt_floor _
    have h5 : (2 : ℝ) ≤ (Real.log (Real.log n)) ^ 5 := by
      calc (2 : ℝ) ≤ Real.log (Real.log n) := by linarith only [hlln_ge20]
        _ = (Real.log (Real.log n)) ^ 1 := (pow_one _).symm
        _ ≤ (Real.log (Real.log n)) ^ 5 := pow_le_pow_right₀ (by linarith only [hlln_ge20]) (by omega)
    linarith only [hfl, h5]
  have hℓ₀_le : (ℓ₀ : ℝ) ≤ (Real.log (Real.log n)) ^ 5 :=
    Nat.floor_le (by positivity)
  -- Key relation: ball in F := S \ (X ∪ Z) equals ball in F' := S \ (X ∪ Y ∪ Z) at radius ℓ₀
  let F := S \ (X ∪ Z)
  let F' := S \ (X ∪ Y ∪ Z)
  have hball_eq_l0 : ball G F' A ℓ₀ = ball G F A ℓ₀ :=
    ball_sdiff_union_eq_of_disjoint G S A X Y Z ℓ₀ hdisjY
  have hAF : A ⊆ F := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨hAS hv, ?_⟩
    rintro (hvX | hvZ)
    · exact (Finset.mem_sdiff.mp (hXS hvX)).2 hv
    · exact (Finset.mem_sdiff.mp (hZS hvZ)).2 hv
  have hAF' : A ⊆ F' := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union]
    refine ⟨hAS hv, ?_⟩
    rintro ((hvX | hvY) | hvZ)
    · exact (Finset.mem_sdiff.mp (hXS hvX)).2 hv
    · exact (Finset.mem_sdiff.mp (hYS hvY)).2 hv
    · exact (Finset.mem_sdiff.mp (hZS hvZ)).2 hv
  -- Part (i): (m : ℝ) ^ (400 * k) < (ball G F' A ℓ₀).card
  have hpart1 : (m : ℝ) ^ (400 * k) < (ball G F' A ℓ₀).card := by
    rw [hball_eq_l0]
    by_contra hle_m
    push Not at hle_m
    -- Claim 3.3.1: for all 0 ≤ r < ℓ₀, |N_F(B^r_F(A))| ≥ (1/4) * |B^r_F(A)| * rho(|B^r_F(A)|)
    have hclaim : ∀ r, r < ℓ₀ →
        (ball G F A r).card * rho (ball G F A r).card ε₁ t / 4 ≤
          ((nbrSet G F (ball G F A r)).card : ℝ) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr_lt
        have hB_ge_A : (A.card : ℝ) ≤ (ball G F A r).card := by
          exact_mod_cast Finset.card_le_card ((subset_ball_zero hAF).trans (ball_mono_radius G F A (Nat.zero_le r)))
        have hB_lo : t / 2 ≤ (ball G F A r).card := hA_lo.trans hB_ge_A
        have hB_le_m : ((ball G F A r).card : ℝ) ≤ (m : ℝ) ^ (400 * k) := by
          have : (ball G F A r).card ≤ (ball G F A ℓ₀).card :=
            Finset.card_le_card (ball_mono_radius G F A hr_lt.le)
          exact (Nat.cast_le.mpr this).trans hle_m
        -- Note m^(400k) ≤ n / 2 so expansion applies!
        have hm400_le_half : (m : ℝ) ^ (400 * k) ≤ n / 2 := by
          have h1 : (m : ℝ) ^ (400 * k) ≤ ((Real.log n) ^ 4) ^ (400 * k) :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_log4 _
          rw [← pow_mul] at h1
          have hll_sq : Real.log ((Real.log n) ^ (4 * (400 * k))) ≤ Real.log (n / 2) := by
            rw [Real.log_pow, Real.log_div hn_pos.ne' (by norm_num)]
            have hlog2 : Real.log 2 ≤ 1 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
            have h2 : ((4 * (400 * k) : ℕ) : ℝ) * Real.log (Real.log n) ≤ Real.log n - 1 := by
              have hexp := Real.sum_le_exp_of_nonneg (by linarith only [hlln_ge20] : 0 ≤ Real.log (Real.log n)) 3
              rw [Real.exp_log hlogn_pos] at hexp
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
                Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hexp
              have hcast : ((4 * (400 * k) : ℕ) : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) := by
                exact_mod_cast (show 4 * (400 * k) ≤ 1600 * k + 2 by omega)
              have hM : 100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 + 100 ≤ Real.log (Real.log n) := by
                have hdiv : ((1600 * k + 2 : ℕ) : ℝ) ^ 2 ≤ ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ :=
                  le_div_self (by positivity) hε₁ hε₁_lt.le
                have hmul : 100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 ≤
                    100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ := by
                  rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
                linarith only [hlln_big, hmul]
              have h1600_ge1 : (1 : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) := by
                exact_mod_cast (show 1 ≤ 1600 * k + 2 by omega)
              have hnn : (0 : ℝ) ≤ ((4 * (400 * k) : ℕ) : ℝ) := Nat.cast_nonneg _
              have hc_le : ((4 * (400 * k) : ℕ) : ℝ) ≤ Real.log (Real.log n) / 2 := by
                have h1 : ((1600 * k + 2 : ℕ) : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) ^ 2 := by
                  nlinarith only [h1600_ge1]
                linarith only [hcast, h1, hM]
              nlinarith only [hexp, hc_le, hlln_ge20]
            linarith only [h2, hlog2]
          have hpow_le : (Real.log n) ^ (4 * (400 * k)) ≤ n / 2 :=
            (Real.log_le_log_iff (by positivity) (by positivity)).mp hll_sq
          linarith
        have hB_hi : ((ball G F A r).card : ℝ) ≤ n / 2 := hB_le_m.trans hm400_le_half
        have hexp_B := hexp (ball G F A r) ((ball_subset_S G F A r).trans Finset.sdiff_subset) hB_lo hB_hi
        have hX_B : (X.card : ℝ) ≤ (ball G F A r).card * rho (ball G F A r).card ε₁ t / 4 := by
          have := mul_rho_mono hε₁ ht_pos hA_lo hB_ge_A
          linarith
        -- Bound |N_S(B^r_F(A)) ∩ Z| ≤ k * (r + 1) ≤ (1/4) * |B^r_F(A)| * rho(|B^r_F(A)|)
        have hZ_lim : ((nbrSet G S (ball G F A r) ∩ Z).card : ℝ) ≤ (k : ℝ) * ((r : ℝ) + 1) := by
          have hball_eq_r : ball G F' A r = ball G F A r :=
            ball_sdiff_union_eq_of_disjoint G S A X Y Z r
              (hdisjY.mono_left (ball_mono_radius G (S \ (X ∪ Z)) A hr_lt.le))
          have hlim := hlimZ (r + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlim
          rw [← hball_eq_r]
          exact_mod_cast hlim
        have hZ_B : (k : ℝ) * ((r : ℝ) + 1) ≤ (ball G F A r).card * rho (ball G F A r).card ε₁ t / 4 := by
          cases r with
          | zero =>
            simp only [Nat.cast_zero, zero_add, mul_one]
            have h1 : (t / 2) * rho (t / 2) ε₁ t ≤ (ball G F A 0).card * rho (ball G F A 0).card ε₁ t :=
              mul_rho_mono hε₁ ht_pos le_rfl hB_lo
            have h2 : (t / 2) * rho (t / 2) ε₁ t = (ε₁ * ε₂ * d) / (2 * (Real.log (15 / 2 : ℝ)) ^ 2) := by
              dsimp [rho, t]
              rw [if_neg (by linarith)]
              have harg : 15 * (ε₂ * d / 2) / (ε₂ * d) = 15 / 2 := by field_simp
              rw [harg]; ring
            linarith
          | succ r' =>
            -- For r = r' + 1 ≥ 1, use inductive growth to show r + 1 ≤ 2r ≤ ...
            set B_card : ℝ := ((ball G F A (r' + 1)).card : ℝ)
            have hgrow : ∀ j ≤ r' + 1,
                (A.card : ℝ) * (1 + rho B_card ε₁ t / 4) ^ j ≤ ((ball G F A j).card : ℝ) := by
              intro j
              induction j with
              | zero =>
                intro _
                simp only [pow_zero, mul_one]
                exact_mod_cast Finset.card_le_card (subset_ball_zero hAF)
              | succ j ihj =>
                intro hj_le
                have hj_lt : j < r' + 1 := by omega
                have hstep := ih j hj_lt (lt_trans hj_lt hr_lt)
                have hBj_le : ((ball G F A j).card : ℝ) ≤ B_card := by
                  dsimp [B_card]
                  exact_mod_cast Finset.card_le_card (ball_mono_radius G F A hj_lt.le)
                have hBj_lo : t / 5 ≤ ((ball G F A j).card : ℝ) := by
                  have h1 : (A.card : ℝ) ≤ (ball G F A j).card := by
                    exact_mod_cast Finset.card_le_card ((subset_ball_zero hAF).trans (ball_mono_radius G F A (Nat.zero_le j)))
                  linarith
                have hrho_ge : rho B_card ε₁ t ≤ rho ((ball G F A j).card : ℝ) ε₁ t :=
                  rho_anti hε₁ ht_pos hBj_lo hBj_le
                have hcard_succ : ((ball G F A (j + 1)).card : ℝ) =
                    ((ball G F A j).card : ℝ) + ((nbrSet G F (ball G F A j)).card : ℝ) := by
                  exact_mod_cast card_ball_succ G F A j
                have hmul1 : ((ball G F A j).card : ℝ) * (1 + rho B_card ε₁ t / 4) ≤
                    ((ball G F A (j + 1)).card : ℝ) := by
                  have : ((ball G F A j).card : ℝ) * rho B_card ε₁ t / 4 ≤
                      ((ball G F A j).card : ℝ) * rho ((ball G F A j).card : ℝ) ε₁ t / 4 := by
                    gcongr
                  linarith
                calc (A.card : ℝ) * (1 + rho B_card ε₁ t / 4) ^ (j + 1)
                    = ((A.card : ℝ) * (1 + rho B_card ε₁ t / 4) ^ j) * (1 + rho B_card ε₁ t / 4) := by ring
                  _ ≤ ((ball G F A j).card : ℝ) * (1 + rho B_card ε₁ t / 4) :=
                      mul_le_mul_of_nonneg_right (ihj hj_lt.le) (by
                        have : 0 ≤ rho B_card ε₁ t := by dsimp [rho]; split_ifs <;> positivity
                        linarith)
                  _ ≤ ((ball G F A (j + 1)).card : ℝ) := hmul1
            have hgrow_r := hgrow (r' + 1) le_rfl
            set α : ℝ := 15 * B_card / t
            have hα_ge : (15 / 2 : ℝ) ≤ α := by rw [le_div_iff₀ ht_pos]; linarith
            have hlogα_gt2 : 2 < Real.log α :=
              two_lt_log_fifteen_halves.trans_le (Real.log_le_log (by norm_num) hα_ge)
            have hrho_val : rho B_card ε₁ t = ε₁ / (Real.log α) ^ 2 := by
              dsimp [rho, α]; rw [if_neg (by linarith)]
            have hrho_le1 : rho B_card ε₁ t / 4 ≤ 1 := by
              rw [hrho_val]
              have h4 : (4 : ℝ) < (Real.log α) ^ 2 := by nlinarith only [hlogα_gt2]
              have hdiv : ε₁ / (Real.log α) ^ 2 ≤ 1 / 4 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith only [h4, hε₁_lt]
              linarith only [hdiv]
            have hrho_nn : 0 ≤ rho B_card ε₁ t / 4 := by
              rw [hrho_val]; positivity
            have hexp_pow : Real.exp ((((r' + 1 : ℕ) : ℝ) * (ε₁ / (Real.log α) ^ 2)) / 8) ≤ α := by
              have h1 : Real.exp ((ε₁ / (Real.log α) ^ 2) / 8) ≤ 1 + rho B_card ε₁ t / 4 := by
                rw [hrho_val]
                have hle : (ε₁ / (Real.log α) ^ 2) / 4 ≤ 1 := by rwa [← hrho_val]
                have h2 := exp_half_le_one_add (by positivity) hle
                have heq : (ε₁ / (Real.log α) ^ 2) / 4 / 2 = (ε₁ / (Real.log α) ^ 2) / 8 := by ring
                rwa [heq] at h2
              have h2 : Real.exp ((((r' + 1 : ℕ) : ℝ) * (ε₁ / (Real.log α) ^ 2)) / 8) ≤
                  (1 + rho B_card ε₁ t / 4) ^ (r' + 1) := by
                have heq : ((((r' + 1 : ℕ) : ℝ) * (ε₁ / (Real.log α) ^ 2)) / 8) =
                    ((r' + 1 : ℕ) : ℝ) * ((ε₁ / (Real.log α) ^ 2) / 8) := by ring
                rw [heq, Real.exp_nat_mul]
                exact pow_le_pow_left₀ (Real.exp_pos _).le h1 (r' + 1)
              have h3 : (1 + rho B_card ε₁ t / 4) ^ (r' + 1) ≤ α := by
                have hA_pos : 0 < (A.card : ℝ) := by linarith only [hA_lo, ht_pos]
                have hdiv : (1 + rho B_card ε₁ t / 4) ^ (r' + 1) ≤ B_card / (A.card : ℝ) := by
                  rw [le_div_iff₀ hA_pos]; linarith only [hgrow_r]
                have hBA : B_card / (A.card : ℝ) ≤ α := by
                  dsimp [α]
                  rw [div_le_div_iff₀ hA_pos ht_pos]
                  have hB_nn : 0 ≤ B_card := Nat.cast_nonneg _
                  nlinarith only [hA_lo, hB_nn]
                linarith only [hdiv, hBA]
              exact h2.trans h3
            have hr_log : ((r' + 1 : ℕ) : ℝ) ≤ 8 * (Real.log α) ^ 3 / ε₁ := by
              have hlog := Real.log_le_log (Real.exp_pos _) hexp_pow
              rw [Real.log_exp] at hlog
              rw [le_div_iff₀ hε₁]
              have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hlog
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Real.log α) ^ 2)
              have h3 : ((r' + 1 : ℕ) : ℝ) * (ε₁ / (Real.log α) ^ 2) * (Real.log α) ^ 2 =
                  ((r' + 1 : ℕ) : ℝ) * ε₁ := by field_simp
              have h4 : Real.log α * 8 * (Real.log α) ^ 2 = 8 * (Real.log α) ^ 3 := by ring
              linarith only [h2, h3, h4]
            have hpow5 := log_pow_five_div_le (by linarith only [hα_ge] : 1 ≤ α)
            have hr_succ : ((r' + 1 : ℕ) : ℝ) + 1 ≤
                (1600 * 18 / (ε₂ * d * ε₁ ^ 2)) * (B_card * rho B_card ε₁ t) := by
              have h2r : ((r' + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((r' + 1 : ℕ) : ℝ) := by
                push_cast; linarith
              have h1 : 2 * (8 * (Real.log α) ^ 3 / ε₁) ≤ 1920 * α / (ε₁ * (Real.log α) ^ 2) := by
                have h5 : (Real.log α) ^ 5 ≤ 120 * α := (div_le_iff₀ (by linarith only [hα_ge] : 0 < α)).mp hpow5
                rw [show 2 * (8 * (Real.log α) ^ 3 / ε₁) = (16 * (Real.log α) ^ 3) / ε₁ by ring]
                rw [div_le_div_iff₀ hε₁ (by positivity)]
                have heq : 16 * (Real.log α) ^ 3 * (ε₁ * (Real.log α) ^ 2) =
                    16 * ε₁ * (Real.log α) ^ 5 := by ring
                rw [heq]
                have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 16 * ε₁)
                linarith only [this]
              have h2 : 1920 * α / (ε₁ * (Real.log α) ^ 2) =
                  (1920 * 15 / (ε₂ * d * ε₁ ^ 2)) * (B_card * rho B_card ε₁ t) := by
                rw [hrho_val]; dsimp [α, t]; field_simp
              have h3 : (1920 * 15 : ℝ) = 1600 * 18 := by norm_num
              rw [h3] at h2
              linarith only [h2r, hr_log, h1, h2]
            have hmul_k := mul_le_mul_of_nonneg_left hr_succ (Nat.cast_nonneg k)
            have hB_rho_nn : 0 ≤ B_card * rho B_card ε₁ t := by
              rw [hrho_val]; positivity
            have h4 : (k : ℝ) * ((1600 * 18 / (ε₂ * d * ε₁ ^ 2)) * (B_card * rho B_card ε₁ t)) =
                ((k : ℝ) * (1600 * 18 / (ε₂ * d * ε₁ ^ 2))) * (B_card * rho B_card ε₁ t) := by ring
            have h5 : ((k : ℝ) * (1600 * 18 / (ε₂ * d * ε₁ ^ 2))) * (B_card * rho B_card ε₁ t) ≤
                (1 / 4) * (B_card * rho B_card ε₁ t) :=
              mul_le_mul_of_nonneg_right hd_r hB_rho_nn
            linarith only [hmul_k, h4, h5]
        -- Combine expansion with |X| and |N_S(B) ∩ Z|
        have hdecomp : (nbrSet G S (ball G F A r)).card ≤
            (nbrSet G F (ball G F A r)).card + X.card + (nbrSet G S (ball G F A r) ∩ Z).card := by
          have h3 := card_nbrSet_sdiff_three G S X ∅ Z (ball G F A r)
          have hFeq : S \ (X ∪ ∅ ∪ Z) = F := by simp [F]
          rw [hFeq] at h3
          simpa using h3
        have hdecomp_r : ((nbrSet G S (ball G F A r)).card : ℝ) ≤
            ((nbrSet G F (ball G F A r)).card : ℝ) + (X.card : ℝ) + ((nbrSet G S (ball G F A r) ∩ Z).card : ℝ) := by
          exact_mod_cast hdecomp
        linarith
    -- Now use hclaim to show |B^{ℓ₀}_F(A)| > m^(400 * k)!
    have hrho_lo : 4 / (Real.log (Real.log n)) ^ 3 ≤ rho ((m : ℝ) ^ (400 * k)) ε₁ t := by
      have hm_ge : t / 5 ≤ (m : ℝ) ^ (400 * k) := by
        have : (A.card : ℝ) ≤ (ball G F A ℓ₀).card := by
          exact_mod_cast Finset.card_le_card ((subset_ball_zero hAF).trans (ball_mono_radius G F A (Nat.zero_le ℓ₀)))
        linarith
      dsimp [rho]
      rw [if_neg (by linarith)]
      have harg_le : 15 * (m : ℝ) ^ (400 * k) / t ≤ (Real.log n) ^ (1600 * k + 1) := by
        have h1 : (m : ℝ) ^ (400 * k) ≤ (Real.log n) ^ (1600 * k) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_log4 (400 * k)
          rw [← pow_mul] at this
          simpa [show 4 * (400 * k) = 1600 * k by ring] using this
        have h2 : 15 / t ≤ Real.log n := by
          dsimp [t]
          have h15 : 15 / ε₂ ≤ Real.log n := by
            have ha : 0 < 16 / ε₁ := by positivity
            have hb : 0 ≤ 10 * (k : ℝ) / ε₁ := by positivity
            linarith only [hlogn_ge, ha, hb]
          have hd1 : 1 ≤ d := by linarith only [hd_100]
          have hmul : ε₂ ≤ ε₂ * d := by nlinarith only [hε₂, hd1]
          have hdiv : 15 / (ε₂ * d) ≤ 15 / ε₂ :=
            div_le_div_of_nonneg_left (by norm_num) hε₂ hmul
          linarith only [hdiv, h15]
        have h3 : 15 * (m : ℝ) ^ (400 * k) / t = (15 / t) * (m : ℝ) ^ (400 * k) := by ring
        rw [h3, pow_succ']
        exact mul_le_mul h2 h1 (by positivity) (by positivity)
      have harg_pos : 0 < 15 * (m : ℝ) ^ (400 * k) / t := by
        have : 0 < (m : ℝ) := by linarith [show 0 < (Real.log n) ^ 3 by positivity]
        positivity
      have hlog_le : Real.log (15 * (m : ℝ) ^ (400 * k) / t) ≤
          ((1600 * k + 1 : ℕ) : ℝ) * Real.log (Real.log n) := by
        calc Real.log (15 * (m : ℝ) ^ (400 * k) / t)
            ≤ Real.log ((Real.log n) ^ (1600 * k + 1)) := Real.log_le_log harg_pos harg_le
          _ = ((1600 * k + 1 : ℕ) : ℝ) * Real.log (Real.log n) := by rw [Real.log_pow]
      have hlog_pos : 0 < Real.log (15 * (m : ℝ) ^ (400 * k) / t) := by
        have : (3 : ℝ) ≤ 15 * (m : ℝ) ^ (400 * k) / t := by rw [le_div_iff₀ ht_pos]; linarith
        exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) this))
      rw [div_le_div_iff₀ (by positivity) (pow_pos hlog_pos 2)]
      have hsq : (Real.log (15 * (m : ℝ) ^ (400 * k) / t)) ^ 2 ≤
          (((1600 * k + 1 : ℕ) : ℝ) ^ 2) * (Real.log (Real.log n)) ^ 2 := by
        have := pow_le_pow_left₀ hlog_pos.le hlog_le 2
        simpa [mul_pow] using this
      have hcast : ((1600 * k + 1 : ℕ) : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 1600 * k + 1 ≤ 1600 * k + 2 by omega)
      have hsq2 : ((1600 * k + 1 : ℕ) : ℝ) ^ 2 ≤ ((1600 * k + 2 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2
      have hbig : 4 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 ≤ ε₁ * Real.log (Real.log n) := by
        have h1 : 100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ ≤ Real.log (Real.log n) := by
          linarith only [hlln_big]
        have h2 := (div_le_iff₀ hε₁).mp h1
        have hnn : (0 : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) ^ 2 := by positivity
        linarith only [h2, hnn]
      have hll_pos : 0 < Real.log (Real.log n) := by linarith only [hlln_ge20]
      have hsq_ll : (Real.log (Real.log n)) ^ 3 = (Real.log (Real.log n)) ^ 2 * Real.log (Real.log n) := by ring
      rw [hsq_ll]
      have h1 : 4 * (Real.log (15 * (m : ℝ) ^ (400 * k) / t)) ^ 2 ≤
          4 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 * (Real.log (Real.log n)) ^ 2 := by
        nlinarith only [hsq, hsq2, hll_pos]
      have h2 : 4 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 * (Real.log (Real.log n)) ^ 2 ≤
          ε₁ * Real.log (Real.log n) * (Real.log (Real.log n)) ^ 2 :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      linarith only [h1, h2]
    -- Geometric growth over ℓ₀ steps
    have hgeom : ∀ j ≤ ℓ₀, (1 + 1 / (Real.log (Real.log n)) ^ 3) ^ j ≤ ((ball G F A j).card : ℝ) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [pow_zero]
        have h1 : 1 ≤ (A.card : ℝ) := by
          have : 0 < (A.card : ℝ) := by linarith
          exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp this)
        have h2 : (A.card : ℝ) ≤ (ball G F A 0).card := by
          exact_mod_cast Finset.card_le_card (subset_ball_zero hAF)
        linarith
      | succ j ihj =>
        intro hj_le
        have hj_lt : j < ℓ₀ := by omega
        have hstep := hclaim j hj_lt
        have hBj_le : ((ball G F A j).card : ℝ) ≤ (m : ℝ) ^ (400 * k) :=
          (Nat.cast_le.mpr (Finset.card_le_card (ball_mono_radius G F A hj_lt.le))).trans hle_m
        have hBj_lo : t / 5 ≤ ((ball G F A j).card : ℝ) := by
          have : (A.card : ℝ) ≤ (ball G F A j).card := by
            exact_mod_cast Finset.card_le_card ((subset_ball_zero hAF).trans (ball_mono_radius G F A (Nat.zero_le j)))
          linarith
        have hrho_step : 4 / (Real.log (Real.log n)) ^ 3 ≤ rho ((ball G F A j).card : ℝ) ε₁ t :=
          hrho_lo.trans (rho_anti hε₁ ht_pos hBj_lo hBj_le)
        have hcard_succ : ((ball G F A (j + 1)).card : ℝ) =
            ((ball G F A j).card : ℝ) + ((nbrSet G F (ball G F A j)).card : ℝ) := by
          exact_mod_cast card_ball_succ G F A j
        have hmul : ((ball G F A j).card : ℝ) * (1 + 1 / (Real.log (Real.log n)) ^ 3) ≤
            ((ball G F A (j + 1)).card : ℝ) := by
          have h1 : ((ball G F A j).card : ℝ) * (4 / (Real.log (Real.log n)) ^ 3) / 4 ≤
              ((ball G F A j).card : ℝ) * rho ((ball G F A j).card : ℝ) ε₁ t / 4 := by
            gcongr
          have h2 : ((ball G F A j).card : ℝ) * (4 / (Real.log (Real.log n)) ^ 3) / 4 =
              ((ball G F A j).card : ℝ) * (1 / (Real.log (Real.log n)) ^ 3) := by ring
          linarith only [hstep, hcard_succ, h1, h2]
        calc (1 + 1 / (Real.log (Real.log n)) ^ 3) ^ (j + 1)
            = (1 + 1 / (Real.log (Real.log n)) ^ 3) ^ j * (1 + 1 / (Real.log (Real.log n)) ^ 3) := by ring
          _ ≤ ((ball G F A j).card : ℝ) * (1 + 1 / (Real.log (Real.log n)) ^ 3) :=
              mul_le_mul_of_nonneg_right (ihj hj_lt.le) (by positivity)
          _ ≤ ((ball G F A (j + 1)).card : ℝ) := hmul
    have hfinal := hgeom ℓ₀ le_rfl
    have hexp_ge : Real.exp ((Real.log (Real.log n)) ^ 2 / 4) ≤ (1 + 1 / (Real.log (Real.log n)) ^ 3) ^ ℓ₀ := by
      have h1 : Real.exp (1 / (2 * (Real.log (Real.log n)) ^ 3)) ≤ 1 + 1 / (Real.log (Real.log n)) ^ 3 := by
        have hle1 : 1 / (Real.log (Real.log n)) ^ 3 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by linarith)
        have := exp_half_le_one_add (by positivity) hle1
        have heq : 1 / (Real.log (Real.log n)) ^ 3 / 2 = 1 / (2 * (Real.log (Real.log n)) ^ 3) := by ring
        rwa [heq] at this
      have h2 : Real.exp ((ℓ₀ : ℝ) * (1 / (2 * (Real.log (Real.log n)) ^ 3))) ≤
          (1 + 1 / (Real.log (Real.log n)) ^ 3) ^ ℓ₀ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h1 ℓ₀
      have h3 : (Real.log (Real.log n)) ^ 2 / 4 ≤ (ℓ₀ : ℝ) * (1 / (2 * (Real.log (Real.log n)) ^ 3)) := by
        have hll_pos : 0 < Real.log (Real.log n) := by linarith
        have := mul_le_mul_of_nonneg_right hℓ₀_ge (by positivity : 0 ≤ 1 / (2 * (Real.log (Real.log n)) ^ 3))
        have hsimp : (Real.log (Real.log n)) ^ 5 / 2 * (1 / (2 * (Real.log (Real.log n)) ^ 3)) =
            (Real.log (Real.log n)) ^ 2 / 4 := by field_simp; ring
        linarith
      exact (Real.exp_le_exp.mpr h3).trans h2
    -- Show m^(400 * k) < exp((log log n)^2 / 4)
    have hm_lt_exp : (m : ℝ) ^ (400 * k) < Real.exp ((Real.log (Real.log n)) ^ 2 / 4) := by
      have h1 : (m : ℝ) ^ (400 * k) ≤ (Real.log n) ^ (1600 * k) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_log4 (400 * k)
        rw [← pow_mul] at this
        simpa [show 4 * (400 * k) = 1600 * k by ring] using this
      have h2 : (Real.log n) ^ (1600 * k) < Real.exp ((Real.log (Real.log n)) ^ 2 / 4) := by
        rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_pow]
        have hcast : ((1600 * k : ℕ) : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1600 * k ≤ 1600 * k + 2 by omega)
        have hbig : 100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 + 100 ≤ Real.log (Real.log n) := by
          have hdiv : ((1600 * k + 2 : ℕ) : ℝ) ^ 2 ≤ ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ :=
            le_div_self (by positivity) hε₁ hε₁_lt.le
          have hmul : 100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 ≤
              100 * ((1600 * k + 2 : ℕ) : ℝ) ^ 2 / ε₁ := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
          linarith only [hlln_big, hmul]
        have hge1 : 1 ≤ ((1600 * k + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ 1600 * k + 2 by omega)
        have hsq : ((1600 * k + 2 : ℕ) : ℝ) ≤ ((1600 * k + 2 : ℕ) : ℝ) ^ 2 := by
          nlinarith only [hge1]
        have hle : ((1600 * k : ℕ) : ℝ) < Real.log (Real.log n) / 4 := by
          linarith only [hcast, hsq, hbig]
        nlinarith only [hle, hlln_ge20]
      linarith only [h1, h2]
    linarith only [hfinal, hexp_ge, hm_lt_exp, hle_m]
  -- Part (ii): n / 2 < (ball G F' A m).card
  refine ⟨hpart1, ?_⟩
  by_contra hle_half
  push Not at hle_half
  have hℓ₀_le_m : ℓ₀ ≤ m := by
    have : (ℓ₀ : ℝ) ≤ (m : ℝ) := by
      have hfl : 16 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      have h4 : (Real.log (Real.log n)) ^ 5 ≤ 16 / ε₁ * (Real.log n) ^ 3 / 4 := hn_l0_m
      have hbig : 4 ≤ 16 / ε₁ * (Real.log n) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge100])
        have h2 : 16 ≤ 16 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
        nlinarith only [h1, h2]
      linarith only [hfl, h4, hbig, hℓ₀_le]
    exact_mod_cast this
  -- Since d ≥ 15 / ε₂, 15 * n / (ε₂ * d) ≤ n, so rho n ε₁ t ≥ ε₁ / (Real.log n)^2!
  have hrho_n : ε₁ / (Real.log n) ^ 2 ≤ rho n ε₁ t := by
    dsimp [rho]
    have hnot : ¬ (n < t / 5) := by
      dsimp [t]; nlinarith only [hd_le, hε₂_lt, hd_pos]
    rw [if_neg hnot]
    have h15_le_t : 15 ≤ t := by
      dsimp [t]; have := (div_le_iff₀ hε₂).mp hd_15; linarith only [this]
    have harg : 15 * n / t ≤ n := by
      rw [div_le_iff₀ ht_pos]; nlinarith only [h15_le_t, hn_pos]
    have hlog_pos : 0 < Real.log (15 * n / t) := by
      have h3 : (3 : ℝ) ≤ 15 * n / t := by
        rw [le_div_iff₀ ht_pos]; dsimp [t]; nlinarith only [hd_le, hε₂_lt, hd_pos]
      exact lt_trans zero_lt_one (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3))
    have hlog_le : Real.log (15 * n / t) ≤ Real.log n := Real.log_le_log (by positivity) harg
    exact div_le_div_of_nonneg_left hε₁.le (pow_pos hlog_pos 2)
      (pow_le_pow_left₀ hlog_pos.le hlog_le 2)
  have hstep2 : ∀ r, ℓ₀ ≤ r → r < m →
      ((ball G F' A r).card : ℝ) * (1 + ε₁ / (4 * (Real.log n) ^ 2)) ≤
        ((ball G F' A (r + 1)).card : ℝ) := by
    intro r hr_lo hr_hi
    set Ar := ball G F' A r
    have hAr_ge_m : (m : ℝ) ^ (400 * k) < (Ar.card : ℝ) :=
      lt_of_lt_of_le hpart1 (Nat.cast_le.mpr (Finset.card_le_card (ball_mono_radius G F' A hr_lo)))
    have hAr_ge_A : (A.card : ℝ) ≤ (Ar.card : ℝ) := by
      exact_mod_cast Finset.card_le_card ((subset_ball_zero hAF').trans (ball_mono_radius G F' A (Nat.zero_le r)))
    have hAr_lo : t / 2 ≤ (Ar.card : ℝ) := hA_lo.trans hAr_ge_A
    have hAr_hi : (Ar.card : ℝ) ≤ n / 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card (ball_mono_radius G F' A hr_hi.le))).trans hle_half
    have hexp_Ar := hexp Ar ((ball_subset_S G F' A r).trans Finset.sdiff_subset) hAr_lo hAr_hi
    have hrho_Ar : ε₁ / (Real.log n) ^ 2 ≤ rho (Ar.card : ℝ) ε₁ t :=
      hrho_n.trans (rho_anti hε₁ ht_pos (by linarith) (by linarith))
    have hX_Ar : (X.card : ℝ) ≤ (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t / 4 := by
      have := mul_rho_mono hε₁ ht_pos hA_lo hAr_ge_A
      linarith
    have hY_Ar : (Y.card : ℝ) ≤ (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t / 4 := by
      have h1 : (m : ℝ) ^ (300 * k) * (m : ℝ) ^ (100 * k) = (m : ℝ) ^ (400 * k) := by
        rw [← pow_add]; congr 1; omega
      have h2 : (Real.log n) ^ 300 ≤ (m : ℝ) ^ (100 * k) := by
        have h2b : ((Real.log n) ^ 3) ^ (100 * k) ≤ (m : ℝ) ^ (100 * k) :=
          pow_le_pow_left₀ (by positivity) hm_real_ge _
        rw [← pow_mul] at h2b
        have h2c : (Real.log n) ^ 300 ≤ (Real.log n) ^ (3 * (100 * k)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact h2c.trans h2b
      have h3 : (4 : ℝ) ≤ (Real.log n) ^ 300 * (ε₁ / (Real.log n) ^ 2) := by
        have hsimp : (Real.log n) ^ 300 * (ε₁ / (Real.log n) ^ 2) =
            (Real.log n) ^ 298 * ε₁ := by
          have : (Real.log n) ^ 300 = (Real.log n) ^ 298 * (Real.log n) ^ 2 := by ring
          rw [this]; field_simp
        rw [hsimp]
        have hpow : Real.log n ≤ (Real.log n) ^ 298 := by
          calc Real.log n = (Real.log n) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log n) ^ 298 := pow_le_pow_right₀ (by linarith) (by omega)
        have hε : 8 / ε₁ ≤ Real.log n := by
          have h8 : 8 / ε₁ ≤ 16 / ε₁ := div_le_div_of_nonneg_right (by norm_num) hε₁.le
          have ha : 0 < 15 / ε₂ := by positivity
          have hb : 0 ≤ 10 * (k : ℝ) / ε₁ := by positivity
          linarith only [hlogn_ge, h8, ha, hb]
        have hmul : 8 ≤ Real.log n * ε₁ := (div_le_iff₀ hε₁).mp hε
        nlinarith only [hmul, hpow, hε₁]
      have h4 : 4 * (Y.card : ℝ) ≤ (m : ℝ) ^ (400 * k) * (ε₁ / (Real.log n) ^ 2) := by
        calc 4 * (Y.card : ℝ) ≤ 4 * (m : ℝ) ^ (300 * k) := by linarith
          _ ≤ ((Real.log n) ^ 300 * (ε₁ / (Real.log n) ^ 2)) * (m : ℝ) ^ (300 * k) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ ≤ ((m : ℝ) ^ (100 * k) * (ε₁ / (Real.log n) ^ 2)) * (m : ℝ) ^ (300 * k) := by
              gcongr
          _ = (m : ℝ) ^ (400 * k) * (ε₁ / (Real.log n) ^ 2) := by
              rw [← h1]; ring
      have h5 : (m : ℝ) ^ (400 * k) * (ε₁ / (Real.log n) ^ 2) ≤
          (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t :=
        mul_le_mul hAr_ge_m.le hrho_Ar (by positivity) (Nat.cast_nonneg _)
      linarith
    have hZ_Ar : ((nbrSet G S Ar ∩ Z).card : ℝ) ≤ (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t / 4 := by
      have hlim : (nbrSet G S Ar ∩ Z).card ≤ k * (r + 1) := by
        simpa [Ar, F'] using hlimZ (r + 1) (by omega)
      have hkm : ((nbrSet G S Ar ∩ Z).card : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
        have h1 : ((nbrSet G S Ar ∩ Z).card : ℝ) ≤ (k : ℝ) * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hlim
        have h2 : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_hi
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) k]
      have hpow_ge : (Real.log n) ^ (1200 * k - 2) * ε₁ ≤
          (m : ℝ) ^ (400 * k) * (ε₁ / (Real.log n) ^ 2) := by
        have h1 : ((Real.log n) ^ 3) ^ (400 * k) ≤ (m : ℝ) ^ (400 * k) :=
          pow_le_pow_left₀ (by positivity) hm_real_ge _
        rw [← pow_mul] at h1
        have h2 : (Real.log n) ^ (1200 * k - 2) * (Real.log n) ^ 2 = (Real.log n) ^ (3 * (400 * k)) := by
          rw [← pow_add]; congr 1; omega
        have h3 : (Real.log n) ^ (1200 * k - 2) * ε₁ =
            (Real.log n) ^ (3 * (400 * k)) * (ε₁ / (Real.log n) ^ 2) := by
          rw [← h2]; field_simp
        rw [h3]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4km : 4 * ((k : ℝ) * (m : ℝ)) ≤ (16 / ε₁ * (Real.log n) ^ 3) * (4 * (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hm_real_le (show 0 ≤ 4 * (k : ℝ) by positivity)
        linarith
      have h5 : (m : ℝ) ^ (400 * k) * (ε₁ / (Real.log n) ^ 2) ≤
          (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t :=
        mul_le_mul hAr_ge_m.le hrho_Ar (by positivity) (Nat.cast_nonneg _)
      linarith
    have h3 := card_nbrSet_sdiff_three G S X Y Z Ar
    have h3r : ((nbrSet G S Ar).card : ℝ) ≤
        ((nbrSet G F' Ar).card : ℝ) + (X.card : ℝ) + (Y.card : ℝ) + ((nbrSet G S Ar ∩ Z).card : ℝ) := by
      exact_mod_cast h3
    have hnbr_ge : (Ar.card : ℝ) * (ε₁ / (4 * (Real.log n) ^ 2)) ≤ ((nbrSet G F' Ar).card : ℝ) := by
      have h1 : (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t / 4 ≤ ((nbrSet G F' Ar).card : ℝ) := by
        linarith only [hexp_Ar, hX_Ar, hY_Ar, hZ_Ar, h3r]
      have h2 : (Ar.card : ℝ) * (ε₁ / (Real.log n) ^ 2) / 4 ≤
          (Ar.card : ℝ) * rho (Ar.card : ℝ) ε₁ t / 4 := by gcongr
      have h3 : (Ar.card : ℝ) * (ε₁ / (Real.log n) ^ 2) / 4 =
          (Ar.card : ℝ) * (ε₁ / (4 * (Real.log n) ^ 2)) := by ring
      linarith only [h1, h2, h3]
    have hsucc : ((ball G F' A (r + 1)).card : ℝ) = ((Ar.card : ℝ)) + ((nbrSet G F' Ar).card : ℝ) := by
      exact_mod_cast card_ball_succ G F' A r
    linarith
  have hgeom2 : ∀ j ≤ m - ℓ₀,
      ((ball G F' A ℓ₀).card : ℝ) * (1 + ε₁ / (4 * (Real.log n) ^ 2)) ^ j ≤
        ((ball G F' A (ℓ₀ + j)).card : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ihj =>
      intro hj
      have hstep := hstep2 (ℓ₀ + j) (by omega) (by omega)
      have h1 := ihj (by omega)
      calc ((ball G F' A ℓ₀).card : ℝ) * (1 + ε₁ / (4 * (Real.log n) ^ 2)) ^ (j + 1)
          = (((ball G F' A ℓ₀).card : ℝ) * (1 + ε₁ / (4 * (Real.log n) ^ 2)) ^ j) *
              (1 + ε₁ / (4 * (Real.log n) ^ 2)) := by ring
        _ ≤ ((ball G F' A (ℓ₀ + j)).card : ℝ) * (1 + ε₁ / (4 * (Real.log n) ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ((ball G F' A (ℓ₀ + j + 1)).card : ℝ) := hstep
  have hm_eq : ℓ₀ + (m - ℓ₀) = m := Nat.add_sub_of_le hℓ₀_le_m
  have hfinal2 := hgeom2 (m - ℓ₀) le_rfl
  rw [hm_eq] at hfinal2
  have hB0_ge1 : (1 : ℝ) ≤ (ball G F' A ℓ₀).card := by
    have : 1 ≤ (m : ℝ) ^ (400 * k) := one_le_pow₀ (by linarith [show 1 ≤ (Real.log n) ^ 3 from one_le_pow₀ (by linarith)])
    linarith
  have hdiff_ge : (16 / ε₁ * (Real.log n) ^ 3) / 2 ≤ ((m - ℓ₀ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hℓ₀_le_m]
    have hfl : 16 / ε₁ * (Real.log n) ^ 3 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hbig : 4 ≤ 16 / ε₁ * (Real.log n) ^ 3 := by
      have h1 : 1 ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith only [hlogn_ge, show 0 < 16 / ε₁ by positivity, show 0 < 15 / ε₂ by positivity, show 0 ≤ 10 * (k : ℝ) / ε₁ by positivity])
      have h2 : 16 ≤ 16 / ε₁ := by rw [le_div_iff₀ hε₁]; linarith only [hε₁, hε₁_lt]
      nlinarith only [h1, h2]
    linarith only [hfl, hbig, hℓ₀_le, hn_l0_m]
  have hstep_exp : Real.exp (ε₁ / (8 * (Real.log n) ^ 2)) ≤ 1 + ε₁ / (4 * (Real.log n) ^ 2) := by
    have hle1 : ε₁ / (4 * (Real.log n) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : 1 ≤ (Real.log n) ^ 2 := one_le_pow₀ (by linarith only [hlogn_ge, show 0 < 16 / ε₁ by positivity, show 0 < 15 / ε₂ by positivity, show 0 ≤ 10 * (k : ℝ) / ε₁ by positivity])
      nlinarith only [h1, hε₁_lt]
    have := exp_half_le_one_add (by positivity) hle1
    have heq : ε₁ / (4 * (Real.log n) ^ 2) / 2 = ε₁ / (8 * (Real.log n) ^ 2) := by ring
    rwa [heq] at this
  have hgt_n : n ≤ (1 + ε₁ / (4 * (Real.log n) ^ 2)) ^ (m - ℓ₀) := by
    calc n = Real.exp (Real.log n) := (Real.exp_log hn_pos).symm
      _ ≤ Real.exp (((m - ℓ₀ : ℕ) : ℝ) * (ε₁ / (8 * (Real.log n) ^ 2))) := by
          apply Real.exp_le_exp.mpr
          have h1 := mul_le_mul_of_nonneg_right hdiff_ge (by positivity : 0 ≤ ε₁ / (8 * (Real.log n) ^ 2))
          have hsimp : (16 / ε₁ * (Real.log n) ^ 3) / 2 * (ε₁ / (8 * (Real.log n) ^ 2)) =
              Real.log n := by field_simp; ring
          linarith only [h1, hsimp]
      _ = (Real.exp (ε₁ / (8 * (Real.log n) ^ 2))) ^ (m - ℓ₀) := Real.exp_nat_mul _ _
      _ ≤ (1 + ε₁ / (4 * (Real.log n) ^ 2)) ^ (m - ℓ₀) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hstep_exp _
  nlinarith only [hfinal2, hB0_ge1, hgt_n, hle_half, hn_pos]

/-- Lemma 3.3 of Liu–Montgomery (2023) (`limit-contact`):
Expanding a set `A` of size `≥ ε₂ * d / 2` in an `(ε₁, ε₂ * d)`-expander `G[S]` while avoiding
`X`, `Y`, `Z` yields `|B^{ℓ₀}| > m^(400 * k)` and `|B^m| > |S| / 2`. -/
theorem limit_contact (ε₁ ε₂ : ℝ) (k : ℕ) (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1)
    (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1) (hk : 1 ≤ k) :
    ∃ d₀ : ℝ, 100 ≤ d₀ ∧ ∀ (G : SimpleGraph V) (S A X Y Z : Finset V) (d : ℝ),
      d₀ ≤ d → d ≤ (S.card : ℝ) →
      IsSublinearExpander G S ε₁ (ε₂ * d) →
      A ⊆ S → X ⊆ S \ A → Y ⊆ S \ A → Z ⊆ S \ A →
      ε₂ * d / 2 ≤ (A.card : ℝ) →
      (X.card : ℝ) ≤ (A.card : ℝ) * rho (A.card : ℝ) ε₁ (ε₂ * d) / 4 →
      let m : ℕ := Nat.floor (16 / ε₁ * (Real.log (S.card : ℝ)) ^ 3)
      let ℓ₀ : ℕ := Nat.floor ((Real.log (Real.log (S.card : ℝ))) ^ 5)
      Disjoint (ball G (S \ (X ∪ Z)) A ℓ₀) Y →
      (Y.card : ℝ) ≤ (m : ℝ) ^ (300 * k) →
      HasLimitedContact G S A Z k →
      ((m : ℝ) ^ (400 * k) < (ball G (S \ (X ∪ Y ∪ Z)) A ℓ₀).card ∧
       (S.card : ℝ) / 2 < (ball G (S \ (X ∪ Y ∪ Z)) A m).card) := by
  obtain ⟨d₀, hd₀, hcore⟩ := limit_contact_avoid (V := V) ε₁ ε₂ k hε₁ hε₁_lt hε₂ hε₂_lt hk
  refine ⟨d₀, hd₀, fun G S A X Y Z d hd_ge hd_le hexp hAS hXS hYS hZS hA_lo hX_hi hdisjY hY_hi hlimZ => ?_⟩
  refine hcore G S A X Y Z d hd_ge hd_le hexp hAS hXS hYS hZS hA_lo hX_hi hdisjY hY_hi ?_
  intro i hi
  have hsub : nbrSet G S (ball G (S \ (X ∪ Y ∪ Z)) A (i - 1)) ∩ Z ⊆
      nbrSet G S (ball G (S \ Z) A (i - 1)) ∩ Z := by
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    refine ⟨?_, hv.2⟩
    rw [mem_nbrSet] at hv ⊢
    rcases hv.1 with ⟨hvS, _, u, hu, hadj⟩
    refine ⟨hvS, ?_, u, ball_mono_S (by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_union] at hz ⊢
      exact ⟨hz.1, fun h => hz.2 (Or.inr h)⟩) (i - 1) hu, hadj⟩
    intro hv_in
    exact (Finset.mem_sdiff.mp (ball_subset_S G (S \ Z) A (i - 1) hv_in)).2 hv.2
  exact (Finset.card_le_card hsub).trans (hlimZ i hi)

end LimitContactAndConnect

end Jsp0083
