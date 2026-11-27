import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic Definitions for Erdős Problem #143

Defines `WellSeparatedSet` (verbatim from `FormalConjectures/ErdosProblems/143.lean`),
primitive sets, height `H(α)`, bracket `[α, β]`, rational prime support `p ∈ ρ`,
`ω(ρ; z)`, `L(ρ; z)`, and `Lemma 2.5` (`lem:R for rational ratio` of KLL25).
-/

namespace Erdos143

open Finset Nat
open scoped Classical

/--
Let `A ⊆ (1, ∞)` be a countably infinite set such that for all `x ≠ y ∈ A` and
integers `k ≥ 1` we have `|k * x - y| ≥ 1`.
Verbatim from `FormalConjectures/ErdosProblems/143.lean`.
-/
def WellSeparatedSet (A : Set ℝ) : Prop :=
  (A ⊆ (Set.Ioi (1 : ℝ))) ∧ Set.Infinite A ∧ Set.Countable A ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → (∀ k ≥ (1 : ℕ), 1 ≤ |k * x - y|))

/-- A set of positive integers is primitive if no distinct element divides another. -/
def IsPrimitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/-- A set of positive rationals has primitive numerators if for every `q ≥ 1`,
`{a ∈ ℕ : a/q ∈ R, gcd(a, q) = 1}` is primitive (`dfn:numerator primitive`). -/
def IsNumeratorPrimitive (R : Set ℚ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → IsPrimitive {a : ℕ | 1 ≤ a ∧ a.Coprime q ∧ ((a : ℚ) / (q : ℚ)) ∈ R}

/-- The height of a positive rational number `q = a / b` (in reduced form): `max a b`. -/
def ratHeight (r : ℚ) : ℕ := max r.num.natAbs r.den

/-- The height of a real number `α > 0` as `WithTop ℕ`: `ratHeight r` if `α = (r : ℝ)`, else `⊤`. -/
noncomputable def realHeight (α : ℝ) : WithTop ℕ :=
  if h : ∃ r : ℚ, (r : ℝ) = α then (ratHeight h.choose : WithTop ℕ) else ⊤

/-- Real-valued bracket `[α, β] = H(α / β) / max(α, β)` when `α / β ∈ ℚ` (and `0` otherwise). -/
noncomputable def bracket (α β : ℝ) : ℝ :=
  if h : ∃ r : ℚ, (r : ℝ) = α / β then (ratHeight h.choose : ℝ) / max α β else 0

/-- Whether `α / β` is rational. -/
def RatioRat (α β : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = α / β

lemma rat_num_pos_of_pos {r : ℚ} (hr : 0 < r) : 0 < r.num.natAbs := by
  have h1 : 0 < r.num := Rat.num_pos.mpr hr
  omega

lemma rat_eq_div_num_den {r : ℚ} (hr : 0 < r) :
    r = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
  have h1 : 0 < r.num := Rat.num_pos.mpr hr
  have h2 : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg h1.le
  calc r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    _ = ((r.num.natAbs : ℤ) : ℚ) / (r.den : ℚ) := by rw [h2]
    _ = (r.num.natAbs : ℚ) / (r.den : ℚ) := by rw [Int.cast_natCast]

lemma rat_coprime_num_den (r : ℚ) : r.num.natAbs.Coprime r.den := r.reduced

/-- Helper: if `a / b = c / d` in `ℚ` with `a,b,c,d > 0` and both reduced, then `a = c ∧ b = d`. -/
lemma eq_of_reduced_div_eq {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d)
    (heq : (a : ℚ) / (b : ℚ) = (c : ℚ) / (d : ℚ)) : a = c ∧ b = d := by
  have hcross : a * d = c * b := by
    have hne1 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hne2 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h3 : (a : ℚ) * (d : ℚ) = (c : ℚ) * (b : ℚ) := by
      rw [div_eq_div_iff hne1 hne2] at heq; exact heq
    exact_mod_cast h3
  have hd1 : b ∣ d := hab.symm.dvd_of_dvd_mul_left ⟨c, by linarith⟩
  have hd2 : d ∣ b := hcd.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hbd : b = d := Nat.dvd_antisymm hd1 hd2
  rw [hbd] at hcross
  exact ⟨Nat.mul_right_cancel hd hcross, hbd⟩

lemma rat_inv_num_den {r : ℚ} (hr : 0 < r) :
    (r⁻¹).num.natAbs = r.den ∧ (r⁻¹).den = r.num.natAbs := by
  have hpos : 0 < r⁻¹ := inv_pos.mpr hr
  have heq : ((r⁻¹).num.natAbs : ℚ) / ((r⁻¹).den : ℚ) = (r.den : ℚ) / (r.num.natAbs : ℚ) := by
    rw [← rat_eq_div_num_den hpos]
    conv_lhs => rw [rat_eq_div_num_den hr]
    rw [inv_div]
  exact eq_of_reduced_div_eq (r⁻¹).den_pos (rat_num_pos_of_pos hr) (r⁻¹).reduced r.reduced.symm heq

lemma ratHeight_inv {r : ℚ} (hr : 0 < r) : ratHeight r⁻¹ = ratHeight r := by
  have h := rat_inv_num_den hr
  simp only [ratHeight, h.1, h.2, max_comm]

lemma ratHeight_mul_le (r₁ r₂ : ℚ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ratHeight (r₁ * r₂) ≤ ratHeight r₁ * ratHeight r₂ := by
  have hpos : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  have heq : ((r₁ * r₂).num.natAbs : ℚ) / ((r₁ * r₂).den : ℚ) =
      ((r₁.num.natAbs * r₂.num.natAbs : ℕ) : ℚ) / ((r₁.den * r₂.den : ℕ) : ℚ) := by
    rw [← rat_eq_div_num_den hpos]
    conv_lhs => rw [rat_eq_div_num_den hr₁, rat_eq_div_num_den hr₂]
    push_cast; field_simp
  have hne1 : ((r₁ * r₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r₁ * r₂).den_pos.ne'
  have hne2 : ((r₁.den * r₂.den : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos r₁.den_pos r₂.den_pos).ne'
  have hcross : (r₁ * r₂).num.natAbs * (r₁.den * r₂.den) =
      (r₁.num.natAbs * r₂.num.natAbs) * (r₁ * r₂).den := by
    have h3 : ((r₁ * r₂).num.natAbs : ℚ) * ((r₁.den * r₂.den : ℕ) : ℚ) =
        ((r₁.num.natAbs * r₂.num.natAbs : ℕ) : ℚ) * ((r₁ * r₂).den : ℚ) := by
      rw [div_eq_div_iff hne1 hne2] at heq; exact heq
    exact_mod_cast h3
  have hd1 : (r₁ * r₂).num.natAbs ∣ r₁.num.natAbs * r₂.num.natAbs :=
    (r₁ * r₂).reduced.dvd_of_dvd_mul_right ⟨r₁.den * r₂.den, by linarith⟩
  have hd2 : (r₁ * r₂).den ∣ r₁.den * r₂.den :=
    (r₁ * r₂).reduced.symm.dvd_of_dvd_mul_left ⟨r₁.num.natAbs * r₂.num.natAbs, by linarith⟩
  have hle1 : (r₁ * r₂).num.natAbs ≤ r₁.num.natAbs * r₂.num.natAbs :=
    Nat.le_of_dvd (Nat.mul_pos (rat_num_pos_of_pos hr₁) (rat_num_pos_of_pos hr₂)) hd1
  have hle2 : (r₁ * r₂).den ≤ r₁.den * r₂.den :=
    Nat.le_of_dvd (Nat.mul_pos r₁.den_pos r₂.den_pos) hd2
  simp only [ratHeight]
  exact max_le (hle1.trans (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)))
    (hle2.trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)))

/-- Lemma 2.5(a): `[α, β] = [β, α]` for `α, β > 0`. -/
lemma bracket_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    bracket α β = bracket β α := by
  simp only [bracket]
  by_cases h : ∃ r : ℚ, (r : ℝ) = α / β
  · have h' : ∃ r : ℚ, (r : ℝ) = β / α := by
      obtain ⟨r, hr⟩ := h
      exact ⟨r⁻¹, by rw [Rat.cast_inv, hr, inv_div]⟩
    rw [dif_pos h, dif_pos h', max_comm]
    congr 1
    have hr_pos : 0 < h.choose := by
      have : (0 : ℝ) < (h.choose : ℝ) := by rw [h.choose_spec]; positivity
      exact_mod_cast this
    have heq : h'.choose = h.choose⁻¹ :=
      Rat.cast_injective (by rw [h'.choose_spec, Rat.cast_inv, h.choose_spec, inv_div])
    rw [heq, ratHeight_inv hr_pos]
  · have h' : ¬ ∃ r : ℚ, (r : ℝ) = β / α := fun ⟨r, hr⟩ =>
      h ⟨r⁻¹, by rw [Rat.cast_inv, hr, inv_div]⟩
    rw [dif_neg h, dif_neg h']

/-- Lemma 2.5(b): If `α / β = s / t` in reduced form (`gcd s t = 1`, `s, t ≥ 1`), then
`[α, β] = s / α = t / β`. -/
lemma bracket_of_reduced {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hcop : s.Coprime t) (hdiv : α / β = (s : ℝ) / (t : ℝ)) :
    bracket α β = (s : ℝ) / α ∧ bracket α β = (t : ℝ) / β := by
  have hrat : ∃ r : ℚ, (r : ℝ) = α / β := ⟨(s : ℚ) / (t : ℚ), by push_cast; exact hdiv.symm⟩
  have hval : hrat.choose = (s : ℚ) / (t : ℚ) :=
    Rat.cast_injective (by rw [hrat.choose_spec, hdiv]; push_cast; rfl)
  have hnum_den : hrat.choose.num.natAbs = s ∧ hrat.choose.den = t := by
    have hrpos : 0 < hrat.choose := by rw [hval]; positivity
    have heq : (hrat.choose.num.natAbs : ℚ) / (hrat.choose.den : ℚ) = (s : ℚ) / (t : ℚ) := by
      rw [← rat_eq_div_num_den hrpos, hval]
    exact eq_of_reduced_div_eq hrat.choose.den_pos ht hrat.choose.reduced hcop heq
  have hst : (s : ℝ) / α = (t : ℝ) / β := by
    have : α * (t : ℝ) = β * (s : ℝ) := by
      rw [div_eq_div_iff hβ.ne' (by positivity)] at hdiv; linarith
    rw [div_eq_div_iff hα.ne' hβ.ne']; linarith
  have hbr : bracket α β = ((max s t : ℕ) : ℝ) / max α β := by
    simp only [bracket, dif_pos hrat, ratHeight, hnum_den.1, hnum_den.2]
  rw [hbr]
  rcases le_total α β with hle | hle
  · have hst_le : s ≤ t := by
      have : (s : ℝ) / (t : ℝ) ≤ 1 := by rw [← hdiv, div_le_one hβ]; exact hle
      have : (s : ℝ) ≤ (t : ℝ) := (div_le_one (by positivity)).mp this
      exact_mod_cast this
    rw [max_eq_right hst_le, max_eq_right hle]
    exact ⟨hst.symm, rfl⟩
  · have hts_le : t ≤ s := by
      have : (1 : ℝ) ≤ (s : ℝ) / (t : ℝ) := by rw [← hdiv, one_le_div hβ]; exact hle
      have : (t : ℝ) ≤ (s : ℝ) := (one_le_div (by positivity)).mp this
      exact_mod_cast this
    rw [max_eq_left hts_le, max_eq_left hle]
    exact ⟨rfl, hst⟩

/-- Lemma 2.5(c): For reduced positive rationals `α = a/q` and `β = b/r`,
`[α, β] = (q * r) / (gcd(q, r) * gcd(a, b))`. -/
lemma bracket_of_rats {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    bracket (α : ℝ) (β : ℝ) =
      ((α.den * β.den : ℕ) : ℝ) / ((Nat.gcd α.den β.den * Nat.gcd α.num.natAbs β.num.natAbs : ℕ) : ℝ) := by
  set a := α.num.natAbs
  set q := α.den
  set b := β.num.natAbs
  set r := β.den
  have ha : 0 < a := rat_num_pos_of_pos hα
  have hq : 0 < q := α.den_pos
  have hb : 0 < b := rat_num_pos_of_pos hβ
  have hr : 0 < r := β.den_pos
  set gab := Nat.gcd a b
  set gqr := Nat.gcd q r
  have hgab : 0 < gab := Nat.gcd_pos_of_pos_left b ha
  have hgqr : 0 < gqr := Nat.gcd_pos_of_pos_left r hq
  set a₁ := a / gab
  set b₁ := b / gab
  set q₁ := q / gqr
  set r₁ := r / gqr
  have ha₁ : 0 < a₁ := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hgab
  have hb₁ : 0 < b₁ := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hgab
  have hq₁ : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hgqr
  have hr₁ : 0 < r₁ := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right q r)) hgqr
  have hcop_ab : a₁.Coprime b₁ := Nat.coprime_div_gcd_div_gcd hgab
  have hcop_qr : q₁.Coprime r₁ := Nat.coprime_div_gcd_div_gcd hgqr
  have hcop_aq : a₁.Coprime q₁ :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r)) α.reduced)
  have hcop_br : b₁.Coprime r₁ :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b))
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q r)) β.reduced)
  have hcop : (a₁ * r₁).Coprime (b₁ * q₁) :=
    (hcop_ab.mul_right hcop_aq).mul_left (hcop_br.symm.mul_right hcop_qr.symm)
  have hα_eq : (α : ℝ) = (a : ℝ) / (q : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (rat_eq_div_num_den hα)
    push_cast at this; exact this
  have hβ_eq : (β : ℝ) = (b : ℝ) / (r : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (rat_eq_div_num_den hβ)
    push_cast at this; exact this
  have ha_mul : a₁ * gab = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_mul : b₁ * gab = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hq_mul : q₁ * gqr = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q r)
  have hr_mul : r₁ * gqr = r := Nat.div_mul_cancel (Nat.gcd_dvd_right q r)
  have hdiv : (α : ℝ) / (β : ℝ) = ((a₁ * r₁ : ℕ) : ℝ) / ((b₁ * q₁ : ℕ) : ℝ) := by
    rw [hα_eq, hβ_eq]
    have h1 : (a : ℝ) = (a₁ : ℝ) * (gab : ℝ) := by exact_mod_cast ha_mul.symm
    have h2 : (b : ℝ) = (b₁ : ℝ) * (gab : ℝ) := by exact_mod_cast hb_mul.symm
    have h3 : (q : ℝ) = (q₁ : ℝ) * (gqr : ℝ) := by exact_mod_cast hq_mul.symm
    have h4 : (r : ℝ) = (r₁ : ℝ) * (gqr : ℝ) := by exact_mod_cast hr_mul.symm
    push_cast
    rw [h1, h2, h3, h4]
    field_simp
  have hbr := (bracket_of_reduced (by exact_mod_cast hα) (by exact_mod_cast hβ)
    (Nat.mul_pos ha₁ hr₁) (Nat.mul_pos hb₁ hq₁) hcop hdiv).1
  rw [hbr, hα_eq]
  have h1 : (a : ℝ) = (a₁ : ℝ) * (gab : ℝ) := by exact_mod_cast ha_mul.symm
  have h4 : (r : ℝ) = (r₁ : ℝ) * (gqr : ℝ) := by exact_mod_cast hr_mul.symm
  push_cast
  rw [h1, h4]
  field_simp

/-- Scaling property of the bracket: `[γ * ρ, γ * σ] = [ρ, σ] / γ` for `γ, ρ, σ > 0`. -/
lemma bracket_mul_left {γ ρ σ : ℝ} (hγ : 0 < γ) :
    bracket (γ * ρ) (γ * σ) = bracket ρ σ / γ := by
  have hratio : (γ * ρ) / (γ * σ) = ρ / σ := mul_div_mul_left ρ σ hγ.ne'
  simp only [bracket, hratio]
  split_ifs with h
  · rw [← mul_max_of_nonneg ρ σ hγ.le, div_div, mul_comm (max ρ σ) γ]
  · simp

/-- Prime support of a positive rational `r`: primes dividing `r.num.natAbs * r.den`. -/
def ratPrimeFactors (r : ℚ) : Finset ℕ :=
  (r.num.natAbs * r.den).primeFactors

/-- `ω(ρ; z) = #{p ∈ ρ : p ≤ z}` (`dfn:omega and L`). -/
noncomputable def omegaRat (r : ℚ) (z : ℝ) : ℕ :=
  ((ratPrimeFactors r).filter (fun p : ℕ => (p : ℝ) ≤ z)).card

/-- `L(ρ; z) = ∑_{p ∈ ρ, p > z} 1/p` (`dfn:omega and L`). -/
noncomputable def LRat (r : ℚ) (z : ℝ) : ℝ :=
  ∑ p ∈ (ratPrimeFactors r).filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / (p : ℝ)

/-- Real-ratio version of `L(α/β; z)` (0 if `α/β ∉ ℚ`). -/
noncomputable def LReal (α β z : ℝ) : ℝ :=
  if h : ∃ r : ℚ, (r : ℝ) = α / β then LRat h.choose z else 0

lemma LRat_inv {r : ℚ} (hr : 0 < r) (z : ℝ) : LRat r⁻¹ z = LRat r z := by
  have h := rat_inv_num_den hr
  simp only [LRat, ratPrimeFactors, h.1, h.2, mul_comm]

lemma LReal_mul_left {γ ρ σ z : ℝ} (hγ : 0 < γ) :
    LReal (γ * ρ) (γ * σ) z = LReal ρ σ z := by
  simp only [LReal, mul_div_mul_left ρ σ hγ.ne']

/-- Exact `p`-adic valuation `e_p(r) ∈ ℤ` of a positive rational `r`. -/
def padicValRatInt (p : ℕ) (r : ℚ) : ℤ :=
  (r.num.natAbs.factorization p : ℤ) - (r.den.factorization p : ℤ)

lemma padicValRatInt_pos_iff {p : ℕ} (hp : p.Prime) {r : ℚ} (hr : 0 < r) :
    0 < padicValRatInt p r ↔ p ∣ r.num.natAbs := by
  simp only [padicValRatInt, sub_pos, Nat.cast_lt]
  constructor
  · intro h
    have h1 : 1 ≤ r.num.natAbs.factorization p := by omega
    exact (hp.dvd_iff_one_le_factorization (rat_num_pos_of_pos hr).ne').mpr h1
  · intro h
    have hnot : ¬ p ∣ r.den := fun hd =>
      hp.not_dvd_one (Nat.dvd_gcd h hd |>.trans (by rw [r.reduced.gcd_eq_one]))
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]
    exact (hp.dvd_iff_one_le_factorization (rat_num_pos_of_pos hr).ne').mp h

lemma padicValRatInt_neg_iff {p : ℕ} (hp : p.Prime) {r : ℚ} :
    padicValRatInt p r < 0 ↔ p ∣ r.den := by
  simp only [padicValRatInt, sub_neg, Nat.cast_lt]
  constructor
  · intro h
    have h1 : 1 ≤ r.den.factorization p := by omega
    exact (hp.dvd_iff_one_le_factorization r.den_pos.ne').mpr h1
  · intro h
    have hnot : ¬ p ∣ r.num.natAbs := fun hd =>
      hp.not_dvd_one (Nat.dvd_gcd hd h |>.trans (by rw [r.reduced.gcd_eq_one]))
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]
    exact (hp.dvd_iff_one_le_factorization r.den_pos.ne').mp h

lemma padicValRatInt_div {p : ℕ} {v w : ℚ} (hv : 0 < v) (hw : 0 < w) :
    padicValRatInt p (v / w) = padicValRatInt p v - padicValRatInt p w := by
  have hpos : 0 < v / w := div_pos hv hw
  have heq : ((v / w).num.natAbs : ℚ) / ((v / w).den : ℚ) =
      ((v.num.natAbs * w.den : ℕ) : ℚ) / ((v.den * w.num.natAbs : ℕ) : ℚ) := by
    rw [← rat_eq_div_num_den hpos]
    conv_lhs => rw [rat_eq_div_num_den hv, rat_eq_div_num_den hw]
    push_cast; field_simp
  have hne1 : ((v / w).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v / w).den_pos.ne'
  have hne2 : ((v.den * w.num.natAbs : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos v.den_pos (rat_num_pos_of_pos hw)).ne'
  have hcross : (v / w).num.natAbs * (v.den * w.num.natAbs) =
      (v.num.natAbs * w.den) * (v / w).den := by
    have h3 : ((v / w).num.natAbs : ℚ) * ((v.den * w.num.natAbs : ℕ) : ℚ) =
        ((v.num.natAbs * w.den : ℕ) : ℚ) * ((v / w).den : ℚ) := by
      rw [div_eq_div_iff hne1 hne2] at heq; exact heq
    exact_mod_cast h3
  have hfac := congrArg (fun n => (n.factorization p : ℤ)) hcross
  have hne_l1 : (v / w).num.natAbs ≠ 0 := (rat_num_pos_of_pos hpos).ne'
  have hne_l2 : v.den ≠ 0 := v.den_pos.ne'
  have hne_l3 : w.num.natAbs ≠ 0 := (rat_num_pos_of_pos hw).ne'
  have hne_r1 : v.num.natAbs ≠ 0 := (rat_num_pos_of_pos hv).ne'
  have hne_r2 : w.den ≠ 0 := w.den_pos.ne'
  have hne_r3 : (v / w).den ≠ 0 := (v / w).den_pos.ne'
  rw [Nat.factorization_mul hne_l1 (mul_ne_zero hne_l2 hne_l3), Nat.factorization_mul hne_l2 hne_l3,
    Nat.factorization_mul (mul_ne_zero hne_r1 hne_r2) hne_r3,
    Nat.factorization_mul hne_r1 hne_r2] at hfac
  simp only [Finsupp.add_apply, Nat.cast_add] at hfac
  simp only [padicValRatInt]
  linarith

lemma mem_ratPrimeFactors_iff {p : ℕ} {r : ℚ} (hr : 0 < r) :
    p ∈ ratPrimeFactors r ↔ p.Prime ∧ padicValRatInt p r ≠ 0 := by
  simp only [ratPrimeFactors, Nat.mem_primeFactors, ne_eq,
    mul_eq_zero, (rat_num_pos_of_pos hr).ne', r.den_pos.ne', or_self, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    refine ⟨hp, ?_⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ne_of_gt ((padicValRatInt_pos_iff hp hr).mpr h1)
    · exact ne_of_lt ((padicValRatInt_neg_iff hp).mpr h2)
  · rintro ⟨hp, hne⟩
    refine ⟨hp, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact dvd_mul_of_dvd_right ((padicValRatInt_neg_iff hp).mp hlt) _
    · exact dvd_mul_of_dvd_left ((padicValRatInt_pos_iff hp hr).mp hgt) _

end Erdos143
