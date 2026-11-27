import Erdos338.Main

/-!
# Audit Bridge to `FormalConjectures.ErdosProblems.338`

This module exports the exact theorem names and verbatim statement types from
`FormalConjectures/ErdosProblems/338.lean` (DeepMind Formal Conjectures / JSP-000280):

- `Erdos338.erdos_338.answer`
- `Erdos338.erdos_338`
- `Erdos338.erdos_338.variants.basis_after_finite_removal`
- `Erdos338.erdos_338.variants.same_order_after_finite_removal`
- `Erdos338.erdos_338.variants.bateman`

All four core definitions (`HasOrder`, `HasRestrictedOrder`, `basisOrder`, `restrictedOrder`)
in `Erdos338.Defs` are copied verbatim from `FormalConjectures/ErdosProblems/338.lean`.
-/

namespace Erdos338

open Filter

/-- The necessary and sufficient condition answering `Erdos338.erdos_338`
(Chen–Yang–Zhao, `arXiv:2611.33191`, Theorem 2): local completeness modulo every `q ≥ 1`. -/
def erdos_338.answer : Set ℕ → Prop := IsLocallyComplete

/-- Exact statement matching `FormalConjectures/ErdosProblems/338.lean` (`erdos_338`). -/
theorem erdos_338_main :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) → ((∃ t, HasRestrictedOrder A t) ↔ erdos_338.answer A) :=
  erdos_338

/-- Exact statement matching `FormalConjectures/ErdosProblems/338.lean`
(`erdos_338.variants.basis_after_finite_removal`), proving Theorem 1 of Chen–Yang–Zhao
(`arXiv:2611.33191`). -/
theorem erdos_338.variants.basis_after_finite_removal :
    ∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) →
      ∃ t, HasRestrictedOrder A t :=
  erdos_338_basis_after_finite_removal

/-- Exact statement matching `FormalConjectures/ErdosProblems/338.lean`
(`erdos_338.variants.same_order_after_finite_removal`). -/
theorem erdos_338.variants.same_order_after_finite_removal :
    ∀ A : Set ℕ,
      (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
      ∃ t, HasRestrictedOrder A t :=
  erdos_338_same_order_after_finite_removal

/-- Exact statement matching `FormalConjectures/ErdosProblems/338.lean`
(`erdos_338.variants.bateman`): Bateman's classical example showing that for every `h ≥ 3`,
`A = {1} ∪ {x > 0 : h ∣ x}` is a basis of exact order `h` with no finite restricted order. -/
theorem erdos_338.variants.bateman (h : ℕ) (hh : 3 ≤ h) :
    basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t := by
  let A : Set ℕ := insert 1 {x : ℕ | 0 < x ∧ h ∣ x}
  have hOrder_h : HasOrder A h := by
    refine eventually_atTop.2 ⟨h, fun m hm ↦ ?_⟩
    let q := m / h
    let r := m % h
    have hq1 : 1 ≤ q := Nat.div_pos hm (by omega)
    have hrlt : r < h := Nat.mod_lt m (by omega)
    let S : Multiset ℕ := (h * q) ::ₘ Multiset.replicate r 1
    refine ⟨S, ?_, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx'
      · exact Or.inr ⟨Nat.mul_pos (by omega) hq1, dvd_mul_right h q⟩
      · rw [Multiset.eq_of_mem_replicate hx']; exact Or.inl rfl
    · simp only [S, Multiset.card_cons, Multiset.card_replicate]; omega
    · simp only [S, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.div_add_mod m h
  have hNotOrder_lt : ∀ k : ℕ, k < h → ¬ HasOrder A k := by
    intro k hk hord
    obtain ⟨N, hN⟩ := eventually_atTop.1 hord
    let m : ℕ := h * (N + 1) + (h - 1)
    have hmN : N ≤ m := by dsimp [m]; nlinarith
    obtain ⟨S, hSA, hScard, hSsum⟩ := hN m hmN
    -- Split `S` into copies of `1` and multiples of `h`.
    let S1 : Multiset ℕ := S.filter (· = 1)
    let Smul : Multiset ℕ := S.filter (· ≠ 1)
    have hSsplit : S = S1 + Smul := (Multiset.filter_add_not (· = 1) S).symm
    have hmul_dvd : h ∣ Smul.sum := by
      refine Multiset.dvd_sum fun x hx ↦ ?_
      have hxS : x ∈ S := (Multiset.mem_filter.1 hx).1
      have hxne : x ≠ 1 := (Multiset.mem_filter.1 hx).2
      rcases hSA x hxS with rfl | ⟨_, hdvd⟩
      · exact absurd rfl hxne
      · exact hdvd
    have hS1_sum : S1.sum = S1.card := by
      have hrep : S1 = Multiset.replicate S1.card 1 :=
        Multiset.eq_replicate.2 ⟨rfl, fun x hx ↦ (Multiset.mem_filter.1 hx).2⟩
      conv_lhs => rw [hrep]
      simp
    have hS1_le : S1.card ≤ k :=
      le_trans (Multiset.card_le_card (Multiset.filter_le _ S)) hScard
    have hm_eq : S1.card + Smul.sum = m := by
      rw [← hS1_sum, ← Multiset.sum_add, ← hSsplit, hSsum]
    have hmod : m % h = S1.card % h := by
      rw [← hm_eq]
      obtain ⟨t, ht⟩ := hmul_dvd
      rw [ht, Nat.add_mul_mod_self_left]
    have hm_mod : m % h = h - 1 := by
      dsimp [m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hS1_mod : S1.card % h = S1.card := Nat.mod_eq_of_lt (by omega)
    have hS1_eq : S1.card = h - 1 := by omega
    have hcard_split : S.card = S1.card + Smul.card := by
      rw [hSsplit, Multiset.card_add]
    have hSmul0 : Smul = 0 := Multiset.card_eq_zero.1 (by omega)
    rw [hSmul0, Multiset.sum_zero, add_zero] at hm_eq
    dsimp [m] at hm_eq
    nlinarith
  constructor
  · apply le_antisymm
    · exact iInf₂_le h hOrder_h
    · refine le_iInf₂ fun k hk ↦ ?_
      by_contra hlt
      have hklt : k < h := by
        have : (k : ℕ∞) < (h : ℕ∞) := lt_of_not_ge hlt
        exact_mod_cast this
      exact hNotOrder_lt k hklt hk
  · rintro ⟨t, ht⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    let m : ℕ := h * (N + 1) + 2
    have hmN : N ≤ m := by dsimp [m]; nlinarith
    obtain ⟨S, hSA, _, hSsum⟩ := hN m hmN
    -- Every element of `S \ {1}` is divisible by `h`, and `1` appears at most once in `S`.
    have hmul_dvd : h ∣ ∑ x ∈ S.erase 1, x := by
      refine Finset.dvd_sum fun x hx ↦ ?_
      have hxS := Finset.mem_of_mem_erase hx
      have hxne := Finset.ne_of_mem_erase hx
      rcases hSA x hxS with rfl | ⟨_, hdvd⟩
      · exact absurd rfl hxne
      · exact hdvd
    have hm_mod : m % h = 2 := by
      dsimp [m]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    by_cases h1S : 1 ∈ S
    · have hsum_split : (∑ x ∈ S.erase 1, x) + 1 = m := by
        rw [Finset.sum_erase_add _ _ h1S, hSsum]
      obtain ⟨q, hq⟩ := hmul_dvd
      have hmod1 : m % h = 1 := by
        rw [← hsum_split, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsum_eq : ∑ x ∈ S.erase 1, x = m := by
        rw [Finset.erase_eq_of_notMem h1S, hSsum]
      obtain ⟨q, hq⟩ := hmul_dvd
      have hmod0 : m % h = 0 := by
        rw [← hsum_eq, hq, Nat.mul_mod_right]
      omega

end Erdos338
