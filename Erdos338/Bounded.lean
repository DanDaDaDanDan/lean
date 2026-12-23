import Erdos338.Main
import Erdos338.UniformBound

/-!
# Erdős Problem #338, second and third questions

* `erdos_338_bounded`: the restricted order, when it exists, is bounded by a function of the order.
* `erdos_338_eq_order_iff`: a basis of order `h ≥ 2` has restricted order `h` if and only if all but
  finitely many of the integers `a + a + s`, with `a ∈ A` and `s` a sum of at most `h - 2` elements
  of `A`, are sums of at most `h` distinct elements of `A`.
* `erdos_338_eq_order_two_iff`: for `h = 2` this says that for all but finitely many `a ∈ A`, either
  `2 * a ∈ A` or `a` is the midpoint of two distinct elements of `A`.
* `erdos_338_eq_order_one`: a basis of order `1` always has restricted order `1`.
-/

namespace Erdos338

open Filter
open scoped BigOperators

/-! ### The second question -/

/-- **Second question of Erdős Problem #338.** There is a function `f` such that every basis `A`
of order at most `h` which has a finite restricted order has restricted order at most `f h`. -/
theorem erdos_338_bounded :
    ∃ f : ℕ → ℕ, ∀ (h : ℕ) (A : Set ℕ), HasOrder A h → (∃ t, HasRestrictedOrder A t) →
      HasRestrictedOrder A (f h) := by
  have key : ∀ h : ℕ, ∃ T : ℕ, ∀ A : Set ℕ, HasOrder A h → (∃ t, HasRestrictedOrder A t) →
      HasRestrictedOrder A T := by
    intro h
    have hmono : ∀ A : Set ℕ, HasOrder A h → HasOrder A (max h 1) := fun A hA ↦ by
      filter_upwards [hA] with m ⟨S, h1, h2, h3⟩
      exact ⟨S, h1, h2.trans (le_max_left _ _), h3⟩
    obtain ⟨c, hc, hcA⟩ := hhp_lowerDens_uniform (max h 1)
    obtain ⟨H, hH⟩ := uniformlyLocallyComplete_of_order (max h 1)
    obtain ⟨K, _, hK⟩ := lemma4_uniform (le_max_right h 1) hc H
    refine ⟨K + H, fun A hA hR ↦ ?_⟩
    have hlc : IsLocallyComplete A := (erdos_338_local_to_global ⟨h, hA⟩).1 hR
    obtain ⟨g, N₀, a, hg, _, hag, hAP⟩ := hK A (hcA A (hmono A hA))
    exact hasRestrictedOrder_of_ap hg hag (hH A (hmono A hA) hlc g hg) hAP
  choose f hf using key
  exact ⟨f, hf⟩

/-- The second question in terms of the invariants `basisOrder` and `restrictedOrder`. -/
theorem erdos_338_restrictedOrder_le :
    ∃ f : ℕ → ℕ, ∀ (h : ℕ) (A : Set ℕ), basisOrder A = h → restrictedOrder A ≠ ⊤ →
      restrictedOrder A ≤ f h := by
  obtain ⟨f, hf⟩ := erdos_338_bounded
  refine ⟨f, fun h A hA hR ↦ iInf₂_le _ (hf h A ?_ ?_)⟩
  · by_contra hno
    have hlt : ((h : ℕ∞)) < h + 1 := by exact_mod_cast Nat.lt_succ_self h
    refine absurd hA (ne_of_gt (hlt.trans_le (le_iInf₂ fun k hk ↦ ?_)))
    have : h < k := by
      by_contra hle
      refine hno ?_
      filter_upwards [hk] with m ⟨S, h1, h2, h3⟩
      exact ⟨S, h1, by omega, h3⟩
    exact_mod_cast this
  · by_contra hno
    push Not at hno
    exact hR (by simp [restrictedOrder, hno])

/-! ### The third question -/

/-- A finite value of `basisOrder` is attained. -/
private lemma hasOrder_of_basisOrder_eq {A : Set ℕ} {h : ℕ} (hA : basisOrder A = h) :
    HasOrder A h := by
  by_contra hno
  have hlt : ((h : ℕ∞)) < h + 1 := by exact_mod_cast Nat.lt_succ_self h
  refine absurd hA (ne_of_gt (hlt.trans_le (le_iInf₂ fun k hk ↦ ?_)))
  have : h < k := by
    by_contra hle
    refine hno ?_
    filter_upwards [hk] with m ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, by omega, h3⟩
  exact_mod_cast this

/-- The order never exceeds the restricted order. -/
theorem basisOrder_le_restrictedOrder (A : Set ℕ) : basisOrder A ≤ restrictedOrder A := by
  refine le_iInf₂ fun t ht ↦ iInf₂_le t ?_
  filter_upwards [ht] with m ⟨S, h1, h2, h3⟩
  exact ⟨S.val, h1, h2, by rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at h3⟩

/-- The two orders agree exactly when `h` distinct summands suffice. -/
private lemma restrictedOrder_eq_iff_hasRestrictedOrder {A : Set ℕ} {h : ℕ}
    (hA : basisOrder A = h) : restrictedOrder A = h ↔ HasRestrictedOrder A h := by
  constructor
  · intro hR
    by_contra hno
    have hlt : ((h : ℕ∞)) < h + 1 := by exact_mod_cast Nat.lt_succ_self h
    refine absurd hR (ne_of_gt (hlt.trans_le (le_iInf₂ fun k hk ↦ ?_)))
    have : h < k := by
      by_contra hle
      refine hno ?_
      filter_upwards [hk] with m ⟨S, h1, h2, h3⟩
      exact ⟨S, h1, by omega, h3⟩
    exact_mod_cast this
  · exact fun hR ↦ le_antisymm (iInf₂_le h hR) (hA ▸ basisOrder_le_restrictedOrder A)

/-- **Third question of Erdős Problem #338, exchange criterion.** A basis of order `h ≥ 2` has
restricted order `h` if and only if all but finitely many integers `a + a + s`, where `a ∈ A` and
`s` is a sum of at most `h - 2` elements of `A`, are sums of at most `h` distinct elements. -/
theorem erdos_338_eq_order_iff {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h) (hA : basisOrder A = h) :
    restrictedOrder A = basisOrder A ↔
      ∀ᶠ n in atTop, (∃ a ∈ A, ∃ s ∈ sumSetAtMost A (h - 2), a + a + s = n) →
        n ∈ restrictedSumSet A h := by
  classical
  rw [hA, restrictedOrder_eq_iff_hasRestrictedOrder hA]
  constructor
  · intro hR
    filter_upwards [hR] with n hn _
    exact hn
  · intro hex
    filter_upwards [hex, hasOrder_of_basisOrder_eq hA] with n hn ⟨S, hSA, hSc, hSs⟩
    by_cases hnd : S.Nodup
    · exact ⟨⟨S, hnd⟩, hSA, hSc, by rwa [Finset.sum_eq_multiset_sum, Multiset.map_id']⟩
    · obtain ⟨a, ha⟩ : ∃ a, a ::ₘ a ::ₘ 0 ≤ S := by
        by_contra hno
        push Not at hno
        exact hnd (Multiset.nodup_iff_le.2 fun a ha ↦ hno a ha)
      obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.1 ha
      refine hn ⟨a, hSA a (by simp), T.sum, ⟨T, fun x hx ↦ hSA x (by simp [hx]), ?_, rfl⟩, ?_⟩
      · simp at hSc; omega
      · simpa [add_assoc] using hSs

/-- The exchange criterion for bases of order `2`: for all but finitely many `a ∈ A`, either
`2 * a ∈ A`, or `a` is the midpoint of two distinct elements of `A`. -/
theorem erdos_338_eq_order_two_iff {A : Set ℕ} (hA : basisOrder A = 2) :
    restrictedOrder A = basisOrder A ↔
      {a ∈ A | ¬ (2 * a ∈ A ∨ ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ b + c = 2 * a)}.Finite := by
  classical
  have hA' : basisOrder A = ((2 : ℕ) : ℕ∞) := by simpa using hA
  rw [erdos_338_eq_order_iff le_rfl hA']
  have hiff : ∀ a, 1 ≤ a → (2 * a ∈ restrictedSumSet A 2 ↔
      (2 * a ∈ A ∨ ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ b + c = 2 * a)) := by
    intro a ha
    constructor
    · rintro ⟨S, hSA, hSc, hSs⟩
      have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases this with h | h | h
      · rw [Finset.card_eq_zero.1 h] at hSs; simp at hSs; omega
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
        left; rw [← hSs]; simpa using hSA x (by simp)
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
        exact Or.inr ⟨x, hSA x (by simp), y, hSA y (by simp), hxy, by
          rw [← hSs, Finset.sum_pair hxy]⟩
    · rintro (h | ⟨b, hb, c, hc, hbc, hs⟩)
      · exact ⟨{2 * a}, by simpa using h, by simp, by simp⟩
      · exact ⟨{b, c}, by simp [hb, hc], Finset.card_le_two, by rw [Finset.sum_pair hbc, hs]⟩
  constructor
  · intro hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine (Finset.range (N + 1)).finite_toSet.subset ?_
    rintro a ⟨haA, hno⟩
    by_contra hge
    have hge' : N + 1 ≤ a := by simpa using hge
    refine hno ((hiff a (by omega)).1 (hN (2 * a) (by omega) ⟨a, haA, 0, ⟨0, by simp⟩, by ring⟩))
  · intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    filter_upwards [eventually_ge_atTop (2 * B + 2)] with n hn
    rintro ⟨a, haA, s, ⟨S, _, hSc, rfl⟩, rfl⟩
    have hS0 : S = 0 := Multiset.card_eq_zero.1 (by omega)
    subst hS0
    simp only [Multiset.sum_zero, add_zero] at hn ⊢
    rw [← two_mul]
    refine (hiff a (by omega)).2 ?_
    by_contra hno
    have := hB ⟨haA, hno⟩
    omega

/-- A basis of order `1` has restricted order `1`. -/
theorem erdos_338_eq_order_one {A : Set ℕ} (hA : basisOrder A = 1) :
    restrictedOrder A = basisOrder A := by
  have hA' : basisOrder A = ((1 : ℕ) : ℕ∞) := by simpa using hA
  rw [hA', restrictedOrder_eq_iff_hasRestrictedOrder hA']
  filter_upwards [hasOrder_of_basisOrder_eq hA'] with n ⟨S, hSA, hSc, hSs⟩
  have hnd : S.Nodup := Multiset.nodup_iff_count_le_one.2 fun a ↦
    (Multiset.count_le_card a S).trans hSc
  exact ⟨⟨S, hnd⟩, hSA, hSc, by rwa [Finset.sum_eq_multiset_sum, Multiset.map_id']⟩

end Erdos338
