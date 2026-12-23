import Erdos338.Defs
import Erdos338.HHP
import Erdos338.UniformLocal
import Erdos338.DisjointRep

/-!
# The restricted order is bounded in terms of the order

This file answers the second question of Erdős Problem #338: if a basis `A` of order `h` has a
finite restricted order, then its restricted order is at most a number depending only on `h`.

The new ingredient is a uniform version of Theorem 3 of Chen–Yang–Zhao: there is `H = H(h)` such
that for every locally complete basis `A` of order `h` and *every* modulus `q`, each residue class
modulo `q` is a sum of at most `H` distinct elements of `A`. It is proved by descent on the number
`r` of summands. If `R_r(A)` has density at least `δ` modulo `q`, a double count shows that either

* `R_{r-1}(A)` already has density at least `δ'(δ, r)`, and we descend; or
* a set `D` of residues of density at least `δ² / 2` is represented robustly, that is, by at most
  `2r` distinct elements avoiding any prescribed set of `Q(δ, r)` elements. Boundedly many
  iterated sums of `D` fill a subgroup of bounded index, and the cosets of that subgroup are
  reached with boundedly many further elements of `A` by the pigeonhole principle.
-/

namespace Erdos338

open Filter
open scoped BigOperators Pointwise

section Growth

/-- Iterated products of a dense subset containing `1` of a finite commutative group fill a
subgroup after a number of steps depending only on the density. -/
private lemma exists_subgroup_subset_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (X : Finset G),
      1 ∈ X → δ * Fintype.card G ≤ X.card →
      ∃ H : Subgroup G, (∀ x ∈ X, x ∈ H) ∧ ∀ x ∈ H, x ∈ X ^ M := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / δ) (by norm_num : (1 : ℝ) < 3 / 2)
  refine ⟨2 ^ N, fun G _ _ _ X h1 hX ↦ ?_⟩
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hsmall : ∃ k < N, ((X ^ 2 ^ k * X ^ 2 ^ k).card : ℝ) < 3 / 2 * (X ^ 2 ^ k).card := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k ≤ N, (3 / 2 : ℝ) ^ k * (δ * Fintype.card G) ≤ (X ^ 2 ^ k).card := by
      intro k hk
      induction k with
      | zero => simpa using hX
      | succ k ih =>
        have h2 := hno k (by omega)
        rw [← pow_add, ← two_mul, ← pow_succ'] at h2
        have h3 := ih (by omega)
        rw [pow_succ]
        linarith
    have h2 := hgrow N le_rfl
    have h3 : ((X ^ 2 ^ N).card : ℝ) ≤ Fintype.card G := by
      exact_mod_cast Finset.card_le_univ _
    have h4 : 1 < (3 / 2 : ℝ) ^ N * δ := by rwa [div_lt_iff₀ hδ] at hN
    nlinarith
  obtain ⟨k, hkN, hk⟩ := hsmall
  set Y := X ^ 2 ^ k with hY
  have h1Y : 1 ∈ Y := Finset.one_mem_pow h1
  have hkQ : ((Y * Y).card : ℚ) < 3 / 2 * Y.card := by
    have : (((Y * Y).card : ℚ) : ℝ) < ((3 / 2 * Y.card : ℚ) : ℝ) := by push_cast; exact hk
    exact_mod_cast this
  obtain ⟨H, hHf, hHcard, hYH⟩ := Finset.doubling_lt_three_halves hkQ
  have hYsub : ∀ y ∈ Y, y ∈ H := by
    intro y hy
    have := (hYH 1 h1Y).1 (Finset.mem_coe.2 hy)
    simpa using this
  refine ⟨H, fun x hx ↦ hYsub x (Finset.subset_pow h1 (by positivity) hx), fun x hx ↦ ?_⟩
  have hYY : x ∈ Y * Y := by
    classical
    by_contra hnot
    let HF : Finset G := Finset.univ.filter (· ∈ H)
    have hHF : HF.card = Fintype.card H := by
      rw [← Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := H), Fintype.card_subtype]
    have hdisj : Disjoint Y (Y.image fun y ↦ x * y⁻¹) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      exact hnot (Finset.mem_mul.2 ⟨_, ha, y, hy, by simp⟩)
    have hsub : Y ∪ (Y.image fun y ↦ x * y⁻¹) ⊆ HF := by
      intro a ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 ha with h | h
      · exact hYsub a h
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        exact H.mul_mem hx (H.inv_mem (hYsub y hy))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
      (fun a b hab ↦ by simpa using hab), hHF] at hc
    have hc' : ((Y.card : ℚ) + Y.card) ≤ Fintype.card H := by exact_mod_cast hc
    have hYpos : (0 : ℚ) < Y.card := by exact_mod_cast Finset.card_pos.2 ⟨1, h1Y⟩
    linarith
  rw [hY, ← pow_add, ← two_mul, ← pow_succ'] at hYY
  exact Finset.pow_subset_pow_right h1 (Nat.pow_le_pow_right (by omega) hkN) hYY

end Growth

section Residues

/-- Residues modulo `q` of sums of at most `r` distinct elements of `A`. -/
private noncomputable def resSum (A : Set ℕ) (r q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter fun z ↦ ∃ F : Finset ℕ, (∀ a ∈ F, a ∈ A) ∧ F.card ≤ r ∧
    ((∑ a ∈ F, a : ℕ) : ZMod q) = z

/-- Residues modulo `q` which, for every set `E` of at most `Q` integers, are sums of at most `s`
distinct elements of `A` outside `E`. -/
private noncomputable def robustRes (A : Set ℕ) (s Q q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact Finset.univ.filter fun z ↦ ∀ E : Finset ℕ, E.card ≤ Q → ∃ F : Finset ℕ,
    (∀ a ∈ F, a ∈ A) ∧ Disjoint F E ∧ F.card ≤ s ∧ ((∑ a ∈ F, a : ℕ) : ZMod q) = z

private lemma mem_resSum {A : Set ℕ} {r q : ℕ} [NeZero q] {z : ZMod q} :
    z ∈ resSum A r q ↔ ∃ F : Finset ℕ, (∀ a ∈ F, a ∈ A) ∧ F.card ≤ r ∧
      ((∑ a ∈ F, a : ℕ) : ZMod q) = z := by
  simp [resSum]

private lemma mem_robustRes {A : Set ℕ} {s Q q : ℕ} [NeZero q] {z : ZMod q} :
    z ∈ robustRes A s Q q ↔ ∀ E : Finset ℕ, E.card ≤ Q → ∃ F : Finset ℕ,
      (∀ a ∈ F, a ∈ A) ∧ Disjoint F E ∧ F.card ≤ s ∧
        ((∑ a ∈ F, a : ℕ) : ZMod q) = z := by
  simp [robustRes]

private lemma resSum_mono {A : Set ℕ} {r s q : ℕ} [NeZero q] (h : r ≤ s) :
    resSum A r q ⊆ resSum A s q := by
  intro z hz
  obtain ⟨F, h1, h2, h3⟩ := mem_resSum.1 hz
  exact mem_resSum.2 ⟨F, h1, h2.trans h, h3⟩

/-- Removing one summand from a restricted sum. -/
private lemma sub_mem_resSum {A : Set ℕ} {r q : ℕ} [NeZero q] {F : Finset ℕ} {a : ℕ}
    (hFA : ∀ b ∈ F, b ∈ A) (hF : F.card ≤ r + 1) (ha : a ∈ F) :
    ((∑ b ∈ F, b : ℕ) : ZMod q) - a ∈ resSum A r q := by
  refine mem_resSum.2 ⟨F.erase a, fun b hb ↦ hFA b (Finset.mem_of_mem_erase hb), ?_, ?_⟩
  · rw [Finset.card_erase_of_mem ha]; omega
  · rw [← Finset.sum_erase_add F _ ha]; push_cast; ring

/-- The double count behind the descent: compare Lemma 3 of Chen–Yang–Zhao. -/
private lemma resSum_counting (A : Set ℕ) (r Q q : ℕ) [NeZero q] :
    (resSum A (r + 1) q).card ^ 2 ≤
      (resSum A (r + 1) q).card * ((r + 1) * (resSum A r q).card) +
      (resSum A (r + 1) q).card * (robustRes A (2 * (r + 1)) Q q).card +
      q * (2 * (Q * (resSum A r q).card)) := by
  classical
  set X := resSum A (r + 1) q
  set e := resSum A r q
  set D := robustRes A (2 * (r + 1)) Q q
  have hF : ∀ x : ZMod q, ∃ F : Finset ℕ, x ∈ X → (∀ a ∈ F, a ∈ A) ∧ F.card ≤ r + 1 ∧
      ((∑ a ∈ F, a : ℕ) : ZMod q) = x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨F, hF⟩ := mem_resSum.1 hx
      exact ⟨F, fun _ ↦ hF⟩
    · exact ⟨∅, fun h ↦ absurd h hx⟩
  choose F hF using hF
  have hE : ∀ z : ZMod q, ∃ E : Finset ℕ, E.card ≤ Q ∧ (z ∉ D → ∀ G : Finset ℕ,
      (∀ a ∈ G, a ∈ A) → G.card ≤ 2 * (r + 1) → ((∑ a ∈ G, a : ℕ) : ZMod q) = z →
      ¬ Disjoint G E) := by
    intro z
    by_cases hz : z ∈ D
    · exact ⟨∅, by simp, fun h ↦ absurd hz h⟩
    · have := mt mem_robustRes.2 hz
      push Not at this
      obtain ⟨E, hE, hG⟩ := this
      exact ⟨E, hE, fun _ G h1 h2 h3 h4 ↦ hG G h1 h4 h2 h3⟩
  choose E hEcard hE using hE
  -- translates of `e` by the elements of a finite set
  let T (S : Finset ℕ) : Finset (ZMod q) := S.biUnion fun a ↦ e.image fun t ↦ t + a
  have hT : ∀ S, (T S).card ≤ S.card * e.card := fun S ↦
    Finset.card_biUnion_le_card_mul _ _ _ fun a _ ↦ Finset.card_image_le
  have hmemT : ∀ x ∈ X, ∀ S : Finset ℕ, ¬ Disjoint (F x) S → x ∈ T S := by
    intro x hx S hS
    obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.1 hS
    refine Finset.mem_biUnion.2 ⟨a, ha2, Finset.mem_image.2 ⟨x - a, ?_, by ring⟩⟩
    have := sub_mem_resSum (q := q) (hF x hx).1 (hF x hx).2.1 ha1
    rwa [(hF x hx).2.2] at this
  let B1 : Finset (ZMod q × ZMod q) := X.biUnion fun x ↦ (T (F x)).image fun y ↦ (x, y)
  let B2 : Finset (ZMod q × ZMod q) := X.biUnion fun x ↦ D.image fun z ↦ (x, z - x)
  let B3 : Finset (ZMod q × ZMod q) := Finset.univ.biUnion fun z ↦
    (T (E z)).image (fun x ↦ (x, z - x)) ∪ (T (E z)).image (fun y ↦ (z - y, y))
  have hcov : X ×ˢ X ⊆ B1 ∪ B2 ∪ B3 := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    simp only at hx hy
    by_cases hd : Disjoint (F x) (F y)
    · by_cases hz : x + y ∈ D
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨x + y, hz, by simp⟩⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x + y, Finset.mem_univ _, ?_⟩)
        have hnd := hE (x + y) hz (F x ∪ F y)
          (fun a ha ↦ (Finset.mem_union.1 ha).elim ((hF x hx).1 a) ((hF y hy).1 a))
          ((Finset.card_union_le _ _).trans (by have := (hF x hx).2.1; have := (hF y hy).2.1; omega))
          (by rw [Finset.sum_union hd, Nat.cast_add, (hF x hx).2.2, (hF y hy).2.2])
        rw [Finset.disjoint_union_left, not_and_or] at hnd
        rcases hnd with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hmemT x hx _ h, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hmemT y hy _ h, by simp⟩)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2
        ⟨y, hmemT y hy _ (fun h ↦ hd h.symm), rfl⟩⟩
  have h1 : B1.card ≤ X.card * ((r + 1) * e.card) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun x hx ↦ Finset.card_image_le.trans
      ((hT _).trans (Nat.mul_le_mul_right _ (hF x hx).2.1))
  have h2 : B2.card ≤ X.card * D.card :=
    Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ Finset.card_image_le
  have h3 : B3.card ≤ q * (2 * (Q * e.card)) := by
    have := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (ZMod q))
      (fun z ↦ (T (E z)).image (fun x ↦ (x, z - x)) ∪ (T (E z)).image (fun y ↦ (z - y, y)))
      (2 * (Q * e.card)) (fun z _ ↦ by
        have hz : (T (E z)).card ≤ Q * e.card := (hT _).trans (Nat.mul_le_mul_right _ (hEcard z))
        refine (Finset.card_union_le _ _).trans ?_
        have a1 := (Finset.card_image_le (s := T (E z)) (f := fun x ↦ (x, z - x))).trans hz
        have a2 := (Finset.card_image_le (s := T (E z)) (f := fun y ↦ (z - y, y))).trans hz
        omega)
    simpa [ZMod.card] using this
  calc X.card ^ 2 = (X ×ˢ X).card := by rw [Finset.card_product, sq]
    _ ≤ (B1 ∪ B2 ∪ B3).card := Finset.card_le_card hcov
    _ ≤ B1.card + B2.card + B3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := by omega

/-- Sums of `m` robust residues are represented robustly. -/
private lemma exists_rep_of_mem_pow {A : Set ℕ} {s Q q : ℕ} [NeZero q] (m : ℕ) :
    ∀ x ∈ ((robustRes A s Q q).map Multiplicative.ofAdd.toEmbedding) ^ m,
      ∀ E : Finset ℕ, E.card + s * m ≤ Q → ∃ F : Finset ℕ, (∀ a ∈ F, a ∈ A) ∧
        Disjoint F E ∧ F.card ≤ s * m ∧
        ((∑ a ∈ F, a : ℕ) : ZMod q) = Multiplicative.toAdd x := by
  classical
  induction m with
  | zero =>
    intro x hx E _
    rw [pow_zero, Finset.mem_one] at hx
    subst hx
    exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    intro x hx E hE
    rw [pow_succ, Finset.mem_mul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [mul_add, mul_one] at hE
    obtain ⟨F, hFA, hFE, hFc, hFs⟩ := ih y hy E (by omega)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨G, hGA, hGE, hGc, hGs⟩ := mem_robustRes.1 hz' (E ∪ F)
      ((Finset.card_union_le _ _).trans (by omega))
    rw [Finset.disjoint_union_right] at hGE
    refine ⟨F ∪ G, fun a ha ↦ (Finset.mem_union.1 ha).elim (hFA a) (hGA a),
      Finset.disjoint_union_left.2 ⟨hFE, hGE.1⟩,
      (Finset.card_union_le _ _).trans (by rw [mul_add, mul_one]; omega), ?_⟩
    rw [Finset.sum_union hGE.2.symm, Nat.cast_add, hFs, hGs]
    simp

/-- Local completeness reaches every class modulo `g` with at most `g` distinct elements. -/
private lemma exists_small_rep {A : Set ℕ} (hA : IsLocallyComplete A) {g : ℕ} (hg : 1 ≤ g)
    (v : ℕ) : ∃ E : Finset ℕ, (∀ a ∈ E, a ∈ A) ∧ E.card ≤ g ∧
      ((∑ a ∈ E, a : ℕ) : ZMod g) = v := by
  obtain ⟨n, hn, hmod⟩ := hA g hg (v % g) (Nat.mod_lt _ hg)
  obtain ⟨E, h1, h2, h3⟩ := exists_finset_card_lt_of_subsetSums_mod hg ⟨n, hn, hmod⟩
  exact ⟨E, h1, by omega, (ZMod.natCast_eq_natCast_iff _ _ g).2 h3⟩

/-- **Uniform local completeness.** If at most `r` distinct elements of a locally complete set
reach a proportion `δ` of the residues modulo `q`, then `H` distinct elements reach all of them,
where `H` depends only on `r` and `δ`. -/
private lemma exists_uniform_resSum (r : ℕ) : ∀ δ : ℝ, 0 < δ → ∃ H : ℕ, ∀ (A : Set ℕ) (q : ℕ)
    [NeZero q], IsLocallyComplete A → δ * q ≤ (resSum A r q).card →
      ∀ w : ZMod q, w ∈ resSum A H q := by
  classical
  induction r with
  | zero =>
    intro δ hδ
    refine ⟨⌈1 / δ⌉₊, fun A q _ hA hd w ↦ ?_⟩
    have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
    have hc : (resSum A 0 q).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
      obtain ⟨F, _, hF, rfl⟩ := mem_resSum.1 hx
      obtain ⟨G, _, hG, rfl⟩ := mem_resSum.1 hy
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), Finset.card_eq_zero.1 (Nat.le_zero.1 hG)]
    have hqb : q ≤ ⌈1 / δ⌉₊ := by
      have h1 : (q : ℝ) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ]
        have : ((resSum A 0 q).card : ℝ) ≤ 1 := by exact_mod_cast hc
        linarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    obtain ⟨E, h1, h2, h3⟩ := exists_small_rep hA hq w.val
    exact mem_resSum.2 ⟨E, h1, h2.trans hqb, by rw [h3]; simp⟩
  | succ r ih =>
    intro δ hδ
    have hδ2 : 0 < δ ^ 2 / 2 := by positivity
    obtain ⟨M, hM⟩ := exists_subgroup_subset_pow hδ2
    let g₀ : ℕ := ⌈1 / (δ ^ 2 / 2)⌉₊
    let Q : ℕ := g₀ + 2 * (r + 1) * M
    let δ₁ : ℝ := δ ^ 2 / (2 * ((r + 1 : ℝ) + 2 * Q))
    have hδ₁ : 0 < δ₁ := by positivity
    obtain ⟨H₁, hH₁⟩ := ih δ₁ hδ₁
    refine ⟨max H₁ (g₀ + 2 * (r + 1) * M), fun A q _ hA hd w ↦ ?_⟩
    have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    by_cases he : δ₁ * q ≤ (resSum A r q).card
    · exact resSum_mono (le_max_left _ _) (hH₁ A q hA he w)
    push Not at he
    refine resSum_mono (le_max_right _ _) ?_
    -- the robust residues are dense
    have hD : δ ^ 2 / 2 * q ≤ ((robustRes A (2 * (r + 1)) Q q).card : ℝ) := by
      have hcount := resSum_counting A r Q q
      set X := (resSum A (r + 1) q).card
      set e := (resSum A r q).card
      set d := (robustRes A (2 * (r + 1)) Q q).card
      have hcR : (X : ℝ) ^ 2 ≤ X * ((r + 1) * e) + X * d + q * (2 * (Q * e)) := by
        exact_mod_cast hcount
      have hXq : (X : ℝ) ≤ q := by
        have : X ≤ q := by simpa [ZMod.card] using Finset.card_le_univ (resSum A (r + 1) q)
        exact_mod_cast this
      have h1 : (δ * q) ^ 2 ≤ (X : ℝ) ^ 2 := by gcongr
      have h2 : (X : ℝ) * ((r + 1) * e) ≤ q * ((r + 1) * e) := by gcongr
      have h3 : (X : ℝ) * d ≤ q * d := by gcongr
      have h4 : (δ * q) ^ 2 ≤ q * (((r + 1 : ℝ) + 2 * Q) * e + d) := by nlinarith
      have h5 : δ ^ 2 * q ≤ ((r + 1 : ℝ) + 2 * Q) * e + d := by
        have : (q : ℝ) * (δ ^ 2 * q) ≤ q * (((r + 1 : ℝ) + 2 * Q) * e + d) := by
          nlinarith
        exact le_of_mul_le_mul_left this hqR
      have h6 : ((r + 1 : ℝ) + 2 * Q) * e ≤ δ ^ 2 / 2 * q := by
        have hpos : (0 : ℝ) < (r + 1 : ℝ) + 2 * Q := by positivity
        calc ((r + 1 : ℝ) + 2 * Q) * e ≤ ((r + 1 : ℝ) + 2 * Q) * (δ₁ * q) := by gcongr
          _ = δ ^ 2 / 2 * q := by simp only [δ₁]; field_simp
      linarith
    let Y : Finset (Multiplicative (ZMod q)) :=
      (robustRes A (2 * (r + 1)) Q q).map Multiplicative.ofAdd.toEmbedding
    have hcardG : Fintype.card (Multiplicative (ZMod q)) = q := by
      rw [Fintype.card_multiplicative, ZMod.card]
    obtain ⟨K, hYK, hKpow⟩ := hM (Multiplicative (ZMod q)) Y
      (Finset.mem_map.2 ⟨0, mem_robustRes.2 fun E _ ↦ ⟨∅, by simp⟩, rfl⟩)
      (by rw [hcardG, Finset.card_map]; exact hD)
    -- the subgroup has bounded index
    have hKidx : K.index ≤ g₀ := by
      have h1 : K.index * Nat.card K = q := by
        rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card, hcardG]
      have h2 : Y.card ≤ Nat.card K := by
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_le_card_of_injective (fun y : Y ↦ (⟨y.1, hYK _ y.2⟩ : K))
          (fun a b hab ↦ Subtype.ext (congrArg (fun z : K ↦ z.1) hab))
      have h3 : δ ^ 2 / 2 * q ≤ (Nat.card K : ℝ) := by
        refine hD.trans ?_
        rw [Finset.card_map] at h2
        exact_mod_cast h2
      have h4 : (K.index : ℝ) * Nat.card K = q := by exact_mod_cast h1
      have h5 : (K.index : ℝ) ≤ 1 / (δ ^ 2 / 2) := by
        rw [le_div_iff₀ hδ2]
        have hi : (0 : ℝ) ≤ K.index := by positivity
        have h6 : (K.index : ℝ) * (δ ^ 2 / 2 * q) ≤ q := by
          calc (K.index : ℝ) * (δ ^ 2 / 2 * q) ≤ K.index * Nat.card K := by gcongr
            _ = q := h4
        nlinarith
      exact_mod_cast h5.trans (Nat.le_ceil _)
    have hKpos : 1 ≤ K.index := Nat.one_le_iff_ne_zero.2 Subgroup.index_ne_zero_of_finite
    obtain ⟨E, hEA, hEc, hEs⟩ := exists_small_rep hA hKpos w.val
    -- `w - ∑ E` is a multiple of the index, hence lies in the subgroup
    have hmem : Multiplicative.ofAdd (w - ((∑ a ∈ E, a : ℕ) : ZMod q)) ∈ K := by
      have h1 : ((w.val : ℤ) : ZMod K.index) = ((∑ a ∈ E, a : ℕ) : ℤ) := by
        rw [Int.cast_natCast, Int.cast_natCast, hEs]
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
      have h2 : w - ((∑ a ∈ E, a : ℕ) : ZMod q) = K.index • (c : ZMod q) := by
        have := congrArg (Int.cast : ℤ → ZMod q) hc
        push_cast at this
        rw [ZMod.natCast_zmod_val] at this
        rw [nsmul_eq_mul, ← this]
        push_cast
        ring
      rw [h2, ofAdd_nsmul]
      exact K.pow_index_mem _
    obtain ⟨F, hFA, hFE, hFc, hFs⟩ := exists_rep_of_mem_pow M _ (hKpow _ hmem) E
      (by simp only [Q]; omega)
    refine mem_resSum.2 ⟨E ∪ F, fun a ha ↦ (Finset.mem_union.1 ha).elim (hEA a) (hFA a),
      (Finset.card_union_le _ _).trans (by omega), ?_⟩
    rw [Finset.sum_union hFE.symm, Nat.cast_add, hFs]
    simp

/-- A lower density bound for `R_h(A)` passes to its residues modulo every `q`. -/
private lemma le_card_resSum_of_le_lowerDens {A : Set ℕ} {h q : ℕ} [NeZero q] {c : ℝ}
    (hc : c ≤ lowerDens (restrictedSumSet A h)) : c * q ≤ (resSum A h q).card := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  by_contra hlt
  push Not at hlt
  have hlt' : ((resSum A h q).card : ℝ) / q < lowerDens (restrictedSumSet A h) :=
    ((div_lt_iff₀ hqR).2 hlt).trans_le hc
  have hbdd : IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ (countPos (restrictedSumSet A h) N : ℝ) / (N : ℝ)) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun N ↦ by positivity)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlt' hbdd)
  have hk := hN (q * (N + 1)) (by nlinarith)
  have hcount : countPos (restrictedSumSet A h) (q * (N + 1)) ≤ (resSum A h q).card * (N + 1) := by
    unfold countPos
    rw [← Finset.card_range (N + 1), ← Finset.card_product, Finset.card_range]
    refine Finset.card_le_card_of_injOn (fun n ↦ ((n : ZMod q), (n - 1) / q)) ?_ ?_
    · intro n hn
      obtain ⟨h1, F, hF1, hF2, hF3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hn)
      have h2 := Finset.mem_Icc.1 h1
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_resSum.2 ⟨F, hF1, hF2, by rw [hF3]⟩, ?_⟩)
      exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hq).2 (by rw [mul_comm]; omega))
    · intro m hm n hn hmn
      have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).1).1
      have h2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).1).1
      obtain ⟨h3, h4⟩ := Prod.mk.inj hmn
      have h5 : m - 1 ≡ n - 1 [MOD q] := by
        have := (ZMod.natCast_eq_natCast_iff m n q).1 h3
        refine Nat.ModEq.add_right_cancel' 1 ?_
        rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
      have h6 := Nat.div_add_mod (m - 1) q
      have h7 := Nat.div_add_mod (n - 1) q
      rw [h4, h5] at h6
      omega
  rw [div_lt_div_iff₀ hqR (by positivity)] at hk
  have hcR : (countPos (restrictedSumSet A h) (q * (N + 1)) : ℝ) ≤
      (resSum A h q).card * ((N : ℝ) + 1) := by exact_mod_cast hcount
  push_cast at hk
  nlinarith

end Residues

/-- **Uniform Theorem 3.** There is `H = H(h)` such that every locally complete basis of order `h`
represents every residue class to every modulus with at most `H` distinct elements. -/
theorem uniformlyLocallyComplete_of_order (h : ℕ) :
    ∃ H : ℕ, ∀ A : Set ℕ, HasOrder A h → IsLocallyComplete A →
      ∀ q : ℕ, 1 ≤ q → ∀ r : ℕ, r < q → ∃ n ∈ restrictedSumSet A H, n % q = r := by
  obtain ⟨c, hc, hcA⟩ := hhp_lowerDens_uniform h
  obtain ⟨H, hH⟩ := exists_uniform_resSum h c hc
  refine ⟨H, fun A hA hlc q hq r hr ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  obtain ⟨F, h1, h2, h3⟩ := mem_resSum.1
    (hH A q hlc (le_card_resSum_of_le_lowerDens (hcA A hA)) (r : ZMod q))
  refine ⟨_, ⟨F, h1, h2, rfl⟩, ?_⟩
  have := (ZMod.natCast_eq_natCast_iff _ _ q).1 h3
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at this

end Erdos338
