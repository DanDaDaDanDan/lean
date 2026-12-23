import Erdos338.Defs
import Erdos338.Kneser

/-!
# Lemmas 3 & 4 of Chen–Yang–Zhao (`arXiv:2611.33191`): Disjoint Restricted Representations

Proves:
- **Lemma 3** (`disjointRep_counting`): finite double-counting relating `|R_r(A) ∩ [1, N]|`,
  `|R_{r-1}(A) ∩ [0, N]|`, and the set `D_{r, Q}` of integers with `Q` pairwise disjoint
  restricted representations of size `≤ 2r`.
- **Lemma 4** (`exists_ap_in_restrictedSumSet_sdiff`): if `lowerDens (R_h(A)) > 0`, then for
  every `b ≥ 0`, there exist `K, g, N₀ ≥ 1` and `a < g` independent of `F` such that for
  every finite `F ⊆ A` with `|F| ≤ b`, `[N₀, ∞) ∩ (a + gℤ) ⊆ R_K(A \ F)`.
-/

namespace Erdos338

open Filter
open scoped BigOperators

/-- `HasDisjointReps A r n Q` means there exist `Q` pairwise disjoint nonempty finite subsets
`G_0, ..., G_{Q-1} ⊆ A` each of cardinality `≤ 2 * r` and summing to `n`. -/
def HasDisjointReps (A : Set ℕ) (r n Q : ℕ) : Prop :=
  ∃ G : Fin Q → Finset ℕ,
    (∀ i, (G i).Nonempty) ∧
    (∀ i, ∀ a ∈ G i, a ∈ A) ∧
    (∀ i, (G i).card ≤ 2 * r) ∧
    (∀ i, ∑ a ∈ G i, a = n) ∧
    (∀ i j, i ≠ j → Disjoint (G i) (G j))

/-- The set `D_{r, Q}(A) = {n ≥ 1 | ρ_{2r}(n; A) ≥ Q}`. -/
def Dset (A : Set ℕ) (r Q : ℕ) : Set ℕ :=
  {n | 1 ≤ n ∧ HasDisjointReps A r n Q}

section Lemma3

/-- **Lemma 3 of Chen–Yang–Zhao**: elementary double counting on `X = R_r(A) ∩ [1, N]`. -/
lemma lemma3_counting (A : Set ℕ) (r Q N : ℕ) (hr : 1 ≤ r) (hQ : 1 ≤ Q) :
    let M : ℕ := countPos (restrictedSumSet A r) N
    let e : ℕ := countZero (restrictedSumSet A (r - 1)) N
    M ^ 2 ≤ M * r * e + M * countPos (Dset A r Q) (2 * N) +
      4 * r * (Q - 1) * e * (2 * N) := by
  classical
  intro M e
  let X : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ restrictedSumSet A r)
  have hM : M = X.card := rfl
  have he : e = ((Finset.range (N + 1)).filter (· ∈ restrictedSumSet A (r - 1))).card := rfl
  have hD : countPos (Dset A r Q) (2 * N) = ((Finset.Icc 1 (2 * N)).filter (· ∈ Dset A r Q)).card := rfl
  rw [hM, hD]
  -- For each `x ∈ X`, choose `F x ⊆ A` with `1 ≤ |F x| ≤ r` and `∑ F x = x`.
  have hFx_ex : ∀ x ∈ X, ∃ F : Finset ℕ, (∀ a ∈ F, a ∈ A) ∧ F.Nonempty ∧ F.card ≤ r ∧ ∑ a ∈ F, a = x := by
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1).1
    rcases (Finset.mem_filter.1 hx).2 with ⟨F, hFA, hFc, hFs⟩
    refine ⟨F, hFA, ?_, hFc, hFs⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hFs
    omega
  let F : ℕ → Finset ℕ := fun x ↦ if hx : x ∈ X then Classical.choose (hFx_ex x hx) else ∅
  have hFA : ∀ x ∈ X, ∀ a ∈ F x, a ∈ A := fun x hx ↦ by
    simp only [F, dif_pos hx]; exact (Classical.choose_spec (hFx_ex x hx)).1
  have hFne : ∀ x ∈ X, (F x).Nonempty := fun x hx ↦ by
    simp only [F, dif_pos hx]; exact (Classical.choose_spec (hFx_ex x hx)).2.1
  have hFcard : ∀ x ∈ X, (F x).card ≤ r := fun x hx ↦ by
    simp only [F, dif_pos hx]; exact (Classical.choose_spec (hFx_ex x hx)).2.2.1
  have hFsum : ∀ x ∈ X, ∑ a ∈ F x, a = x := fun x hx ↦ by
    simp only [F, dif_pos hx]; exact (Classical.choose_spec (hFx_ex x hx)).2.2.2
  -- Equation (4): for every `a`, `|{y ∈ X : a ∈ F y}| ≤ e`.
  have heq4 : ∀ a : ℕ, (X.filter (fun y ↦ a ∈ F y)).card ≤ e := by
    intro a
    let Rprev := (Finset.range (N + 1)).filter (· ∈ restrictedSumSet A (r - 1))
    let f : ℕ → ℕ := fun y ↦ y - a
    have hmap : (X.filter (fun y ↦ a ∈ F y)).image f ⊆ Rprev := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
      have hyX : y ∈ X := (Finset.mem_filter.1 hy).1
      have haFy : a ∈ F y := (Finset.mem_filter.1 hy).2
      have hay_le : a ≤ y := by
        rw [← hFsum y hyX]
        exact Finset.single_le_sum (f := fun u : ℕ ↦ u) (fun _ _ ↦ Nat.zero_le _) haFy
      have hy_leN : y ≤ N := (Finset.mem_Icc.1 (Finset.mem_filter.1 hyX).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by dsimp [f]; omega), ?_⟩
      refine ⟨(F y).erase a, fun u hu ↦ hFA y hyX u (Finset.mem_of_mem_erase hu), ?_, ?_⟩
      · have h1 := hFcard y hyX
        rw [Finset.card_erase_of_mem haFy]; omega
      · have hsum_er := Finset.sum_erase_add (F y) (fun u ↦ u) haFy
        rw [hFsum y hyX] at hsum_er
        dsimp [f]; omega
    have hinj : Set.InjOn f (X.filter (fun y ↦ a ∈ F y) : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁X := (Finset.mem_filter.1 hy₁).1
      have hy₂X := (Finset.mem_filter.1 hy₂).1
      have hle₁ : a ≤ y₁ := by
        rw [← hFsum y₁ hy₁X]
        exact Finset.single_le_sum (f := fun u : ℕ ↦ u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.1 hy₁).2
      have hle₂ : a ≤ y₂ := by
        rw [← hFsum y₂ hy₂X]
        exact Finset.single_le_sum (f := fun u : ℕ ↦ u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.1 hy₂).2
      dsimp [f] at hEq; omega
    calc (X.filter (fun y ↦ a ∈ F y)).card
        = ((X.filter (fun y ↦ a ∈ F y)).image f).card := (Finset.card_image_iff.2 hinj).symm
      _ ≤ Rprev.card := Finset.card_le_card hmap
      _ = e := he.symm
  -- Define `P = {(x, y) ∈ X × X | Disjoint (F x) (F y)}` and `p n`.
  let P : Finset (ℕ × ℕ) := (X ×ˢ X).filter (fun xy ↦ Disjoint (F xy.1) (F xy.2))
  let bad : Finset (ℕ × ℕ) := (X ×ˢ X).filter (fun xy ↦ ¬ Disjoint (F xy.1) (F xy.2))
  have hP_add_bad : P.card + bad.card = X.card ^ 2 := by
    have hun : P ∪ bad = X ×ˢ X := by
      ext xy; simp only [P, bad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint P bad := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_product, sq]
  have hbad_le : bad.card ≤ X.card * r * e := by
    have hsub : bad ⊆ X.biUnion fun x ↦ (F x).biUnion fun a ↦
        (X.filter (fun y ↦ a ∈ F y)).image (fun y ↦ (x, y)) := by
      intro xy hxy
      rcases Finset.mem_filter.1 hxy with ⟨hprod, hndisj⟩
      rcases Finset.mem_product.1 hprod with ⟨hx, hy⟩
      rw [Finset.not_disjoint_iff] at hndisj
      rcases hndisj with ⟨a, ha1, ha2⟩
      exact Finset.mem_biUnion.2 ⟨xy.1, hx, Finset.mem_biUnion.2 ⟨a, ha1,
        Finset.mem_image.2 ⟨xy.2, Finset.mem_filter.2 ⟨hy, ha2⟩, rfl⟩⟩⟩
    calc bad.card
        ≤ (X.biUnion fun x ↦ (F x).biUnion fun a ↦
            (X.filter (fun y ↦ a ∈ F y)).image (fun y ↦ (x, y))).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ X, ((F x).biUnion fun a ↦
            (X.filter (fun y ↦ a ∈ F y)).image (fun y ↦ (x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ X, ∑ a ∈ F x, ((X.filter (fun y ↦ a ∈ F y)).image (fun y ↦ (x, y))).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ x ∈ X, ∑ a ∈ F x, e :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun a _ ↦
            Finset.card_image_le.trans (heq4 a)
      _ ≤ ∑ _x ∈ X, r * e := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right e (hFcard x hx)
      _ = X.card * (r * e) := by rw [Finset.sum_const, smul_eq_mul]
      _ = X.card * r * e := by ring
  let p (n : ℕ) : ℕ := (P.filter (fun xy ↦ xy.1 + xy.2 = n)).card
  have hsum_p : ∑ n ∈ Finset.Icc 1 (2 * N), p n = P.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext xy
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, _, hxy, _⟩; exact hxy
      · intro hxy
        have hprod := (Finset.mem_filter.1 hxy).1
        rcases Finset.mem_product.1 hprod with ⟨hx, hy⟩
        have hxI := Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1
        have hyI := Finset.mem_Icc.1 (Finset.mem_filter.1 hy).1
        exact ⟨xy.1 + xy.2, ⟨by omega, by omega⟩, hxy, rfl⟩
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro xy h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  -- Bound `p n ≤ X.card` for all `n`.
  have hp_le_M : ∀ n, p n ≤ X.card := by
    intro n
    have hinj : Set.InjOn Prod.fst (P.filter (fun xy ↦ xy.1 + xy.2 = n) : Set (ℕ × ℕ)) := by
      intro a ha b hb hEq
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      ext
      · exact hEq
      · omega
    have hsub : (P.filter (fun xy ↦ xy.1 + xy.2 = n)).image Prod.fst ⊆ X := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨xy, hxy, rfl⟩
      exact (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hxy).1).1).1
    calc p n = ((P.filter (fun xy ↦ xy.1 + xy.2 = n)).image Prod.fst).card :=
          (Finset.card_image_iff.2 hinj).symm
      _ ≤ X.card := Finset.card_le_card hsub
  -- Bound `p n ≤ 4 * r * (Q - 1) * e` for `n ∈ [1, 2N] \ D_{r, Q}`.
  have hp_notD : ∀ n ∈ Finset.Icc 1 (2 * N), n ∉ Dset A r Q →
      p n ≤ 4 * r * (Q - 1) * e := by
    intro n hnI hnD
    let Pn := P.filter (fun xy ↦ xy.1 + xy.2 = n)
    -- Pick a maximal subset `ℳ ⊆ Pn` whose unions `F x ∪ F y` are pairwise disjoint.
    let valid (Mset : Finset (ℕ × ℕ)) : Prop :=
      Mset ⊆ Pn ∧ ∀ u ∈ Mset, ∀ v ∈ Mset, u ≠ v → Disjoint (F u.1 ∪ F u.2) (F v.1 ∪ F v.2)
    have hvalid_ex : ∃ Mset ∈ Pn.powerset, valid Mset :=
      ⟨∅, Finset.empty_mem_powerset _, Finset.empty_subset _, by simp⟩
    let Svalid := Pn.powerset.filter valid
    have hSvalid_ne : Svalid.Nonempty := by
      rcases hvalid_ex with ⟨Mset, h1, h2⟩
      exact ⟨Mset, Finset.mem_filter.2 ⟨h1, h2⟩⟩
    obtain ⟨ℳ, hℳmem, hℳmax⟩ := Finset.exists_max_image Svalid Finset.card hSvalid_ne
    have hℳvalid : valid ℳ := (Finset.mem_filter.1 hℳmem).2
    -- `ℳ.card ≤ Q - 1` since `n ∉ D_{r, Q}`.
    have hℳcard : ℳ.card ≤ Q - 1 := by
      by_contra hgt
      have hgeQ : Q ≤ ℳ.card := by omega
      obtain ⟨ℳ₀, hℳ₀sub, hℳ₀card⟩ := Finset.exists_subset_card_eq hgeQ
      let eqv : Fin Q ≃ ℳ₀ := (Fintype.equivFinOfCardEq (by simpa using hℳ₀card)).symm
      apply hnD
      refine ⟨(Finset.mem_Icc.1 hnI).1, fun i ↦ F (eqv i).1.1 ∪ F (eqv i).1.2, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hmem := hℳvalid.1 (hℳ₀sub (eqv i).2)
        have hprod := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).1
        exact (hFne _ (Finset.mem_product.1 hprod).1).mono Finset.subset_union_left
      · intro i a ha
        have hmem := hℳvalid.1 (hℳ₀sub (eqv i).2)
        have hprod := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).1
        rcases Finset.mem_union.1 ha with h1 | h2
        · exact hFA _ (Finset.mem_product.1 hprod).1 a h1
        · exact hFA _ (Finset.mem_product.1 hprod).2 a h2
      · intro i
        have hmem := hℳvalid.1 (hℳ₀sub (eqv i).2)
        have hprod := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem).1).1
        have h1 := hFcard _ (Finset.mem_product.1 hprod).1
        have h2 := hFcard _ (Finset.mem_product.1 hprod).2
        calc (F (eqv i).1.1 ∪ F (eqv i).1.2).card
            ≤ (F (eqv i).1.1).card + (F (eqv i).1.2).card := Finset.card_union_le _ _
          _ ≤ 2 * r := by omega
      · intro i
        have hmem := hℳvalid.1 (hℳ₀sub (eqv i).2)
        have hP := (Finset.mem_filter.1 hmem).1
        have hsum_eq := (Finset.mem_filter.1 hmem).2
        have hprod := (Finset.mem_filter.1 hP).1
        have hdisj := (Finset.mem_filter.1 hP).2
        rw [Finset.sum_union hdisj, hFsum _ (Finset.mem_product.1 hprod).1,
          hFsum _ (Finset.mem_product.1 hprod).2, hsum_eq]
      · intro i j hij
        exact hℳvalid.2 _ (hℳ₀sub (eqv i).2) _ (hℳ₀sub (eqv j).2)
          (fun hEq ↦ hij (eqv.injective (Subtype.ext hEq)))
    -- Define `V = ⋃_{(x,y) ∈ ℳ} (F x ∪ F y)`, so `|V| ≤ 2 * r * (Q - 1)`.
    let V : Finset ℕ := ℳ.biUnion fun xy ↦ F xy.1 ∪ F xy.2
    have hVcard : V.card ≤ 2 * r * (Q - 1) := by
      calc V.card ≤ ∑ xy ∈ ℳ, (F xy.1 ∪ F xy.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _xy ∈ ℳ, 2 * r := by
            refine Finset.sum_le_sum fun xy hxy ↦ ?_
            have hprod := (Finset.mem_filter.1 (Finset.mem_filter.1 (hℳvalid.1 hxy)).1).1
            have h1 := hFcard _ (Finset.mem_product.1 hprod).1
            have h2 := hFcard _ (Finset.mem_product.1 hprod).2
            exact (Finset.card_union_le _ _).trans (by omega)
        _ = ℳ.card * (2 * r) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Q - 1) * (2 * r) := Nat.mul_le_mul_right _ hℳcard
        _ = 2 * r * (Q - 1) := by ring
    -- By maximality, every `xy ∈ Pn` has `(F xy.1 ∪ F xy.2) ∩ V ≠ ∅`.
    have hhit : ∀ xy ∈ Pn, ∃ a ∈ V, a ∈ F xy.1 ∨ a ∈ F xy.2 := by
      intro xy hxy
      by_contra hno
      push Not at hno
      have hdisj_all : ∀ u ∈ ℳ, Disjoint (F xy.1 ∪ F xy.2) (F u.1 ∪ F u.2) := by
        intro u hu
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have haV : a ∈ V := Finset.mem_biUnion.2 ⟨u, hu, ha2⟩
        rcases Finset.mem_union.1 ha1 with h1 | h2
        · exact (hno a haV).1 h1
        · exact (hno a haV).2 h2
      have hxy_notin : xy ∉ ℳ := by
        intro hmem
        have hdisj := hdisj_all xy hmem
        have hprod := (Finset.mem_filter.1 (Finset.mem_filter.1 hxy).1).1
        obtain ⟨a, ha⟩ := hFne xy.1 (Finset.mem_product.1 hprod).1
        exact Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ ha) (Finset.mem_union_left _ ha)
      have hvalid_ins : valid (insert xy ℳ) := by
        refine ⟨Finset.insert_subset_iff.2 ⟨hxy, hℳvalid.1⟩, fun u hu v hv huv ↦ ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hu' <;>
        rcases Finset.mem_insert.1 hv with rfl | hv'
        · exact False.elim (huv rfl)
        · exact hdisj_all v hv'
        · exact (hdisj_all u hu').symm
        · exact hℳvalid.2 u hu' v hv' huv
      have hins_mem : insert xy ℳ ∈ Svalid :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hvalid_ins.1, hvalid_ins⟩
      have hle := hℳmax (insert xy ℳ) hins_mem
      rw [Finset.card_insert_of_notMem hxy_notin] at hle
      omega
    -- Cover `Pn` by `⋃_{a ∈ V} ({xy ∈ Pn | a ∈ F xy.1} ∪ {xy ∈ Pn | a ∈ F xy.2})`.
    have hcov : Pn ⊆ V.biUnion fun a ↦
        (Pn.filter (fun xy ↦ a ∈ F xy.1)) ∪ (Pn.filter (fun xy ↦ a ∈ F xy.2)) := by
      intro xy hxy
      obtain ⟨a, haV, ha1 | ha2⟩ := hhit xy hxy
      · exact Finset.mem_biUnion.2 ⟨a, haV, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxy, ha1⟩)⟩
      · exact Finset.mem_biUnion.2 ⟨a, haV, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxy, ha2⟩)⟩
    have hleft_le : ∀ a, (Pn.filter (fun xy ↦ a ∈ F xy.1)).card ≤ e := by
      intro a
      have hinj : Set.InjOn Prod.fst (Pn.filter (fun xy ↦ a ∈ F xy.1) : Set (ℕ × ℕ)) := by
        intro u hu v hv hEq
        have hu' := (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
        have hv' := (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
        ext; exact hEq; omega
      have hsub : (Pn.filter (fun xy ↦ a ∈ F xy.1)).image Prod.fst ⊆ X.filter (fun x ↦ a ∈ F x) := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨xy, hxy, rfl⟩
        have hP := (Finset.mem_filter.1 (Finset.mem_filter.1 hxy).1).1
        exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hP).1).1,
          (Finset.mem_filter.1 hxy).2⟩
      calc (Pn.filter (fun xy ↦ a ∈ F xy.1)).card
          = ((Pn.filter (fun xy ↦ a ∈ F xy.1)).image Prod.fst).card := (Finset.card_image_iff.2 hinj).symm
        _ ≤ (X.filter (fun x ↦ a ∈ F x)).card := Finset.card_le_card hsub
        _ ≤ e := heq4 a
    have hright_le : ∀ a, (Pn.filter (fun xy ↦ a ∈ F xy.2)).card ≤ e := by
      intro a
      have hinj : Set.InjOn Prod.snd (Pn.filter (fun xy ↦ a ∈ F xy.2) : Set (ℕ × ℕ)) := by
        intro u hu v hv hEq
        have hu' := (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
        have hv' := (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
        ext; omega; exact hEq
      have hsub : (Pn.filter (fun xy ↦ a ∈ F xy.2)).image Prod.snd ⊆ X.filter (fun y ↦ a ∈ F y) := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨xy, hxy, rfl⟩
        have hP := (Finset.mem_filter.1 (Finset.mem_filter.1 hxy).1).1
        exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hP).1).2,
          (Finset.mem_filter.1 hxy).2⟩
      calc (Pn.filter (fun xy ↦ a ∈ F xy.2)).card
          = ((Pn.filter (fun xy ↦ a ∈ F xy.2)).image Prod.snd).card := (Finset.card_image_iff.2 hinj).symm
        _ ≤ (X.filter (fun y ↦ a ∈ F y)).card := Finset.card_le_card hsub
        _ ≤ e := heq4 a
    calc p n = Pn.card := rfl
      _ ≤ (V.biUnion fun a ↦
            (Pn.filter (fun xy ↦ a ∈ F xy.1)) ∪ (Pn.filter (fun xy ↦ a ∈ F xy.2))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ a ∈ V, ((Pn.filter (fun xy ↦ a ∈ F xy.1)) ∪ (Pn.filter (fun xy ↦ a ∈ F xy.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ V, (2 * e) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          calc ((Pn.filter (fun xy ↦ a ∈ F xy.1)) ∪ (Pn.filter (fun xy ↦ a ∈ F xy.2))).card
              ≤ (Pn.filter (fun xy ↦ a ∈ F xy.1)).card + (Pn.filter (fun xy ↦ a ∈ F xy.2)).card :=
                Finset.card_union_le _ _
            _ ≤ e + e := Nat.add_le_add (hleft_le a) (hright_le a)
            _ = 2 * e := by ring
      _ = V.card * (2 * e) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * r * (Q - 1)) * (2 * e) := Nat.mul_le_mul_right _ hVcard
      _ = 4 * r * (Q - 1) * e := by ring
  -- Combine: `X.card ^ 2 = P.card + bad.card ≤ bad.card + ∑_{n ∈ D} X.card + ∑_{n ∉ D} 4 r (Q-1) e`.
  have hP_upper : P.card ≤
      X.card * ((Finset.Icc 1 (2 * N)).filter (· ∈ Dset A r Q)).card +
      4 * r * (Q - 1) * e * (2 * N) := by
    rw [← hsum_p, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * N)) (· ∈ Dset A r Q)]
    apply Nat.add_le_add
    · calc ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ∈ Dset A r Q), p n
          ≤ ∑ _n ∈ (Finset.Icc 1 (2 * N)).filter (· ∈ Dset A r Q), X.card :=
            Finset.sum_le_sum fun n _ ↦ hp_le_M n
        _ = ((Finset.Icc 1 (2 * N)).filter (· ∈ Dset A r Q)).card * X.card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = X.card * ((Finset.Icc 1 (2 * N)).filter (· ∈ Dset A r Q)).card := mul_comm _ _
    · calc ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ∉ Dset A r Q), p n
          ≤ ∑ _n ∈ (Finset.Icc 1 (2 * N)).filter (· ∉ Dset A r Q), (4 * r * (Q - 1) * e) :=
            Finset.sum_le_sum fun n hn ↦ hp_notD n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2
        _ = ((Finset.Icc 1 (2 * N)).filter (· ∉ Dset A r Q)).card * (4 * r * (Q - 1) * e) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.Icc 1 (2 * N)).card * (4 * r * (Q - 1) * e) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = 4 * r * (Q - 1) * e * (2 * N) := by
            rw [Nat.card_Icc]
            have : 2 * N + 1 - 1 = 2 * N := by omega
            rw [this]; ring
  omega

end Lemma3

section Lemma4

/-- Greedy selection of pairwise disjoint subsets `U_0, ..., U_{m-1} ⊆ A \ F`
representing `d 0, ..., d (m-1)`, where `d k ∈ Dset A (r k) (Q k) ∪ {0}` and
the budget `Q k` exceeds `b + ∑_{j < k} 2 * r j`. -/
private lemma greedy_disjoint_select {A : Set ℕ} {m : ℕ}
    (r Q d : Fin m → ℕ) (F : Finset ℕ)
    (hd : ∀ k : Fin m, d k = 0 ∨ d k ∈ Dset A (r k) (Q k))
    (hQ : ∀ k : Fin m, F.card + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1), 2 * r j < Q k) :
    ∃ U : Fin m → Finset ℕ,
      (∀ k, ∀ a ∈ U k, a ∈ A ∧ a ∉ F) ∧
      (∀ k, (U k).card ≤ 2 * r k) ∧
      (∀ k, ∑ a ∈ U k, a = d k) ∧
      (∀ j k, j ≠ k → Disjoint (U j) (U k)) := by
  classical
  -- Induct on prefix length `t ≤ m`.
  suffices hpref : ∀ t : ℕ, t ≤ m →
      ∃ U : Fin m → Finset ℕ,
        (∀ k : Fin m, k.1 < t → ∀ a ∈ U k, a ∈ A ∧ a ∉ F) ∧
        (∀ k : Fin m, k.1 < t → (U k).card ≤ 2 * r k) ∧
        (∀ k : Fin m, k.1 < t → ∑ a ∈ U k, a = d k) ∧
        (∀ j k : Fin m, j.1 < t → k.1 < t → j ≠ k → Disjoint (U j) (U k)) by
    obtain ⟨U, h1, h2, h3, h4⟩ := hpref m le_rfl
    exact ⟨U, fun k ↦ h1 k k.2, fun k ↦ h2 k k.2, fun k ↦ h3 k k.2, fun j k ↦ h4 j k j.2 k.2⟩
  intro t ht
  induction t with
  | zero =>
    exact ⟨fun _ ↦ ∅, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨U, hUA, hUcard, hUsum, hUdisj⟩ := ih (Nat.le_of_succ_le ht)
    let k0 : Fin m := ⟨t, ht⟩
    let prev : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < t)
    let W : Finset ℕ := F ∪ prev.biUnion U
    have hWcard : W.card < Q k0 := by
      have h1 : W.card ≤ F.card + (prev.biUnion U).card := Finset.card_union_le _ _
      have h2 : (prev.biUnion U).card ≤ ∑ j ∈ prev, (U j).card := Finset.card_biUnion_le
      have h3 : ∑ j ∈ prev, (U j).card ≤ ∑ j ∈ prev, 2 * r j :=
        Finset.sum_le_sum fun j hj ↦ hUcard j (Finset.mem_filter.1 hj).2
      have h4 := hQ k0
      exact lt_of_le_of_lt (h1.trans (Nat.add_le_add_left (h2.trans h3) _)) h4
    -- Choose `Unew` for `k0` disjoint from `W`.
    have hex_new : ∃ Unew : Finset ℕ,
        (∀ a ∈ Unew, a ∈ A) ∧ Unew.card ≤ 2 * r k0 ∧ ∑ a ∈ Unew, a = d k0 ∧ Disjoint Unew W := by
      rcases hd k0 with hd0 | ⟨_, G, hGne, hGA, hGcard, hGsum, hGdisj⟩
      · exact ⟨∅, by simp, Nat.zero_le _, by simp [hd0], Finset.disjoint_empty_left W⟩
      · -- Among the `Q k0` pairwise disjoint sets `G i`, at most `W.card < Q k0` meet `W`.
        have hex_i : ∃ i : Fin (Q k0), Disjoint (G i) W := by
          by_contra hno
          push Not at hno
          -- For each `i`, pick `w i ∈ G i ∩ W`. Since `G i` are pairwise disjoint, `w` is injective!
          have hpick : ∀ i : Fin (Q k0), ∃ a, a ∈ G i ∧ a ∈ W := fun i ↦
            Finset.not_disjoint_iff.1 (hno i)
          let w : Fin (Q k0) → ℕ := fun i ↦ Classical.choose (hpick i)
          have hwG : ∀ i, w i ∈ G i := fun i ↦ (Classical.choose_spec (hpick i)).1
          have hwW : ∀ i, w i ∈ W := fun i ↦ (Classical.choose_spec (hpick i)).2
          have hwinj : Function.Injective w := by
            intro i j hij
            by_contra hne
            have h1 := hwG i
            have h2 := hwG j
            rw [← hij] at h2
            exact Finset.disjoint_left.1 (hGdisj i j hne) h1 h2
          have hcard : Q k0 ≤ W.card := by
            calc Q k0 = (Finset.univ : Finset (Fin (Q k0))).card := by simp
              _ = (Finset.univ.image w).card := (Finset.card_image_of_injective _ hwinj).symm
              _ ≤ W.card := Finset.card_le_card fun a ha ↦ by
                  rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
                  exact hwW i
          omega
        obtain ⟨i0, hi0⟩ := hex_i
        exact ⟨G i0, hGA i0, hGcard i0, hGsum i0, hi0⟩
    obtain ⟨Unew, hnewA, hnewCard, hnewSum, hnewDisj⟩ := hex_new
    refine ⟨Function.update U k0 Unew, ?_, ?_, ?_, ?_⟩
    · intro k hk a ha
      by_cases hkk : k = k0
      · subst hkk
        simp only [Function.update_self] at ha
        exact ⟨hnewA a ha, fun haF ↦ Finset.disjoint_left.1 hnewDisj ha (Finset.mem_union_left _ haF)⟩
      · simp only [Function.update_of_ne hkk] at ha
        have hkt : k.1 < t := by
          have : k.1 ≠ t := fun h ↦ hkk (Fin.ext h)
          omega
        exact hUA k hkt a ha
    · intro k hk
      by_cases hkk : k = k0
      · subst hkk; simpa using hnewCard
      · simp only [Function.update_of_ne hkk]
        have hkt : k.1 < t := by
          have : k.1 ≠ t := fun h ↦ hkk (Fin.ext h)
          omega
        exact hUcard k hkt
    · intro k hk
      by_cases hkk : k = k0
      · subst hkk; simpa using hnewSum
      · simp only [Function.update_of_ne hkk]
        have hkt : k.1 < t := by
          have : k.1 ≠ t := fun h ↦ hkk (Fin.ext h)
          omega
        exact hUsum k hkt
    · intro j k hj hk hne
      by_cases hjk0 : j = k0
      · subst hjk0
        have hkk0 : k ≠ k0 := Ne.symm hne
        have hkt : k.1 < t := by
          have : k.1 ≠ t := fun h ↦ hkk0 (Fin.ext h)
          omega
        simp only [Function.update_self, Function.update_of_ne hkk0]
        refine Finset.disjoint_left.2 fun a ha1 ha2 ↦ ?_
        exact Finset.disjoint_left.1 hnewDisj ha1
          (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkt⟩, ha2⟩))
      · by_cases hkk0 : k = k0
        · subst hkk0
          have hjt : j.1 < t := by
            have : j.1 ≠ t := fun h ↦ hjk0 (Fin.ext h)
            omega
          simp only [Function.update_self, Function.update_of_ne hjk0]
          refine Finset.disjoint_right.2 fun a ha1 ha2 ↦ ?_
          exact Finset.disjoint_left.1 hnewDisj ha1
            (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjt⟩, ha2⟩))
        · simp only [Function.update_of_ne hjk0, Function.update_of_ne hkk0]
          have hjt : j.1 < t := by
            have : j.1 ≠ t := fun h ↦ hjk0 (Fin.ext h)
            omega
          have hkt : k.1 < t := by
            have : k.1 ≠ t := fun h ↦ hkk0 (Fin.ext h)
            omega
          exact hUdisj j k hjt hkt hne

/-- Parameter table `(α_r, L_r, Q_r)` defined by downward recursion from `r = h` down to `1`,
matching equation (14) of Chen–Yang–Zhao. -/
private structure ParamRow where
  α : ℝ
  L : ℕ
  Q : ℕ

/-- Build the parameter rows indexed by `d = h - r` (`d = 0` corresponds to `r = h`). -/
private noncomputable def buildParams (h b : ℕ) (αh : ℝ) : ℕ → ParamRow × ℝ × ℕ
  -- Returns `(row_for_r, α_{r-1}, tailSum = ∑_{j=r}^h 2*j*L_j)` where `r = h - d`
  | 0 =>
    let Lh := Nat.ceil (8 / αh ^ 2)
    let Qh := b + 2 * h * (Lh - 1) + 1
    let αprev := αh ^ 2 / (64 * (h : ℝ) * (Qh : ℝ))
    (⟨αh, Lh, Qh⟩, αprev, 2 * h * Lh)
  | d + 1 =>
    let (_, αr, tailAbove) := buildParams h b αh d
    let r := h - (d + 1)
    let Lr := Nat.ceil (8 / αr ^ 2)
    let Qr := b + tailAbove + 2 * r * (Lr - 1) + 1
    let αprev := αr ^ 2 / (64 * (r : ℝ) * (Qr : ℝ))
    (⟨αr, Lr, Qr⟩, αprev, tailAbove + 2 * r * Lr)

set_option maxHeartbeats 600000 in
/-- **Uniform form of Lemma 4 of Chen–Yang–Zhao (`arXiv:2611.33191`)**: the number `K` of
summands depends only on `h`, on `b` and on a lower bound `α` for the lower density of `R_h(A)`,
and not on the set `A`. -/
theorem lemma4_uniform {h : ℕ} (hh : 1 ≤ h) {α : ℝ} (hα : 0 < α) (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ A : Set ℕ, α ≤ lowerDens (restrictedSumSet A h) →
      ∃ (g N₀ a : ℕ), 1 ≤ g ∧ 1 ≤ N₀ ∧ a < g ∧
        ∀ F : Finset ℕ, F.card ≤ b →
          ∀ n ≥ N₀, n % g = a → n ∈ restrictedSumSet (A \ (F : Set ℕ)) K := by
  classical
  -- Step 1: Choose `αh` with `0 < αh < min 1 α`.
  let αh : ℝ := min (1 / 2) (α / 2)
  have hαh_pos : 0 < αh := lt_min (by norm_num) (half_pos hα)
  have hαh_lt1 : αh < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  -- Accessors for `1 ≤ r ≤ h`:
  let row (r : ℕ) : ParamRow := (buildParams h b αh (h - r)).1
  let α_at (r : ℕ) : ℝ :=
    if r = 0 then (buildParams h b αh (h - 1)).2.1 else (row r).α
  let L_at (r : ℕ) : ℕ := (row r).L
  let Q_at (r : ℕ) : ℕ := (row r).Q
  let tail_at (r : ℕ) : ℕ := (buildParams h b αh (h - r)).2.2
  -- Key recursion identities for `buildParams`.
  have hα_pos_and_lt1 : ∀ d : ℕ, d < h →
      0 < (buildParams h b αh d).1.α ∧ (buildParams h b αh d).1.α < 1 ∧
      0 < (buildParams h b αh d).2.1 ∧ (buildParams h b αh d).2.1 < 1 ∧
      8 ≤ (buildParams h b αh d).1.L ∧ 1 ≤ (buildParams h b αh d).1.Q := by
    intro d hd
    induction d with
    | zero =>
      simp only [buildParams]
      have hLh : 8 ≤ Nat.ceil (8 / αh ^ 2) := by
        have hpos : 0 < αh ^ 2 := sq_pos_of_pos hαh_pos
        have hle : (8 : ℝ) ≤ 8 / αh ^ 2 := by rw [le_div_iff₀ hpos]; nlinarith
        exact_mod_cast hle.trans (Nat.le_ceil _)
      have hQh : 1 ≤ b + 2 * h * (Nat.ceil (8 / αh ^ 2) - 1) + 1 := by omega
      have hden : 0 < 64 * (h : ℝ) * ((b + 2 * h * (Nat.ceil (8 / αh ^ 2) - 1) + 1 : ℕ) : ℝ) := by
        positivity
      refine ⟨hαh_pos, hαh_lt1, div_pos (sq_pos_of_pos hαh_pos) hden, ?_, hLh, hQh⟩
      rw [div_lt_one hden]
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hq1 : (1 : ℝ) ≤ ((b + 2 * h * (Nat.ceil (8 / αh ^ 2) - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hQh
      nlinarith
    | succ d ih =>
      obtain ⟨_, _, hαr_pos, hαr_lt1, _, _⟩ := ih (by omega)
      simp only [buildParams]
      set αr := (buildParams h b αh d).2.1
      set r := h - (d + 1)
      have hr1 : 1 ≤ r := by omega
      have hLr : 8 ≤ Nat.ceil (8 / αr ^ 2) := by
        have hpos : 0 < αr ^ 2 := sq_pos_of_pos hαr_pos
        have hle : (8 : ℝ) ≤ 8 / αr ^ 2 := by rw [le_div_iff₀ hpos]; nlinarith
        exact_mod_cast hle.trans (Nat.le_ceil _)
      have hQr : 1 ≤ b + (buildParams h b αh d).2.2 + 2 * r * (Nat.ceil (8 / αr ^ 2) - 1) + 1 := by omega
      have hden : 0 < 64 * (r : ℝ) *
          ((b + (buildParams h b αh d).2.2 + 2 * r * (Nat.ceil (8 / αr ^ 2) - 1) + 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        positivity
      refine ⟨hαr_pos, hαr_lt1, div_pos (sq_pos_of_pos hαr_pos) hden, ?_, hLr, hQr⟩
      rw [div_lt_one hden]
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hq1R : (1 : ℝ) ≤ ((b + (buildParams h b αh d).2.2 + 2 * r * (Nat.ceil (8 / αr ^ 2) - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hQr
      nlinarith
  have hα_pos : ∀ r ≤ h, 0 < α_at r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp only [α_at, ↓reduceIte]; exact (hα_pos_and_lt1 (h - 1) (by omega)).2.2.1
    · simp only [α_at, hr0, ↓reduceIte, row]; exact (hα_pos_and_lt1 (h - r) (by omega)).1
  have hL_ge8 : ∀ r, 1 ≤ r → r ≤ h → 8 ≤ L_at r := fun r hr1 hrh ↦
    (hα_pos_and_lt1 (h - r) (by omega)).2.2.2.2.1
  have hQ_pos : ∀ r, 1 ≤ r → r ≤ h → 1 ≤ Q_at r := fun r hr1 hrh ↦
    (hα_pos_and_lt1 (h - r) (by omega)).2.2.2.2.2
  have hL_ge_div : ∀ r, 1 ≤ r → r ≤ h → 8 / (α_at r) ^ 2 ≤ (L_at r : ℝ) := by
    intro r hr1 hrh
    have hr0 : r ≠ 0 := by omega
    simp only [α_at, hr0, ↓reduceIte, L_at, row]
    cases hd : h - r with
    | zero => simp [buildParams]; exact Nat.le_ceil _
    | succ d => simp [buildParams]; exact Nat.le_ceil _
  have hα_prev_eq : ∀ r, 1 ≤ r → r ≤ h →
      α_at (r - 1) = (α_at r) ^ 2 / (64 * (r : ℝ) * (Q_at r : ℝ)) := by
    intro r hr1 hrh
    have hr0 : r ≠ 0 := by omega
    by_cases hr1eq : r = 1
    · subst hr1eq
      simp only [Nat.sub_self, α_at, ↓reduceIte, Nat.one_ne_zero, row, Q_at]
      cases hd : h - 1 with
      | zero =>
        have hh1 : h = 1 := by omega
        subst hh1; simp [buildParams]
      | succ d =>
        have hsub : h - (d + 1) = 1 := by omega
        simp [buildParams, hsub]
    · have hrp0 : r - 1 ≠ 0 := by omega
      have hsub : h - (r - 1) = (h - r) + 1 := by omega
      simp only [α_at, hrp0, hr0, ↓reduceIte, row, Q_at, hsub]
      cases hd : h - r with
      | zero =>
        have hrh_eq : r = h := by omega
        subst hrh_eq; simp [buildParams]
      | succ d =>
        have hsub2 : h - (d + 1) = r := by omega
        simp [buildParams, hsub2]
  have htail_eq : ∀ d, d < h →
      (buildParams h b αh d).2.2 =
        ∑ r ∈ Finset.Icc (h - d) h, 2 * r * L_at r := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, L_at, row, Nat.sub_self, buildParams]
    | succ d ih =>
      have h1 := ih (by omega)
      have hIcc : Finset.Icc (h - (d + 1)) h = insert (h - (d + 1)) (Finset.Icc (h - d) h) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : h - (d + 1) ∉ Finset.Icc (h - d) h := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem, ← h1]
      have hsub_eq : h - (h - (d + 1)) = d + 1 := by omega
      simp only [buildParams, L_at, row, hsub_eq]
      ring
  have hQ_eq : ∀ r, 1 ≤ r → r ≤ h →
      Q_at r = b + (∑ j ∈ Finset.Icc (r + 1) h, 2 * j * L_at j) + 2 * r * (L_at r - 1) + 1 := by
    intro r hr1 hrh
    by_cases hrh_eq : r = h
    · rw [hrh_eq]
      have hemp : Finset.Icc (h + 1) h = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, add_zero]
      simp only [Q_at, L_at, row, Nat.sub_self, buildParams]
    · have hsub : h - r = (h - (r + 1)) + 1 := by omega
      have hsub2 : h - (h - (r + 1)) = r + 1 := by omega
      have hsub3 : h - ((h - (r + 1)) + 1) = r := by omega
      have ht := htail_eq (h - (r + 1)) (by omega)
      rw [hsub2] at ht
      simp only [Q_at, L_at, row, hsub, buildParams, hsub3, ht]
  -- Define `K = ∑ r ∈ Finset.Icc 1 h, 2 * r * L_at r`.
  let K : ℕ := ∑ r ∈ Finset.Icc 1 h, 2 * r * L_at r
  have hK1 : 1 ≤ K := by
    have h1 : 2 * 1 * L_at 1 ≤ K :=
      Finset.single_le_sum (f := fun r ↦ 2 * r * L_at r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.2 ⟨le_rfl, hh⟩)
    have hL1 := hL_ge8 1 le_rfl hh
    omega
  refine ⟨K, hK1, fun A hdens ↦ ?_⟩
  have hαh_lt_ld : αh < lowerDens (restrictedSumSet A h) :=
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα)).trans_le hdens
  -- Step 2: Density lower bound on `∑_{r=1}^h L_r |C_r ∩ [0, X]|`.
  let D (r : ℕ) : Set ℕ := Dset A r (Q_at r)
  let C (r : ℕ) : Set ℕ := insert 0 (D r)
  have hαh_ev : ∀ᶠ N in atTop, αh < (countPos (restrictedSumSet A h) N : ℝ) / (N : ℝ) := by
    have hcobdd : IsBoundedUnder (· ≥ ·) atTop
        (fun N : ℕ ↦ (countPos (restrictedSumSet A h) N : ℝ) / (N : ℝ)) :=
      ⟨0, eventually_map.2 (Eventually.of_forall fun N ↦ by positivity)⟩
    exact eventually_lt_of_lt_liminf hαh_lt_ld hcobdd
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hαh_ev
  -- Bound `N₂` so `N ≥ 1 / α_r` for all `0 ≤ r ≤ h`.
  let N₂ : ℕ := (Finset.range (h + 1)).sup (fun r ↦ Nat.ceil (1 / α_at r)) + 1
  let Nstart : ℕ := max N₁ N₂ + 1
  have hsum_even : ∀ N ≥ Nstart,
      6 * N ≤ ∑ r ∈ Finset.Icc 1 h, L_at r * countZero (C r) (2 * N) := by
    intro N hN
    have hNge_max : max N₁ N₂ ≤ N := by dsimp [Nstart] at hN; omega
    have hNpos : 0 < N := by dsimp [Nstart] at hN; omega
    have hN1 : N₁ ≤ N := le_trans (le_max_left N₁ N₂) hNge_max
    have hN_ge_inv : ∀ r ≤ h, 1 ≤ α_at r * (N : ℝ) := by
      intro r hr
      have hceil : Nat.ceil (1 / α_at r) ≤ N := by
        have hmem : r ∈ Finset.range (h + 1) := Finset.mem_range.2 (by omega)
        have hle := Finset.le_sup (f := fun j ↦ Nat.ceil (1 / α_at j)) hmem
        exact hle.trans (le_trans (Nat.le_succ _) (le_trans (le_max_right N₁ N₂) hNge_max))
      have h1 : 1 / α_at r ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hpos := hα_pos r hr
      exact (div_le_iff₀ hpos).1 h1 |>.trans_eq (mul_comm _ _)
    -- Existence of smallest `r ∈ [1, h]` with `countPos (R_r(A)) N ≥ α_r * N`.
    have hex_r : ∃ r : ℕ, 1 ≤ r ∧ r ≤ h ∧ α_at r * (N : ℝ) ≤ (countPos (restrictedSumSet A r) N : ℝ) := by
      refine ⟨h, hh, le_rfl, ?_⟩
      have hlt := hN₁ N hN1
      have hαh_eq : α_at h = αh := by
        have hh0 : h ≠ 0 := by omega
        simp [α_at, hh0, row, buildParams]
      rw [hαh_eq]
      exact ((lt_div_iff₀ (Nat.cast_pos.2 hNpos)).1 hlt).le
    let r := Nat.find hex_r
    obtain ⟨hr1, hrh, hMge⟩ := Nat.find_spec hex_r
    have hrmin : ∀ r' < r, 1 ≤ r' → r' ≤ h →
        (countPos (restrictedSumSet A r') N : ℝ) < α_at r' * (N : ℝ) := by
      intro r' hr'lt hr'1 hr'h
      by_contra hge
      push Not at hge
      exact Nat.find_min hex_r hr'lt ⟨hr'1, hr'h, hge⟩
    -- Upper bound `e = countZero (R_{r-1}(A)) N ≤ 2 * α_{r-1} * N`.
    let M : ℕ := countPos (restrictedSumSet A r) N
    let e : ℕ := countZero (restrictedSumSet A (r - 1)) N
    have he_le : (e : ℝ) ≤ 2 * α_at (r - 1) * (N : ℝ) := by
      have h1_le := hN_ge_inv (r - 1) (by omega)
      by_cases hr1eq : r = 1
      · have he1 : e ≤ 1 := by
          dsimp [e, countZero]
          rw [hr1eq, Nat.sub_self]
          have hsub : (Finset.range (N + 1)).filter (· ∈ restrictedSumSet A 0) ⊆ {0} := by
            intro x hx
            rcases (Finset.mem_filter.1 hx).2 with ⟨S, _, hSc, hSs⟩
            have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hSc)
            subst hSe; simp [← hSs]
          exact (Finset.card_le_card hsub).trans (by simp)
        have : (e : ℝ) ≤ 1 := by exact_mod_cast he1
        linarith
      · have hprev_lt := hrmin (r - 1) (by omega) (by omega) (by omega)
        have he_split : e ≤ 1 + countPos (restrictedSumSet A (r - 1)) N := by
          dsimp [e, countZero, countPos]
          have hsub : (Finset.range (N + 1)).filter (· ∈ restrictedSumSet A (r - 1)) ⊆
              insert 0 ((Finset.Icc 1 N).filter (· ∈ restrictedSumSet A (r - 1))) := by
            intro x hx
            rcases Finset.mem_filter.1 hx with ⟨hxR, hxA⟩
            by_cases hx0 : x = 0
            · subst hx0; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hxA⟩)
              · omega
              · have := Finset.mem_range.1 hxR; omega
          have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
        have he_cast : (e : ℝ) ≤ 1 + (countPos (restrictedSumSet A (r - 1)) N : ℝ) := by
          exact_mod_cast he_split
        linarith
    -- Apply Lemma 3!
    have hL3 := lemma3_counting A r (Q_at r) N hr1 (hQ_pos r hr1 hrh)
    have hM_le_N : M ≤ N := by
      dsimp [M, countPos]
      exact (Finset.card_filter_le _ _).trans (by simp)
    let Dcard : ℕ := countPos (D r) (2 * N)
    have hL3R : (M : ℝ) ^ 2 ≤ (M : ℝ) * (r : ℝ) * (e : ℝ) + (M : ℝ) * (Dcard : ℝ) +
        4 * (r : ℝ) * ((Q_at r - 1 : ℕ) : ℝ) * (e : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast hL3
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
    have hM_le_NR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le_N
    have hQr1 : 1 ≤ Q_at r := hQ_pos r hr1 hrh
    have hQsub : ((Q_at r - 1 : ℕ) : ℝ) = (Q_at r : ℝ) - 1 := by
      rw [Nat.cast_sub hQr1, Nat.cast_one]
    have hDcard_lb : (3 / 4 : ℝ) * (α_at r) ^ 2 * (N : ℝ) ≤ (Dcard : ℝ) := by
      have hαp := hα_prev_eq r hr1 hrh
      have hQrposR : (0 : ℝ) < (Q_at r : ℝ) := Nat.cast_pos.2 hQr1
      have hrposR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr1
      have h1 : (M : ℝ) ^ 2 ≤ (N : ℝ) * (Dcard : ℝ) +
          (N : ℝ) * (r : ℝ) * (8 * (Q_at r : ℝ) - 7) * (e : ℝ) := by
        rw [hQsub] at hL3R
        have hMe : (M : ℝ) * (r : ℝ) * (e : ℝ) ≤ (N : ℝ) * (r : ℝ) * (e : ℝ) := by
          have : 0 ≤ (r : ℝ) * (e : ℝ) := by positivity
          nlinarith
        have hMD : (M : ℝ) * (Dcard : ℝ) ≤ (N : ℝ) * (Dcard : ℝ) := by
          have : 0 ≤ (Dcard : ℝ) := by positivity
          nlinarith
        linarith
      have h2 : (α_at r) ^ 2 * (N : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have hαN_nn : 0 ≤ α_at r * (N : ℝ) := by
          have := hα_pos r hrh; positivity
        nlinarith
      have h3 : (N : ℝ) * (r : ℝ) * (8 * (Q_at r : ℝ) - 7) * (e : ℝ) ≤
          (1 / 4 : ℝ) * (α_at r) ^ 2 * (N : ℝ) ^ 2 := by
        have hcoeff_nn : 0 ≤ (N : ℝ) * (r : ℝ) * (8 * (Q_at r : ℝ) - 7) := by
          have hq1 : (1 : ℝ) ≤ (Q_at r : ℝ) := by exact_mod_cast hQr1
          exact mul_nonneg (mul_nonneg hNposR.le hrposR.le) (by linarith)
        have hstep1 : (N : ℝ) * (r : ℝ) * (8 * (Q_at r : ℝ) - 7) * (e : ℝ) ≤
            (N : ℝ) * (r : ℝ) * (8 * (Q_at r : ℝ) - 7) * (2 * α_at (r - 1) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left he_le hcoeff_nn
        rw [hαp] at hstep1
        have hden_ne : 64 * (r : ℝ) * (Q_at r : ℝ) ≠ 0 := by positivity
        have hsimp : (N : ℝ) * (r : ℝ) * (8 * (Q_at r : ℝ) - 7) *
            (2 * ((α_at r) ^ 2 / (64 * (r : ℝ) * (Q_at r : ℝ))) * (N : ℝ)) =
            ((8 * (Q_at r : ℝ) - 7) / (32 * (Q_at r : ℝ))) * ((α_at r) ^ 2 * (N : ℝ) ^ 2) := by
          field_simp; ring
        rw [hsimp] at hstep1
        have hfrac : (8 * (Q_at r : ℝ) - 7) / (32 * (Q_at r : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hsq_nn : 0 ≤ (α_at r) ^ 2 * (N : ℝ) ^ 2 := by positivity
        exact (hstep1.trans (mul_le_mul_of_nonneg_right hfrac hsq_nn)).trans_eq (by ring)
      have h4 : (3 / 4 : ℝ) * (α_at r) ^ 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) * (Dcard : ℝ) := by linarith
      nlinarith
    have hLr_Dcard : 6 * (N : ℝ) ≤ (L_at r : ℝ) * (Dcard : ℝ) := by
      have hLge := hL_ge_div r hr1 hrh
      have hα_ne : α_at r ≠ 0 := (hα_pos r hrh).ne'
      have h1 : (8 / (α_at r) ^ 2) * ((3 / 4 : ℝ) * (α_at r) ^ 2 * (N : ℝ)) = 6 * (N : ℝ) := by
        field_simp; ring
      have h2 : (8 / (α_at r) ^ 2) * ((3 / 4 : ℝ) * (α_at r) ^ 2 * (N : ℝ)) ≤
          (L_at r : ℝ) * (Dcard : ℝ) :=
        mul_le_mul hLge hDcard_lb (by positivity) (by positivity)
      linarith
    have hD_le_C : Dcard ≤ countZero (C r) (2 * N) := by
      have hsub : ∀ {S T : Set ℕ}, S ⊆ T → countPos S (2 * N) ≤ countZero T (2 * N) := by
        intro S T hST; unfold countPos countZero
        refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_filter.1 hx with ⟨hxI, hxS⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hxI).2; omega), hST hxS⟩
      exact hsub fun _ hx ↦ Or.inr hx
    have hsingle : 6 * N ≤ L_at r * countZero (C r) (2 * N) := by
      have h6N : 6 * (N : ℝ) ≤ (L_at r : ℝ) * (countZero (C r) (2 * N) : ℝ) :=
        hLr_Dcard.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hD_le_C) (by positivity))
      exact_mod_cast h6N
    exact hsingle.trans (Finset.single_le_sum (f := fun r ↦ L_at r * countZero (C r) (2 * N))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.2 ⟨hr1, hrh⟩))
  -- Step 3: Drop finite `C r` and apply Kneser's theorem to the infinite ones!
  let I : Finset ℕ := (Finset.Icc 1 h).filter (fun r ↦ (D r).Infinite)
  have hcz_le_fin : ∀ {S : Set ℕ} (hS : S.Finite) (X : ℕ), countZero S X ≤ hS.toFinset.card := by
    intro S hS X; unfold countZero
    exact Finset.card_le_card fun x hx ↦ hS.mem_toFinset.2 (Finset.mem_filter.1 hx).2
  have hcz_mono : ∀ (S : Set ℕ) {X Y : ℕ}, X ≤ Y → countZero S X ≤ countZero S Y := by
    intro S X Y hXY; unfold countZero
    refine Finset.card_le_card fun x hx ↦ ?_
    rcases Finset.mem_filter.1 hx with ⟨hxr, hxS⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 hxr; omega), hxS⟩
  -- For `r ∈ [1, h] \ I`, `C r` is finite so `L_r * countZero (C r) X` is bounded by a constant `Bfin`.
  have hfin_bdd : ∃ Bfin : ℕ, ∀ X : ℕ,
      ∑ r ∈ (Finset.Icc 1 h) \ I, L_at r * countZero (C r) X ≤ Bfin := by
    have hbound : ∀ r ∈ (Finset.Icc 1 h) \ I, ∃ M_r : ℕ, ∀ X, countZero (C r) X ≤ M_r := by
      intro r hr
      have hnotinf : ¬ (D r).Infinite := by
        intro hinf
        exact (Finset.mem_sdiff.1 hr).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hr).1, hinf⟩)
      have hCfin : (C r).Finite := (Set.not_infinite.1 hnotinf).insert 0
      exact ⟨hCfin.toFinset.card, fun X ↦ hcz_le_fin hCfin X⟩
    choose Mf hMf using hbound
    refine ⟨∑ r ∈ (Finset.Icc 1 h) \ I, L_at r * (if hr : r ∈ (Finset.Icc 1 h) \ I then Mf r hr else 0),
      fun X ↦ Finset.sum_le_sum fun r hr ↦ ?_⟩
    simp only [dif_pos hr]
    exact Nat.mul_le_mul_left _ (hMf r hr X)
  obtain ⟨Bfin, hBfin⟩ := hfin_bdd
  -- For all `X ≥ 2 * Nstart + 2 * Bfin + 10`, `2 * X ≤ ∑_{r ∈ I} L_r * countZero (C r) X`.
  have hsum_I_ev : ∀ᶠ X in atTop,
      2 * X ≤ ∑ r ∈ I, L_at r * countZero (C r) X := by
    filter_upwards [eventually_ge_atTop (2 * Nstart + 2 * Bfin + 10)] with X hX
    let N := X / 2
    have hNge : Nstart ≤ N := by omega
    have h2NleX : 2 * N ≤ X := by omega
    have h6N := hsum_even N hNge
    have hmono : ∑ r ∈ Finset.Icc 1 h, L_at r * countZero (C r) (2 * N) ≤
        ∑ r ∈ Finset.Icc 1 h, L_at r * countZero (C r) X :=
      Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (hcz_mono (C r) h2NleX)
    have hsplit := Finset.sum_sdiff (s₁ := I) (s₂ := Finset.Icc 1 h)
      (f := fun r ↦ L_at r * countZero (C r) X) (Finset.filter_subset _ _)
    have hB := hBfin X
    omega
  -- `I` must be nonempty!
  have hI_ne : I.Nonempty := by
    by_contra hIe
    rw [Finset.not_nonempty_iff_eq_empty] at hIe
    obtain ⟨X, hX1, hX2⟩ := (hsum_I_ev.and (eventually_ge_atTop 1)).exists
    simp [hIe] at hX1
    omega
  -- Sort `I` in strictly decreasing order, and expand each `r ∈ I` with multiplicity `L_at r`.
  let Ilist : List ℕ := (I.sort (· ≥ ·)).flatMap (fun r ↦ List.replicate (L_at r) r)
  let m : ℕ := Ilist.length
  let rSeq : Fin m → ℕ := fun idx ↦ Ilist.get idx
  have hlist_sum_flat : ∀ (L : List ℕ) (f : ℕ → ℕ),
      ((L.flatMap (fun r ↦ List.replicate (L_at r) r)).map f).sum =
        (L.map (fun r ↦ L_at r * f r)).sum := by
    intro L f; induction L with
    | nil => simp
    | cons hd tl ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, ih]
  have hlist_sort_sum : ∀ (f : ℕ → ℕ), ((I.sort (· ≥ ·)).map f).sum = ∑ r ∈ I, f r := by
    intro f
    have h1 : (I.sort (· ≥ ·) : Multiset ℕ) = I.val := Finset.sort_eq I (· ≥ ·)
    rw [← Multiset.sum_coe, ← Multiset.map_coe, h1]
    rfl
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨r0, hr0⟩ := hI_ne
    have hr0_Icc := (Finset.mem_filter.1 hr0).1
    have hL8 := hL_ge8 r0 (Finset.mem_Icc.1 hr0_Icc).1 (Finset.mem_Icc.1 hr0_Icc).2
    have hlen : L_at r0 ≤ m := by
      have hm_eq : m = ∑ r ∈ I, L_at r := by
        have h1 : m = (Ilist.map (fun _ ↦ 1)).sum := by simp [m]
        rw [h1]
        dsimp [Ilist]
        rw [hlist_sum_flat, hlist_sort_sum]
        simp
      rw [hm_eq]
      exact Finset.single_le_sum (f := L_at) (fun _ _ ↦ Nat.zero_le _) hr0
    omega
  -- Sum of `countZero (C (rSeq idx)) X` equals `∑ r ∈ I, L_at r * countZero (C r) X`.
  have hsum_flat : ∀ X, ∑ idx : Fin m, countZero (C (rSeq idx)) X =
      ∑ r ∈ I, L_at r * countZero (C r) X := by
    intro X
    have h1 : ∑ idx : Fin m, countZero (C (rSeq idx)) X =
        (Ilist.map (fun r ↦ countZero (C r) X)).sum := by
      rw [← List.sum_ofFn (f := fun idx : Fin m ↦ countZero (C (rSeq idx)) X)]
      congr 1
      apply List.ext_getElem
      · simp [m]
      · intro i hi1 hi2; simp [rSeq]
    rw [h1]
    dsimp [Ilist]
    rw [hlist_sum_flat, hlist_sort_sum]
  -- Apply Kneser's Asymptotic Theorem!
  have hKneser_dens : ∀ᶠ X in atTop, 2 * X ≤ ∑ idx : Fin m, countZero (C (rSeq idx)) X := by
    filter_upwards [hsum_I_ev] with X hX
    rwa [hsum_flat X]
  obtain ⟨g, N₀, a, hg1, hN₀1, hag, hAP⟩ :=
    kneser_supercritical_ap hm_ge2 (fun idx ↦ C (rSeq idx)) (fun _ ↦ Or.inl rfl) hKneser_dens
  -- Check that `rSeq` is antitone (`j ≤ k → rSeq k ≤ rSeq j`) and every `rSeq k ∈ I`.
  have hrSeq_mem : ∀ idx : Fin m, rSeq idx ∈ I := by
    intro idx
    have hmem : rSeq idx ∈ Ilist := List.get_mem _ _
    rcases List.mem_flatMap.1 hmem with ⟨r, hr, hrep⟩
    rw [List.eq_of_mem_replicate hrep]
    exact (Finset.mem_sort _).1 hr
  have hrSeq_antitone : Antitone rSeq := by
    -- `Ilist` is sorted by `(· ≥ ·)` because `I.sort (· ≥ ·)` is sorted by `(· ≥ ·)`.
    have hsorted : Ilist.Pairwise (· ≥ ·) := by
      dsimp [Ilist]
      rw [List.pairwise_flatMap]
      refine ⟨fun r _ ↦ List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
      refine (Finset.pairwise_sort I (· ≥ ·)).imp fun {r₁ r₂} hge ↦ ?_
      intro x hx y hy
      rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
      exact hge
    intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.1 hsorted j k hlt
  -- Count occurrences of any `r` in `Ilist` is `L_at r` (for `r ∈ I`).
  have hcount_r : ∀ r ∈ I, (Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)).card = L_at r := by
    intro r hr
    -- Rewrite card of filter on `Fin m` as `Ilist.count r` via `List.count_eq_length_filter`
    have hcard_eq_sum : (Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)).card =
        ∑ idx : Fin m, if rSeq idx = r then 1 else 0 := by
      simp [Finset.sum_boole]
    have hsum_eq_list : (∑ idx : Fin m, if rSeq idx = r then 1 else 0) =
        (Ilist.map (fun x ↦ if x = r then 1 else 0)).sum := by
      rw [← List.sum_ofFn (f := fun idx : Fin m ↦ if rSeq idx = r then 1 else 0)]
      congr 1
      apply List.ext_getElem
      · simp [m]
      · intro i hi1 hi2; simp [rSeq]
    rw [hcard_eq_sum, hsum_eq_list]
    dsimp [Ilist]
    rw [hlist_sum_flat, hlist_sort_sum]
    have hsimp : ∑ r' ∈ I, L_at r' * (if r' = r then 1 else 0) =
        ∑ r' ∈ I, if r' = r then L_at r' else 0 :=
      Finset.sum_congr rfl fun r' _ ↦ by split_ifs <;> simp
    rw [hsimp, Finset.sum_ite_eq' I r L_at, if_pos hr]
  refine ⟨g, N₀, a, hg1, hN₀1, hag, fun F hF n hn hmod ↦ ?_⟩
  obtain ⟨d, hdC, hdsum⟩ := hAP n hn hmod
  -- Verify budget hypothesis `hQ` for `greedy_disjoint_select`!
  have hQ_budget : ∀ k : Fin m,
      F.card + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1), 2 * rSeq j < Q_at (rSeq k) := by
    intro k
    have hkI := hrSeq_mem k
    have hkIcc := (Finset.mem_filter.1 hkI).1
    have hk1 : 1 ≤ rSeq k := (Finset.mem_Icc.1 hkIcc).1
    have hkh : rSeq k ≤ h := (Finset.mem_Icc.1 hkIcc).2
    rw [hQ_eq (rSeq k) hk1 hkh]
    -- Split `{j | j < k}` into `{j | j < k ∧ rSeq j > rSeq k}` and `{j | j < k ∧ rSeq j = rSeq k}`!
    let Slt := Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1)
    let Sgt := Slt.filter (fun j ↦ rSeq k < rSeq j)
    let Seq := Slt.filter (fun j ↦ rSeq j = rSeq k)
    have hsplit : Slt = Sgt ∪ Seq := by
      ext j
      simp only [Sgt, Seq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        have hge : rSeq k ≤ rSeq j := hrSeq_antitone (Nat.le_of_lt (Finset.mem_filter.1 hj).2)
        rcases eq_or_lt_of_le hge with hEq | hLt
        · exact Or.inr ⟨hj, hEq.symm⟩
        · exact Or.inl ⟨hj, hLt⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdisj : Disjoint Sgt Seq := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    have hsum_split : ∑ j ∈ Slt, 2 * rSeq j = (∑ j ∈ Sgt, 2 * rSeq j) + ∑ j ∈ Seq, 2 * rSeq j := by
      rw [hsplit, Finset.sum_union hdisj]
    have hSeq_le : ∑ j ∈ Seq, 2 * rSeq j ≤ 2 * rSeq k * (L_at (rSeq k) - 1) := by
      have hcard_lt : Seq.card < L_at (rSeq k) := by
        have hssub : Seq ⊂ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = rSeq k) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, ?_⟩
            simp [Seq, Slt]
          · intro j hj
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
        have := Finset.card_lt_card hssub
        rwa [hcount_r (rSeq k) hkI] at this
      calc ∑ j ∈ Seq, 2 * rSeq j
          = ∑ _j ∈ Seq, 2 * rSeq k := Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
        _ = Seq.card * (2 * rSeq k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (L_at (rSeq k) - 1) * (2 * rSeq k) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * rSeq k * (L_at (rSeq k) - 1) := by ring
    have hSgt_le : ∑ j ∈ Sgt, 2 * rSeq j ≤ ∑ r ∈ Finset.Icc (rSeq k + 1) h, 2 * r * L_at r := by
      -- Partition `Sgt` by fiber `rSeq j = r` over `r ∈ I.filter (· > rSeq k)`
      have hfib : Sgt ⊆ (I.filter (fun r ↦ rSeq k < r)).biUnion
          (fun r ↦ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)) := by
        intro j hj
        exact Finset.mem_biUnion.2 ⟨rSeq j, Finset.mem_filter.2 ⟨hrSeq_mem j, (Finset.mem_filter.1 hj).2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      calc ∑ j ∈ Sgt, 2 * rSeq j
          ≤ ∑ j ∈ (I.filter (fun r ↦ rSeq k < r)).biUnion
              (fun r ↦ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)), 2 * rSeq j :=
            Finset.sum_le_sum_of_subset hfib
        _ = ∑ r ∈ I.filter (fun r ↦ rSeq k < r),
              ∑ j ∈ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r), 2 * rSeq j := by
            rw [Finset.sum_biUnion]
            intro r₁ _ r₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro j h1 h2
            exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        _ = ∑ r ∈ I.filter (fun r ↦ rSeq k < r), 2 * r * L_at r := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrI := (Finset.mem_filter.1 hr).1
            calc ∑ j ∈ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r), 2 * rSeq j
                = ∑ _j ∈ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r), 2 * r :=
                  Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
              _ = (Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)).card * (2 * r) := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ = 2 * r * L_at r := by rw [hcount_r r hrI]; ring
        _ ≤ ∑ r ∈ Finset.Icc (rSeq k + 1) h, 2 * r * L_at r := by
            refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
            rcases Finset.mem_filter.1 hr with ⟨hrI, hrgt⟩
            have hrIcc := (Finset.mem_filter.1 hrI).1
            exact Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hrIcc).2⟩
    change F.card + ∑ j ∈ Slt, 2 * rSeq j < _
    omega
  obtain ⟨U, hUA, hUcard, hUsum, hUdisj⟩ :=
    greedy_disjoint_select rSeq (fun k ↦ Q_at (rSeq k)) d F hdC hQ_budget
  let Uall : Finset ℕ := Finset.univ.biUnion U
  refine ⟨Uall, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_biUnion.1 ha with ⟨k, _, hak⟩
    exact ⟨(hUA k a hak).1, (hUA k a hak).2⟩
  · calc Uall.card ≤ ∑ k : Fin m, (U k).card := Finset.card_biUnion_le
      _ ≤ ∑ k : Fin m, 2 * rSeq k := Finset.sum_le_sum fun k _ ↦ hUcard k
      _ = ∑ r ∈ I, 2 * r * L_at r := by
          have hpart : (Finset.univ : Finset (Fin m)) =
              I.biUnion (fun r ↦ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)) := by
            ext idx; simp [hrSeq_mem idx]
          rw [hpart, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            calc ∑ idx ∈ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r), 2 * rSeq idx
                = ∑ _idx ∈ Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r), 2 * r :=
                  Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.1 hidx).2]
              _ = (Finset.univ.filter (fun idx : Fin m ↦ rSeq idx = r)).card * (2 * r) := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ = 2 * r * L_at r := by rw [hcount_r r hr]; ring
          · intro r₁ _ r₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro idx h1 h2
            exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      _ ≤ K := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · rw [Finset.sum_biUnion (fun j _ k _ hne ↦ hUdisj j k hne)]
    simp_rw [hUsum]
    exact hdsum

end Lemma4

/-- **Lemma 4 of Chen–Yang–Zhao (`arXiv:2611.33191`)**:
If `lowerDens (R_h(A)) > 0` for some `h ≥ 1`, then for every `b ≥ 0`, there exist
`K, g, N₀ ≥ 1` and `a < g` (independent of `F`) such that for every finite `F ⊆ A` with
`|F| ≤ b` and every `n ≥ N₀` with `n % g = a`, `n ∈ R_K(A \ F)`. -/
theorem lemma4_exists_ap_sdiff {A : Set ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hdens : 0 < lowerDens (restrictedSumSet A h)) (b : ℕ) :
    ∃ (K g N₀ a : ℕ), 1 ≤ K ∧ 1 ≤ g ∧ 1 ≤ N₀ ∧ a < g ∧
      ∀ F : Finset ℕ, F.card ≤ b →
        ∀ n ≥ N₀, n % g = a → n ∈ restrictedSumSet (A \ (F : Set ℕ)) K := by
  obtain ⟨K, hK, hA⟩ := lemma4_uniform hh hdens b
  obtain ⟨g, N₀, a, h1, h2, h3, h4⟩ := hA A le_rfl
  exact ⟨K, g, N₀, a, hK, h1, h2, h3, h4⟩

/-- Assembly step: if `R_K(A \ F)` contains a fixed residue class modulo `g` from some point on
whenever `|F| ≤ H`, and `H` distinct elements of `A` reach every class modulo `g`, then every
large integer is a sum of at most `K + H` distinct elements of `A`. -/
theorem hasRestrictedOrder_of_ap {A : Set ℕ} {K H g N₀ a : ℕ} (hg1 : 1 ≤ g) (hag : a < g)
    (hH : ∀ r : ℕ, r < g → ∃ n ∈ restrictedSumSet A H, n % g = r)
    (hAP : ∀ F : Finset ℕ, F.card ≤ H →
      ∀ n ≥ N₀, n % g = a → n ∈ restrictedSumSet (A \ (F : Set ℕ)) K) :
    HasRestrictedOrder A (K + H) := by
  classical
  -- For each `v ∈ Fin g`, pick `E_v ⊆ A` with `|E_v| ≤ H` and `∑ E_v ≡ (v + g - a) (mod g)`.
  have hEv_ex : ∀ v : Fin g, ∃ E : Finset ℕ, (∀ u ∈ E, u ∈ A) ∧ E.card ≤ H ∧
      ((∑ u ∈ E, u) + a) % g = v.1 := by
    intro v
    let target := (v.1 + g - a % g) % g
    have htarget : target < g := Nat.mod_lt _ hg1
    obtain ⟨n, ⟨E, hEA, hEcard, hEsum⟩, hmod⟩ := hH target htarget
    refine ⟨E, hEA, hEcard, ?_⟩
    rw [hEsum]
    have h1 : (n + a) % g = (target + a % g) % g := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    rw [h1]
    dsimp [target]
    rw [Nat.mod_add_mod]
    have h2 : a % g ≤ g := (Nat.mod_lt a hg1).le
    have h3 : v.1 + g - a % g + a % g = v.1 + g := Nat.sub_add_cancel (by omega)
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
  let E : Fin g → Finset ℕ := fun v ↦ Classical.choose (hEv_ex v)
  have hEA : ∀ v, ∀ u ∈ E v, u ∈ A := fun v ↦ (Classical.choose_spec (hEv_ex v)).1
  have hEcard : ∀ v, (E v).card ≤ H := fun v ↦ (Classical.choose_spec (hEv_ex v)).2.1
  have hEmod : ∀ v, ((∑ u ∈ E v, u) + a) % g = v.1 := fun v ↦ (Classical.choose_spec (hEv_ex v)).2.2
  let eVal (v : Fin g) : ℕ := ∑ u ∈ E v, u
  let M : ℕ := N₀ + (Finset.univ : Finset (Fin g)).sup eVal
  refine eventually_atTop.2 ⟨M, fun n hn ↦ ?_⟩
  let v : Fin g := ⟨n % g, Nat.mod_lt n hg1⟩
  have hev_le : eVal v ≤ (Finset.univ : Finset (Fin g)).sup eVal :=
    Finset.le_sup (Finset.mem_univ v)
  have hdiff_ge : N₀ ≤ n - eVal v := by dsimp [M] at hn; omega
  have hdiff_mod : (n - eVal v) % g = a := by
    have : NeZero g := ⟨by omega⟩
    have hle : eVal v ≤ n := by dsimp [M] at hn; omega
    have h1 : ((eVal v + a : ℕ) : ZMod g) = (n : ZMod g) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ g).2
      rw [Nat.ModEq, hEmod v]
    have h2 : ((n - eVal v : ℕ) : ZMod g) = (a : ZMod g) := by
      have hcast : ((n - eVal v : ℕ) : ZMod g) + (eVal v : ZMod g) = (n : ZMod g) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hle]
      rw [Nat.cast_add] at h1
      linear_combination hcast - h1
    have h3 := (ZMod.natCast_eq_natCast_iff (n - eVal v) a g).1 h2
    rw [Nat.ModEq] at h3
    rwa [Nat.mod_eq_of_lt hag] at h3
  obtain ⟨U, hUmem, hUcard, hUsum⟩ := hAP (E v) (hEcard v) (n - eVal v) hdiff_ge hdiff_mod
  have hdisj : Disjoint U (E v) := by
    rw [Finset.disjoint_left]
    intro u huU huE
    exact (hUmem u huU).2 (Finset.mem_coe.2 huE)
  refine ⟨U ∪ E v, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.1 hu with h1 | h2
    · exact (hUmem u h1).1
    · exact hEA v u h2
  · calc (U ∪ E v).card ≤ U.card + (E v).card := Finset.card_union_le _ _
      _ ≤ K + H := Nat.add_le_add hUcard (hEcard v)
  · rw [Finset.sum_union hdisj, hUsum]
    change (n - eVal v) + eVal v = n
    exact Nat.sub_add_cancel (by dsimp [M] at hn; omega)

end Erdos338
