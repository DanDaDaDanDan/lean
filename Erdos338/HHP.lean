import Erdos338.Defs

/-!
# Positive Lower Density of Restricted Sumsets (Hegyvári–Hennecart–Plagne 2003, Theorem 4)

Clean-room formalization of Lemma 2 of Chen–Yang–Zhao (`arXiv:2611.33191`):
if `A ⊆ ℕ` is an asymptotic additive basis of order `h ≥ 1` (`HasOrder A h`),
then the restricted sumset `R_h(A)` has strictly positive lower asymptotic density.
-/

namespace Erdos338

open Filter Function
open scoped BigOperators

section ForbiddenPair

/-- Sums `v b + x` over all `b` and `x ∈ X`. -/
private noncomputable def allPairSums {β : Type*} [Fintype β]
    (v : β → ℕ) (X : Finset ℕ) : Finset ℕ := by
  classical
  exact Finset.univ.biUnion fun b ↦ X.image fun x ↦ v b + x

/-- Sums `v b + x` avoiding a forbidden set `forb b` of size at most `k`. -/
private noncomputable def goodPairSums {β : Type*} [Fintype β]
    (v : β → ℕ) (X : Finset ℕ) (forb : β → Finset ℕ) : Finset ℕ := by
  classical
  exact Finset.univ.biUnion fun b ↦ (X \ forb b).image fun x ↦ v b + x

/-- Elementary forbidden-pair counting bound: avoiding at most `k` partners per base `v b`
loses at most a factor `1 + k * (k + 1)` in sumset cardinality once `|X| ≥ k + 1`. -/
private lemma card_allPairSums_le {β : Type*} [Fintype β]
    (v : β → ℕ) (hv : Injective v) (X : Finset ℕ) (forb : β → Finset ℕ) (k : ℕ)
    (hforb : ∀ b, (forb b).card ≤ k) (hX : k + 1 ≤ X.card) :
    (allPairSums v X).card ≤ (1 + k * (k + 1)) * (goodPairSums v X forb).card := by
  classical
  let bad : Finset ℕ := Finset.univ.biUnion fun b ↦ (forb b).image fun x ↦ v b + x
  have hcov : allPairSums v X ⊆ goodPairSums v X forb ∪ bad := by
    intro y hy
    rcases Finset.mem_biUnion.1 hy with ⟨b, _, hyb⟩
    rcases Finset.mem_image.1 hyb with ⟨x, hxX, rfl⟩
    by_cases hxf : x ∈ forb b
    · exact Finset.mem_union_right _ <| Finset.mem_biUnion.2
        ⟨b, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hxf, rfl⟩⟩
    · exact Finset.mem_union_left _ <| Finset.mem_biUnion.2
        ⟨b, Finset.mem_univ _, Finset.mem_image.2 ⟨x, Finset.mem_sdiff.2 ⟨hxX, hxf⟩, rfl⟩⟩
  have hbad : bad.card ≤ Fintype.card β * k := by
    refine (Finset.card_biUnion_le_card_mul _ _ k fun b _ ↦ ?_).trans (by simp)
    exact Finset.card_image_le.trans (hforb b)
  obtain ⟨T, hTX, hTcard⟩ := Finset.exists_subset_card_eq hX
  let avoid (t : ℕ) : Finset β := Finset.univ.filter fun b ↦ t ∉ forb b
  have hβ_cov : (Finset.univ : Finset β) ⊆ T.biUnion avoid := by
    intro b _
    have hnot : ¬ T ⊆ forb b := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hTcard] at this
      have := this.trans (hforb b)
      omega
    obtain ⟨t, htT, htF⟩ := Finset.not_subset.1 hnot
    exact Finset.mem_biUnion.2 ⟨t, htT, Finset.mem_filter.2 ⟨Finset.mem_univ _, htF⟩⟩
  have havoid_le : ∀ t ∈ T, (avoid t).card ≤ (goodPairSums v X forb).card := by
    intro t htT
    let img : Finset ℕ := (avoid t).image fun b ↦ v b + t
    have himg_sub : img ⊆ goodPairSums v X forb := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
      have htF : t ∉ forb b := (Finset.mem_filter.1 hb).2
      exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
        Finset.mem_image.2 ⟨t, Finset.mem_sdiff.2 ⟨hTX htT, htF⟩, rfl⟩⟩
    have hinj : Set.InjOn (fun b : β ↦ v b + t) (avoid t : Set β) := by
      intro a _ b _ hab
      exact hv (Nat.add_right_cancel hab)
    calc (avoid t).card = img.card := (Finset.card_image_iff.2 hinj).symm
      _ ≤ (goodPairSums v X forb).card := Finset.card_le_card himg_sub
  have hβ_le : Fintype.card β ≤ (k + 1) * (goodPairSums v X forb).card := by
    calc Fintype.card β = (Finset.univ : Finset β).card := by simp
      _ ≤ (T.biUnion avoid).card := Finset.card_le_card hβ_cov
      _ ≤ T.card * (goodPairSums v X forb).card := Finset.card_biUnion_le_card_mul _ _ _ havoid_le
      _ = (k + 1) * (goodPairSums v X forb).card := by rw [hTcard]
  calc (allPairSums v X).card
      ≤ (goodPairSums v X forb ∪ bad).card := Finset.card_le_card hcov
    _ ≤ (goodPairSums v X forb).card + bad.card := Finset.card_union_le _ _
    _ ≤ (goodPairSums v X forb).card + Fintype.card β * k := Nat.add_le_add_left hbad _
    _ ≤ (goodPairSums v X forb).card + ((k + 1) * (goodPairSums v X forb).card) * k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right k hβ_le) _
    _ = (1 + k * (k + 1)) * (goodPairSums v X forb).card := by ring

end ForbiddenPair

section PatternIsolation

/-- Equality pattern on `r` coordinates. -/
private abbrev Pattern (r : ℕ) := Fin r → Fin r → Bool

/-- Sums of `r`-tuples from `B` matching equality pattern `p`. -/
private def patSums (r : ℕ) (B : Set ℕ) (p : Pattern r) : Set ℕ :=
  {n | ∃ f : Fin r → ℕ, (∀ i, f i ∈ B) ∧ (∀ a b, f a = f b ↔ p a b = true) ∧ ∑ i, f i = n}

/-- Sums of `r` pairwise distinct elements of `B`. -/
private def exactDistinctSums (r : ℕ) (B : Set ℕ) : Set ℕ :=
  {n | ∃ f : Fin r → ℕ, Injective f ∧ (∀ i, f i ∈ B) ∧ ∑ i, f i = n}

/-- Sums of `r` elements of `B` with repetition allowed. -/
private def exactSums (r : ℕ) (B : Set ℕ) : Set ℕ :=
  {n | ∃ f : Fin r → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = n}

private noncomputable def pref (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (· ∈ S)

private lemma mem_pref {S : Set ℕ} {N n : ℕ} : n ∈ pref S N ↔ n ∈ S ∧ n < N := by
  simp [pref, and_comm]

private lemma pref_mono_set {S T : Set ℕ} (h : S ⊆ T) (N : ℕ) : pref S N ⊆ pref T N :=
  fun _ hn ↦ mem_pref.2 ⟨h (mem_pref.1 hn).1, (mem_pref.1 hn).2⟩

private lemma pref_mono_bound (S : Set ℕ) {M N : ℕ} (h : M ≤ N) : pref S M ⊆ pref S N :=
  fun _ hn ↦ mem_pref.2 ⟨(mem_pref.1 hn).1, (mem_pref.1 hn).2.trans_le h⟩

/-- Modify pattern `p` so every index in `s` is forced unequal to all other indices. -/
private def isolate {r : ℕ} (p : Pattern r) (s : Finset (Fin r)) : Pattern r :=
  fun a b ↦ if a ∈ s ∨ b ∈ s then decide (a = b) else p a b

private lemma isolate_empty {r : ℕ} (p : Pattern r) : isolate p ∅ = p := by
  funext a b; simp [isolate]

private lemma isolate_insert {r : ℕ} (p : Pattern r) (s : Finset (Fin r)) (i : Fin r) :
    isolate (isolate p s) {i} = isolate p (insert i s) := by
  funext a b
  simp only [isolate, Finset.mem_singleton, Finset.mem_insert]
  split_ifs <;> simp_all

private lemma patSums_isolate_univ {r : ℕ} {B : Set ℕ} (p : Pattern r) :
    patSums r B (isolate p Finset.univ) ⊆ exactDistinctSums r B := by
  rintro n ⟨f, hfB, hfp, hsum⟩
  refine ⟨f, fun a b hab ↦ ?_, hfB, hsum⟩
  have := (hfp a b).1 hab
  simpa [isolate] using this

private lemma update_pattern {r : ℕ} {p : Pattern r} {f : Fin r → ℕ}
    (hfp : ∀ a b, f a = f b ↔ p a b = true) (i : Fin r) {x : ℕ}
    (hx : x ∉ Finset.univ.image f) :
    ∀ a b, update f i x a = update f i x b ↔ isolate p {i} a b = true := by
  intro a b
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst a; subst b; simp [isolate]
  · subst a
    have hne : x ≠ f b := fun h ↦ hx (Finset.mem_image.2 ⟨b, Finset.mem_univ _, h.symm⟩)
    simp [isolate, hb, Ne.symm hb, hne]
  · subst b
    have hne : f a ≠ x := fun h ↦ hx (Finset.mem_image.2 ⟨a, Finset.mem_univ _, h⟩)
    simp [isolate, ha, hne]
  · simp [isolate, ha, hb, hfp a b]

private lemma sum_update_eq {r : ℕ} (f : Fin r → ℕ) (i : Fin r) (x : ℕ) :
    ∑ j, update f i x j = (∑ j ∈ Finset.univ.erase i, f j) + x := by
  rw [← Finset.sum_erase_add Finset.univ (update f i x) (Finset.mem_univ i)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Function.update, Finset.ne_of_mem_erase hj]
  · simp

private lemma patSums_step {r N : ℕ} {B : Set ℕ} (p : Pattern r) (i : Fin r)
    (hB : r + 1 ≤ (pref B N).card) :
    (pref (patSums r B p) N).card ≤
      (1 + r * (r + 1)) * (pref (patSums r B (isolate p {i})) (2 * N)).card := by
  classical
  let P := pref (patSums r B p) N
  have hex : ∀ n : {n // n ∈ P}, ∃ f : Fin r → ℕ,
      (∀ j, f j ∈ B) ∧ (∀ a b, f a = f b ↔ p a b = true) ∧ ∑ j, f j = n.1 :=
    fun n ↦ (mem_pref.1 n.2).1
  let w : {n // n ∈ P} → Fin r → ℕ := fun n ↦ Classical.choose (hex n)
  have hw : ∀ n, (∀ j, w n j ∈ B) ∧ (∀ a b, w n a = w n b ↔ p a b = true) ∧ ∑ j, w n j = n.1 :=
    fun n ↦ Classical.choose_spec (hex n)
  have hw_lt : ∀ n j, w n j < N := fun n j ↦ by
    have hle : w n j ≤ n.1 := by
      rw [← (hw n).2.2]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact hle.trans_lt (mem_pref.1 n.2).2
  let base : {n // n ∈ P} → ℕ := fun n ↦ ∑ j ∈ Finset.univ.erase i, w n j
  have hbase_add : ∀ n, base n + w n i = n.1 := fun n ↦ by
    dsimp [base]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), (hw n).2.2]
  let Bases : Finset ℕ := Finset.univ.image base
  have hsrc : ∀ b : {b // b ∈ Bases}, ∃ n : {n // n ∈ P}, base n = b.1 :=
    fun b ↦ by simpa [Bases] using b.2
  let src : {b // b ∈ Bases} → {n // n ∈ P} := fun b ↦ Classical.choose (hsrc b)
  have hsrc_eq : ∀ b, base (src b) = b.1 := fun b ↦ Classical.choose_spec (hsrc b)
  let X := pref B N
  let forb : {b // b ∈ Bases} → Finset ℕ := fun b ↦ Finset.univ.image (w (src b))
  have hforb : ∀ b, (forb b).card ≤ r := fun b ↦ by
    simpa [forb] using (Finset.card_image_le : (Finset.univ.image (w (src b))).card ≤ Finset.univ.card)
  have hP_sub : P ⊆ allPairSums (fun b : {b // b ∈ Bases} ↦ b.1) X := by
    intro n hn
    let ns : {n // n ∈ P} := ⟨n, hn⟩
    let b : {b // b ∈ Bases} := ⟨base ns, Finset.mem_image.2 ⟨ns, Finset.mem_univ _, rfl⟩⟩
    exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image.2
      ⟨w ns i, mem_pref.2 ⟨(hw ns).1 i, hw_lt ns i⟩, hbase_add ns⟩⟩
  have hgood_sub : goodPairSums (fun b : {b // b ∈ Bases} ↦ b.1) X forb ⊆
      pref (patSums r B (isolate p {i})) (2 * N) := by
    intro y hy
    rcases Finset.mem_biUnion.1 hy with ⟨b, _, hyb⟩
    rcases Finset.mem_image.1 hyb with ⟨x, hx, rfl⟩
    have hxX : x ∈ X := (Finset.mem_sdiff.1 hx).1
    have hxF : x ∉ forb b := (Finset.mem_sdiff.1 hx).2
    let f' := update (w (src b)) i x
    have hf'B : ∀ j, f' j ∈ B := fun j ↦ by
      by_cases hji : j = i
      · subst j; simpa [f'] using (mem_pref.1 hxX).1
      · simpa [f', Function.update, hji] using (hw (src b)).1 j
    have hf'pat : ∀ a c, f' a = f' c ↔ isolate p {i} a c = true :=
      update_pattern (hw (src b)).2.1 i (by simpa [forb] using hxF)
    have hf'sum : ∑ j, f' j = b.1 + x := by
      dsimp [f']
      rw [sum_update_eq]
      change base (src b) + x = b.1 + x
      rw [hsrc_eq b]
    have hb_lt : b.1 < N := by
      rw [← hsrc_eq b]
      exact (Nat.le_add_right _ _).trans_lt ((hbase_add (src b)) ▸ (mem_pref.1 (src b).2).2)
    exact mem_pref.2 ⟨⟨f', hf'B, hf'pat, hf'sum⟩, by
      dsimp; have hx_lt := (mem_pref.1 hxX).2; omega⟩
  calc P.card
      ≤ (allPairSums (fun b : {b // b ∈ Bases} ↦ b.1) X).card := Finset.card_le_card hP_sub
    _ ≤ (1 + r * (r + 1)) * (goodPairSums (fun b : {b // b ∈ Bases} ↦ b.1) X forb).card :=
        card_allPairSums_le _ Subtype.val_injective X forb r hforb hB
    _ ≤ (1 + r * (r + 1)) * (pref (patSums r B (isolate p {i})) (2 * N)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hgood_sub)

private lemma patSums_isolate {r : ℕ} {B : Set ℕ} (p : Pattern r) (s : Finset (Fin r))
    {N : ℕ} (hB : r + 1 ≤ (pref B N).card) :
    (pref (patSums r B p) N).card ≤
      (1 + r * (r + 1)) ^ s.card * (pref (patSums r B (isolate p s)) (2 ^ s.card * N)).card := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty => simp [isolate_empty]
  | @insert i s hi ih =>
    have hpow : 1 ≤ 2 ^ s.card := Nat.one_le_pow _ _ (by omega)
    have hNM : N ≤ 2 ^ s.card * N := by simpa [mul_comm] using Nat.mul_le_mul_right N hpow
    have hB' : r + 1 ≤ (pref B (2 ^ s.card * N)).card :=
      hB.trans (Finset.card_le_card (pref_mono_bound B hNM))
    have hstep := patSums_step (B := B) (N := 2 ^ s.card * N) (isolate p s) i hB'
    calc (pref (patSums r B p) N).card
        ≤ (1 + r * (r + 1)) ^ s.card *
            (pref (patSums r B (isolate p s)) (2 ^ s.card * N)).card := ih hB
      _ ≤ (1 + r * (r + 1)) ^ s.card *
            ((1 + r * (r + 1)) *
              (pref (patSums r B (isolate (isolate p s) {i})) (2 * (2 ^ s.card * N))).card) :=
          Nat.mul_le_mul_left _ hstep
      _ = (1 + r * (r + 1)) ^ (insert i s).card *
            (pref (patSums r B (isolate p (insert i s))) (2 ^ (insert i s).card * N)).card := by
          rw [Finset.card_insert_of_notMem hi, isolate_insert]
          simp only [pow_succ]; ring_nf

private lemma exactSums_pref_le {r N : ℕ} {B : Set ℕ} (hB : r + 1 ≤ (pref B N).card) :
    (pref (exactSums r B) N).card ≤
      Fintype.card (Pattern r) * (1 + r * (r + 1)) ^ r *
        (pref (exactDistinctSums r B) (2 ^ r * N)).card := by
  classical
  let U : Finset ℕ := Finset.univ.biUnion fun p : Pattern r ↦ pref (patSums r B p) N
  have hsub : pref (exactSums r B) N ⊆ U := by
    intro n hn
    rcases (mem_pref.1 hn).1 with ⟨f, hfB, hsum⟩
    let p : Pattern r := fun a b ↦ decide (f a = f b)
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      mem_pref.2 ⟨⟨f, hfB, by simp [p], hsum⟩, (mem_pref.1 hn).2⟩⟩
  have hpat : ∀ p : Pattern r, (pref (patSums r B p) N).card ≤
      (1 + r * (r + 1)) ^ r * (pref (exactDistinctSums r B) (2 ^ r * N)).card := by
    intro p
    have h := patSums_isolate (B := B) p Finset.univ hB
    simpa using h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card
      (pref_mono_set (patSums_isolate_univ p) _)))
  calc (pref (exactSums r B) N).card
      ≤ U.card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card * ((1 + r * (r + 1)) ^ r *
          (pref (exactDistinctSums r B) (2 ^ r * N)).card) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun p _ ↦ hpat p)
    _ = Fintype.card (Pattern r) * (1 + r * (r + 1)) ^ r *
          (pref (exactDistinctSums r B) (2 ^ r * N)).card := by simp [mul_assoc]

end PatternIsolation

section MainHHP

/-- If `HasOrder A h`, then every sufficiently large `m` is an exact `h`-fold sum from `insert 0 A`. -/
private lemma hasOrder_exactSums_insert_zero {A : Set ℕ} {h : ℕ} (hA : HasOrder A h) :
    ∀ᶠ m in atTop, m ∈ exactSums h (insert 0 A) := by
  filter_upwards [hA] with m hm
  rcases hm with ⟨S, hSA, hScard, hSsum⟩
  let l := S.toList
  have hl_len : l.length ≤ h := by simpa [l] using hScard
  let f : Fin h → ℕ := fun i ↦ if hi : i.1 < l.length then l.get ⟨i.1, hi⟩ else 0
  refine ⟨f, fun i ↦ ?_, ?_⟩
  · dsimp [f]
    split_ifs with hi
    · exact Or.inr (hSA _ (Multiset.mem_toList.1 (List.get_mem l ⟨i.1, hi⟩)))
    · exact Or.inl rfl
  · have hsum_list : ∑ i : Fin h, f i = l.sum := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < l.length then l.get ⟨k, hk⟩ else 0)]
      have hsplit : Finset.range h = Finset.range l.length ∪ Finset.Ico l.length h := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range l.length) (Finset.Ico l.length h) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.Ico l.length h,
          (if hk : k < l.length then l.get ⟨k, hk⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hge : l.length ≤ k := (Finset.mem_Ico.1 hk).1
        simp [Nat.not_lt.2 hge]
      rw [hzero, add_zero]
      calc ∑ k ∈ Finset.range l.length, (if hk : k < l.length then l.get ⟨k, hk⟩ else 0)
          = ∑ j : Fin l.length, l.get j := by
              refine Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.1 hk⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact congrArg Fin.val h
              · intro j _; exact ⟨j.1, Finset.mem_range.2 j.2, Fin.ext rfl⟩
              · intro k hk; simp [Finset.mem_range.1 hk]
        _ = (List.ofFn (fun j : Fin l.length ↦ l.get j)).sum := (List.sum_ofFn).symm
        _ = l.sum := by rw [List.ofFn_get]
    rw [hsum_list, Multiset.sum_toList, hSsum]

/-- Every exact `h`-fold distinct sum from `insert 0 A` belongs to `R_h(A)` (by dropping `0`). -/
private lemma exactDistinctSums_insert_zero_subset {A : Set ℕ} {h : ℕ} :
    exactDistinctSums h (insert 0 A) ⊆ restrictedSumSet A h := by
  classical
  rintro n ⟨f, hfinj, hfB, hsum⟩
  let S : Finset ℕ := (Finset.univ.image f).erase 0
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
    rcases Finset.mem_image.1 (Finset.mem_erase.1 hx).2 with ⟨i, _, rfl⟩
    exact (hfB i).resolve_left hx0
  · calc S.card ≤ (Finset.univ.image f).card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_image_le
      _ = h := by simp
  · have hsum_er : ∑ x ∈ S, x = ∑ x ∈ Finset.univ.image f, x := by
      by_cases h0 : 0 ∈ Finset.univ.image f
      · have := Finset.sum_erase_add (Finset.univ.image f) (fun x ↦ x) h0
        simpa [S] using this
      · simp [S, Finset.erase_eq_of_notMem h0]
    calc ∑ x ∈ S, x = ∑ x ∈ Finset.univ.image f, x := hsum_er
      _ = ∑ i : Fin h, f i := Finset.sum_image (fun a _ b _ hab ↦ hfinj hab)
      _ = n := hsum

/-- An asymptotic basis of finite order is infinite. -/
private lemma infinite_insert_zero_of_hasOrder {A : Set ℕ} {h : ℕ} (hA : HasOrder A h) :
    (insert 0 A).Infinite := by
  intro hfin
  have hsum_fin : (exactSums h (insert 0 A)).Finite := by
    let F := hfin.toFinset
    refine ((Finset.univ : Finset (Fin h → F)).image (fun g ↦ ∑ i, (g i).1)).finite_toSet.subset ?_
    rintro n ⟨f, hfB, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i ↦ ⟨f i, hfin.mem_toFinset.2 (hfB i)⟩,
      Finset.mem_univ _, rfl⟩)
  obtain ⟨M, hM⟩ := hsum_fin.bddAbove
  obtain ⟨m, hm1, hm2⟩ := ((hasOrder_exactSums_insert_zero hA).and (eventually_gt_atTop M)).exists
  exact not_le_of_gt hm2 (hM hm1)

private lemma eventually_pref_ge {B : Set ℕ} (hB : B.Infinite) (k : ℕ) :
    ∀ᶠ N in atTop, k ≤ (pref B N).card := by
  obtain ⟨T, hTB, hTfin, hTcard⟩ := hB.exists_subset_ncard_eq k
  obtain ⟨M, hM⟩ := hTfin.bddAbove
  filter_upwards [eventually_ge_atTop (M + 1)] with N hN
  have hsub : hTfin.toFinset ⊆ pref B N := by
    intro x hx
    have hxT : x ∈ T := hTfin.mem_toFinset.1 hx
    exact mem_pref.2 ⟨hTB hxT, (Nat.lt_succ_of_le (hM hxT)).trans_le hN⟩
  calc k = hTfin.toFinset.card := by rw [← Set.ncard_eq_toFinset_card T hTfin, hTcard]
    _ ≤ (pref B N).card := Finset.card_le_card hsub

/-- **Uniform form of Lemma 2 (Hegyvári–Hennecart–Plagne 2003, Theorem 4)**: the lower
density of `R_h(A)` is bounded below by a positive constant depending only on `h`. -/
theorem hhp_lowerDens_uniform (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, HasOrder A h → c ≤ lowerDens (restrictedSumSet A h) := by
  classical
  have hc : 0 < 8 * 2 ^ h * (Fintype.card (Pattern h) * (1 + h * (h + 1)) ^ h) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos Fintype.card_pos (pow_pos (by omega) _))
  refine ⟨1 / ((8 * 2 ^ h * (Fintype.card (Pattern h) * (1 + h * (h + 1)) ^ h) : ℕ) : ℝ),
    div_pos one_pos (Nat.cast_pos.2 hc), fun A hA ↦ ?_⟩
  let B := insert 0 A
  let q : ℕ := 2 ^ h
  let K : ℕ := Fintype.card (Pattern h) * (1 + h * (h + 1)) ^ h
  have hq : 0 < q := pow_pos (by omega) _
  have hK : 0 < K := Nat.mul_pos Fintype.card_pos (pow_pos (by omega) _)
  have hBinf : B.Infinite := infinite_insert_zero_of_hasOrder hA
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_pref_ge hBinf (h + 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hasOrder_exactSums_insert_zero hA)
  let L : ℕ := max N₀ N₁
  let D : ℕ := 8 * q * K
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) hq) hK
  have hev : ∀ᶠ M in atTop,
      (1 : ℝ) / (D : ℝ) ≤ (countPos (restrictedSumSet A h) M : ℝ) / (M : ℝ) := by
    filter_upwards [eventually_ge_atTop ((2 * L + 2 * K + 4) * (2 * q))] with M hM
    let N : ℕ := M / (2 * q)
    have h2q : 0 < 2 * q := Nat.mul_pos (by omega) hq
    have hNge : 2 * L + 2 * K + 4 ≤ N := (Nat.le_div_iff_mul_le h2q).2 hM
    have hNge0 : N₀ ≤ N := (le_max_left N₀ N₁).trans (by omega)
    have hNge1 : N₁ ≤ N := (le_max_right N₀ N₁).trans (by omega)
    have hbasis : N - N₀ ≤ (pref (exactSums h B) N).card := by
      have hsub : Finset.Ico N₀ N ⊆ pref (exactSums h B) N := fun n hn ↦ by
        rcases Finset.mem_Ico.1 hn with ⟨h1, h2⟩
        exact mem_pref.2 ⟨hN₀ n h1, h2⟩
      simpa using Finset.card_le_card hsub
    have hstep := exactSums_pref_le (r := h) (N := N) (B := B) (hN₁ N hNge1)
    have hqNle : q * N ≤ M := by
      have h1 : 2 * q * N ≤ M := Nat.mul_div_le M (2 * q)
      have h2 : q * N ≤ 2 * q * N := Nat.mul_le_mul_right N (by omega)
      exact h2.trans h1
    have hcard_le : (pref (exactDistinctSums h B) (q * N)).card ≤
        countPos (restrictedSumSet A h) M + 1 := by
      have hsub : pref (exactDistinctSums h B) (q * N) ⊆
          insert 0 ((Finset.Icc 1 M).filter (· ∈ restrictedSumSet A h)) := by
        intro x hx
        rcases mem_pref.1 hx with ⟨hxE, hxlt⟩
        have hxR : x ∈ restrictedSumSet A h := exactDistinctSums_insert_zero_subset hxE
        by_cases hx0 : x = 0
        · subst hx0; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hxR⟩)
          · omega
          · exact (hxlt.trans_le hqNle).le
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hmain : N - N₀ ≤ K * (countPos (restrictedSumSet A h) M + 1) :=
      hbasis.trans (hstep.trans (Nat.mul_le_mul_left K hcard_le))
    have hc_pos : 1 ≤ countPos (restrictedSumSet A h) M := by
      by_contra hc0
      have hcz : countPos (restrictedSumSet A h) M = 0 := by omega
      rw [hcz, zero_add, mul_one] at hmain
      have : L + 2 * K + 4 ≤ N - N₀ := by omega
      omega
    have hmain2 : N - N₀ ≤ 2 * K * countPos (restrictedSumSet A h) M := by
      have h1 : countPos (restrictedSumSet A h) M + 1 ≤ 2 * countPos (restrictedSumSet A h) M := by
        omega
      calc N - N₀ ≤ K * (countPos (restrictedSumSet A h) M + 1) := hmain
        _ ≤ K * (2 * countPos (restrictedSumSet A h) M) := Nat.mul_le_mul_left K h1
        _ = 2 * K * countPos (restrictedSumSet A h) M := by ring
    have hMlt : M < (N + 1) * (2 * q) := (Nat.div_lt_iff_lt_mul h2q).1 (Nat.lt_succ_self N)
    have hNrel : N + 1 ≤ 2 * (N - N₀) := by omega
    have hMle : M ≤ D * countPos (restrictedSumSet A h) M := by
      calc M ≤ (N + 1) * (2 * q) := Nat.le_of_lt hMlt
        _ ≤ (2 * (N - N₀)) * (2 * q) := Nat.mul_le_mul_right _ hNrel
        _ = 4 * q * (N - N₀) := by ring
        _ ≤ 4 * q * (2 * K * countPos (restrictedSumSet A h) M) := Nat.mul_le_mul_left _ hmain2
        _ = D * countPos (restrictedSumSet A h) M := by dsimp [D]; ring
    have hpos_M : 0 < M := lt_of_lt_of_le (Nat.mul_pos (by omega) h2q) hM
    rw [div_le_div_iff₀ (Nat.cast_pos.2 hD) (Nat.cast_pos.2 hpos_M), one_mul]
    have hcast : (M : ℝ) ≤ (D : ℝ) * (countPos (restrictedSumSet A h) M : ℝ) := by
      exact_mod_cast hMle
    linarith
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ (countPos (restrictedSumSet A h) N : ℝ) / (N : ℝ)) := by
    refine isCoboundedUnder_ge_of_le (x := 1) atTop fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [countPos]
    · rw [div_le_one (Nat.cast_pos.2 hN)]
      exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 N) _).trans (by simp)
  exact le_liminf_of_le hcobdd hev

/-- **Lemma 2 (Hegyvári–Hennecart–Plagne 2003, Theorem 4)**:
If `A ⊆ ℕ` has finite ordinary order `h ≥ 1`, then `lowerDens (restrictedSumSet A h) > 0`. -/
theorem hhp_lowerDens_pos {A : Set ℕ} {h : ℕ} (_hh : 1 ≤ h) (hA : HasOrder A h) :
    0 < lowerDens (restrictedSumSet A h) := by
  obtain ⟨c, hc, hcA⟩ := hhp_lowerDens_uniform h
  exact hc.trans_le (hcA A hA)

end MainHHP

end Erdos338
