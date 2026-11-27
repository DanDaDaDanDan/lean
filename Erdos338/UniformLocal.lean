import Erdos338.Defs

/-!
# Section 3 of Chen–Yang–Zhao (`arXiv:2611.33191`): Locally Complete Implies Uniformly Locally Complete

Proves **Theorem 3** of Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao (November 2026):
if `A ⊆ ℕ` is an asymptotic additive basis of finite order (`HasOrder A h`) and
is locally complete (`∀ q ≥ 1, Σ(A) mod q = ZMod q`), then `A` is uniformly
locally complete (`∃ H, ∀ q ≥ 1, R_H(A) mod q = ZMod q`).
-/

namespace Erdos338

open Filter
open scoped BigOperators

section UniformLocalHelpers

/-- Residue classes modulo `q` containing infinitely many elements of `A`. -/
private def infResidues (A : Set ℕ) (q : ℕ) : Set (ZMod q) :=
  {r : ZMod q | {a ∈ A | (a : ZMod q) = r}.Infinite}

/-- `C_q = P_q ∪ {0}` in `ZMod q`. -/
private def zeroOrInfResidues (A : Set ℕ) (q : ℕ) : Set (ZMod q) :=
  insert 0 (infResidues A q)

/-- `j`-fold sumset of `C_q` in `ZMod q` (with repetition allowed). -/
private def jFoldC (A : Set ℕ) (q j : ℕ) : Set (ZMod q) :=
  {x : ZMod q | ∃ f : Fin j → ZMod q, (∀ i, f i ∈ zeroOrInfResidues A q) ∧ ∑ i, f i = x}

/-- Equation (23): if `q ∣ Q`, reducing `C_Q` modulo `q` lands inside `C_q`. -/
private lemma castHom_zeroOrInfResidues {A : Set ℕ} {q Q : ℕ} (hqQ : q ∣ Q)
    {r : ZMod Q} (hr : r ∈ zeroOrInfResidues A Q) :
    ZMod.castHom hqQ (ZMod q) r ∈ zeroOrInfResidues A q := by
  rcases hr with rfl | hinf
  · exact Or.inl (map_zero _)
  · right
    refine hinf.mono ?_
    rintro a ⟨haA, har⟩
    refine ⟨haA, ?_⟩
    rw [← har]
    simp

/-- Reduction of `u + j C_Q` modulo `q` lands inside `u + j C_q` when `q ∣ Q`. -/
private lemma castHom_add_jFoldC {A : Set ℕ} {q Q j u : ℕ} (hqQ : q ∣ Q)
    {r : ZMod Q} (hr : r - (u : ZMod Q) ∈ jFoldC A Q j) :
    ZMod.castHom hqQ (ZMod q) r - (u : ZMod q) ∈ jFoldC A q j := by
  rcases hr with ⟨f, hf, hsum⟩
  refine ⟨fun i ↦ ZMod.castHom hqQ (ZMod q) (f i),
    fun i ↦ castHom_zeroOrInfResidues hqQ (hf i), ?_⟩
  rw [← map_sum, hsum, map_sub, map_natCast]

/-- Factorial moduli `M_n = n!`. -/
private def M (n : ℕ) : ℕ := Nat.factorial n

private lemma M_pos (n : ℕ) : 0 < M n := Nat.factorial_pos n

private lemma M_dvd_M {m n : ℕ} (h : m ≤ n) : M m ∣ M n := Nat.factorial_dvd_factorial h

private lemma dvd_M_of_le {q n : ℕ} (hq : 1 ≤ q) (h : q ≤ n) : q ∣ M n :=
  Nat.dvd_factorial hq h

/-- Extracting a subsequence of `ℕ → ℕ` that is either eventually constant or tends to `∞`. -/
private lemma exists_subseq_const_or_tendsto (a : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ b : ℕ, ∀ k, a (φ k) = b) ∨ Tendsto (a ∘ φ) atTop atTop) := by
  by_cases hconst : ∃ b : ℕ, {n : ℕ | a n = b}.Infinite
  · rcases hconst with ⟨b, hbinf⟩
    refine ⟨Nat.nth (· ∈ {n : ℕ | a n = b}), Nat.nth_strictMono hbinf, Or.inl ⟨b, fun k ↦ ?_⟩⟩
    exact Nat.nth_mem_of_infinite hbinf k
  · push Not at hconst
    refine ⟨id, strictMono_id, Or.inr ?_⟩
    rw [tendsto_atTop_atTop]
    intro B
    have hfin : {n : ℕ | a n < B}.Finite := by
      have heq : {n : ℕ | a n < B} = ⋃ b ∈ Finset.range B, {n : ℕ | a n = b} := by
        ext n; simp [Set.mem_iUnion]
      rw [heq]
      exact (Finset.range B).finite_toSet.biUnion fun b _ ↦ hconst b
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hlt
    have hmem : n ∈ {k : ℕ | a k < B} := Nat.lt_of_not_ge hlt
    have := hN hmem
    omega

/-- Simultaneous subsequence extraction for finitely many coordinates `i : Fin h`. -/
private lemma exists_subseq_coords {h : ℕ} (a : Fin h → ℕ → ℕ) :
    ∃ (φ : ℕ → ℕ) (J : Finset (Fin h)) (b : Fin h → ℕ),
      StrictMono φ ∧
      (∀ i ∉ J, ∀ k, a i (φ k) = b i) ∧
      (∀ i ∈ J, Tendsto (fun k ↦ a i (φ k)) atTop atTop) := by
  induction h with
  | zero =>
    exact ⟨id, ∅, fun i ↦ i.elim0, strictMono_id, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ h ih =>
    obtain ⟨φ₁, J₁, b₁, hφ₁, hconst₁, htend₁⟩ := ih (fun i n ↦ a i.castSucc n)
    obtain ⟨ψ, hψ, hlast⟩ := exists_subseq_const_or_tendsto (fun k ↦ a (Fin.last h) (φ₁ k))
    let φ := φ₁ ∘ ψ
    have hφ : StrictMono φ := hφ₁.comp hψ
    rcases hlast with ⟨blast, hblast⟩ | htendlast
    · refine ⟨φ, J₁.map Fin.castSuccEmb, Fin.snoc b₁ blast, hφ, ?_, ?_⟩
      · intro i
        refine Fin.lastCases (fun _ k ↦ ?_) (fun j hj k ↦ ?_) i
        · simp [φ, Fin.snoc_last, hblast k]
        · have hj1 : j ∉ J₁ := fun hmem ↦ hj (Finset.mem_map.2 ⟨j, hmem, rfl⟩)
          simpa [φ, Fin.snoc_castSucc] using hconst₁ j hj1 (ψ k)
      · intro i hi
        rcases Finset.mem_map.1 hi with ⟨j, hj, rfl⟩
        exact (htend₁ j hj).comp hψ.tendsto_atTop
    · refine ⟨φ, insert (Fin.last h) (J₁.map Fin.castSuccEmb), Fin.snoc b₁ 0, hφ, ?_, ?_⟩
      · intro i
        refine Fin.lastCases (fun hi _ ↦ ?_) (fun j hj k ↦ ?_) i
        · exact False.elim (hi (Finset.mem_insert_self _ _))
        · have hj1 : j ∉ J₁ := fun hmem ↦
            hj (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨j, hmem, rfl⟩))
          simpa [φ, Fin.snoc_castSucc] using hconst₁ j hj1 (ψ k)
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · exact htendlast
        · rcases Finset.mem_map.1 hi' with ⟨j, hj, rfl⟩
          exact (htend₁ j hj).comp hψ.tendsto_atTop

/-- Equation (24): for any asymptotic basis `A` of order `h ≥ 1`, there exist `1 ≤ j ≤ h`,
`u ∈ S_{h-j}(A)`, `m ≥ 1`, and `t : ZMod (M m)` such that for all `n ≥ m`, every residue class
modulo `M n` lifting `t` lies in `u + j C_{M n}`. -/
private lemma exists_stable_progression_mod_factorial {A : Set ℕ} {h : ℕ}
    (hh : 1 ≤ h) (hA : HasOrder A h) :
    ∃ (j : ℕ) (u : ℕ) (m : ℕ) (t : ZMod (M m)),
      1 ≤ j ∧ j ≤ h ∧ u ∈ sumSetAtMost A (h - j) ∧ 1 ≤ m ∧
      ∀ n : ℕ, ∀ hmn : m ≤ n, ∀ r : ZMod (M n),
        ZMod.castHom (M_dvd_M hmn) (ZMod (M m)) r = t →
        r - (u : ZMod (M n)) ∈ jFoldC A (M n) j := by
  classical
  by_contra hno
  push Not at hno
  -- For every valid `(j, u, m, t)`, find a strictly larger `n > m` and lift `r` avoiding `u + j C_{M n}`.
  have hstep : ∀ (j u m : ℕ) (t : ZMod (M m)),
      1 ≤ j → j ≤ h → u ∈ sumSetAtMost A (h - j) → 1 ≤ m →
      ∃ n : ℕ, ∃ r : ZMod (M n),
        ∃ hmn : m < n,
          ZMod.castHom (M_dvd_M (Nat.le_of_lt hmn)) (ZMod (M m)) r = t ∧
          r - (u : ZMod (M n)) ∉ jFoldC A (M n) j := by
    intro j u m t hj1 hjh hu hm
    obtain ⟨n, hmn, r, hrt, hrnot⟩ := hno j u m t hj1 hjh hu hm
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have hr_eq : r = t := by simpa using hrt
      subst hr_eq
      let r' : ZMod (M (m + 1)) := (r.val : ZMod (M (m + 1)))
      have hcast : ZMod.castHom (M_dvd_M (Nat.le_succ m)) (ZMod (M m)) r' = r := by
        have : NeZero (M m) := ⟨Nat.ne_of_gt (M_pos m)⟩
        simp [r']
      refine ⟨m + 1, r', Nat.lt_succ_self m, hcast, fun hmem ↦ hrnot ?_⟩
      have := castHom_add_jFoldC (M_dvd_M (Nat.le_succ m)) hmem
      rwa [hcast] at this
    · exact ⟨n, r, hlt, hrt, hrnot⟩
  -- Enumerate all pairs `(j, u)` with `1 ≤ j ≤ h` and `u ∈ sumSetAtMost A (h - j)`.
  let P : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 ≤ h ∧ p.2 ∈ sumSetAtMost A (h - p.1)}
  have hP_nonempty : P.Nonempty := ⟨(1, 0), le_rfl, hh, ⟨0, by simp, by simp, by simp⟩⟩
  have : Nonempty P := hP_nonempty.to_subtype
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat P
  -- Recursively construct `(n_k, r_k)` via `Nat.rec`.
  let state := Σ n : ℕ, {r : ZMod (M n) // 1 ≤ n}
  let stepFn : ℕ → state → state := fun k prev ↦
    let p := (enum k).1
    let hp := (enum k).2
    let hex := hstep p.1 p.2 prev.1 prev.2.1 hp.1 hp.2.1 hp.2.2 prev.2.2
    let n' := Classical.choose hex
    let hex2 := Classical.choose_spec hex
    let r' := Classical.choose hex2
    let hex3 := Classical.choose_spec hex2
    ⟨n', ⟨r', by have := hex3.1; have := prev.2.2; omega⟩⟩
  let build : ℕ → state := fun k ↦ Nat.rec ⟨1, ⟨0, le_rfl⟩⟩ stepFn k
  let nSeq (k : ℕ) : ℕ := (build k).1
  let rSeq (k : ℕ) : ZMod (M (nSeq k)) := (build k).2.1
  have hn_succ : ∀ k, nSeq k < nSeq (k + 1) := fun k ↦ by
    change (build k).1 < (stepFn k (build k)).1
    exact (Classical.choose_spec (Classical.choose_spec
      (hstep (enum k).1.1 (enum k).1.2 (build k).1 (build k).2.1
        (enum k).2.1 (enum k).2.2.1 (enum k).2.2.2 (build k).2.2))).1
  have hn_strict : StrictMono nSeq := strictMono_nat_of_lt_succ hn_succ
  have hr_compat_step : ∀ k,
      ZMod.castHom (M_dvd_M (Nat.le_of_lt (hn_succ k))) (ZMod (M (nSeq k))) (rSeq (k + 1)) =
        rSeq k := fun k ↦ by
    change ZMod.castHom _ (ZMod (M (build k).1)) (stepFn k (build k)).2.1 = (build k).2.1
    exact (Classical.choose_spec (Classical.choose_spec
      (hstep (enum k).1.1 (enum k).1.2 (build k).1 (build k).2.1
        (enum k).2.1 (enum k).2.2.1 (enum k).2.2.2 (build k).2.2))).2.1
  have hr_avoid : ∀ k,
      rSeq (k + 1) - ((enum k).1.2 : ZMod (M (nSeq (k + 1)))) ∉
        jFoldC A (M (nSeq (k + 1))) (enum k).1.1 := fun k ↦ by
    change (stepFn k (build k)).2.1 - _ ∉ _
    exact (Classical.choose_spec (Classical.choose_spec
      (hstep (enum k).1.1 (enum k).1.2 (build k).1 (build k).2.1
        (enum k).2.1 (enum k).2.2.1 (enum k).2.2.2 (build k).2.2))).2.2
  have hr_compat : ∀ {k l : ℕ} (hkl : k ≤ l),
      ZMod.castHom (M_dvd_M (hn_strict.monotone hkl)) (ZMod (M (nSeq k))) (rSeq l) = rSeq k := by
    intro k l hkl
    induction l with
    | zero =>
      have hk : k = 0 := Nat.eq_zero_of_le_zero hkl
      subst hk; simp
    | succ l ih =>
      rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
      · simp
      · have hkl' : k ≤ l := Nat.le_of_lt_succ hlt
        have hcomp : ZMod.castHom (M_dvd_M (hn_strict.monotone hkl)) (ZMod (M (nSeq k)))
            (rSeq (l + 1)) =
            ZMod.castHom (M_dvd_M (hn_strict.monotone hkl')) (ZMod (M (nSeq k)))
              (ZMod.castHom (M_dvd_M (Nat.le_of_lt (hn_succ l))) (ZMod (M (nSeq l)))
                (rSeq (l + 1))) := by
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        rw [hcomp, hr_compat_step l, ih hkl']
  -- Define compatible sequence `x n : ZMod (M n)` for all `n`.
  have hn_ge : ∀ n : ℕ, n ≤ nSeq n := hn_strict.id_le
  let x (n : ℕ) : ZMod (M n) :=
    ZMod.castHom (M_dvd_M (hn_ge n)) (ZMod (M n)) (rSeq n)
  have hx_eq_cast : ∀ {n k : ℕ} (hnk : n ≤ nSeq k),
      x n = ZMod.castHom (M_dvd_M hnk) (ZMod (M n)) (rSeq k) := by
    intro n k hnk
    dsimp [x]
    rcases le_total n k with hle | hle
    · rw [← hr_compat hle]
      exact (RingHom.comp_apply _ _ _).symm.trans
        (congrFun (congrArg DFunLike.coe (ZMod.castHom_comp (M_dvd_M (hn_ge n))
          (M_dvd_M (hn_strict.monotone hle)))) (rSeq k))
    · rw [← hr_compat hle]
      exact ((RingHom.comp_apply _ _ _).symm.trans
        (congrFun (congrArg DFunLike.coe (ZMod.castHom_comp (M_dvd_M hnk)
          (M_dvd_M (hn_strict.monotone hle)))) (rSeq n))).symm
  have hx_compat : ∀ {v n : ℕ} (hvn : v ≤ n),
      ZMod.castHom (M_dvd_M hvn) (ZMod (M v)) (x n) = x v := by
    intro v n hvn
    rw [hx_eq_cast (hn_ge n)]
    have h1 := (RingHom.comp_apply _ _ _).symm.trans
      (congrFun (congrArg DFunLike.coe (ZMod.castHom_comp (M_dvd_M hvn)
        (M_dvd_M (hn_ge n)))) (rSeq n))
    rw [h1]
    exact (hx_eq_cast (hvn.trans (hn_ge n))).symm
  have hx_at_nSeq : ∀ k, x (nSeq k) = rSeq k := fun k ↦ by
    rw [hx_eq_cast (le_refl (nSeq k))]; simp
  -- Choose `s n ≥ max n N_A` with `(s n : ZMod (M n)) = x n`, and write `s n` as `h` summands.
  obtain ⟨N_A, hN_A⟩ := eventually_atTop.1 hA
  let s (n : ℕ) : ℕ := (x n).val + (max n N_A) * M n
  have hs_ge_n : ∀ n, n ≤ s n := fun n ↦ by
    have hM1 : 1 ≤ M n := M_pos n
    have : max n N_A ≤ (max n N_A) * M n := Nat.le_mul_of_pos_right _ hM1
    have : n ≤ max n N_A := le_max_left _ _
    dsimp [s]; omega
  have hs_ge_NA : ∀ n, N_A ≤ s n := fun n ↦ by
    have hM1 : 1 ≤ M n := M_pos n
    have : max n N_A ≤ (max n N_A) * M n := Nat.le_mul_of_pos_right _ hM1
    have : N_A ≤ max n N_A := le_max_right _ _
    dsimp [s]; omega
  have hs_mod : ∀ n, (s n : ZMod (M n)) = x n := fun n ↦ by
    have : NeZero (M n) := ⟨Nat.ne_of_gt (M_pos n)⟩
    simp [s]
  -- Represent `s n = ∑ i : Fin h, a i n` with `a i n ∈ insert 0 A`.
  have hrep : ∀ n, ∃ f : Fin h → ℕ, (∀ i, f i ∈ insert 0 A) ∧ ∑ i, f i = s n := by
    intro n
    obtain ⟨S, hSA, hScard, hSsum⟩ := hN_A (s n) (hs_ge_NA n)
    let l := S.toList
    have hl : l.length ≤ h := by simpa [l] using hScard
    refine ⟨fun i ↦ if hi : i.1 < l.length then l.get ⟨i.1, hi⟩ else 0, fun i ↦ ?_, ?_⟩
    · dsimp
      split_ifs with hi
      · exact Or.inr (hSA _ (Multiset.mem_toList.1 (List.get_mem l ⟨i.1, hi⟩)))
      · exact Or.inl rfl
    · rw [Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < l.length then l.get ⟨k, hk⟩ else 0)]
      have hsplit : Finset.range h = Finset.range l.length ∪ Finset.Ico l.length h := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range l.length) (Finset.Ico l.length h) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hz : ∑ k ∈ Finset.Ico l.length h,
          (if hk : k < l.length then l.get ⟨k, hk⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [Nat.not_lt.2 (Finset.mem_Ico.1 hk).1]
      rw [hz, add_zero]
      calc ∑ k ∈ Finset.range l.length, (if hk : k < l.length then l.get ⟨k, hk⟩ else 0)
          = ∑ j : Fin l.length, l.get j := by
              refine Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.1 hk⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact congrArg Fin.val h
              · intro j _; exact ⟨j.1, Finset.mem_range.2 j.2, Fin.ext rfl⟩
              · intro k hk; simp [Finset.mem_range.1 hk]
        _ = (List.ofFn (fun j : Fin l.length ↦ l.get j)).sum := (List.sum_ofFn).symm
        _ = l.sum := by rw [List.ofFn_get]
        _ = s n := by rw [Multiset.sum_toList, hSsum]
  let a : Fin h → ℕ → ℕ := fun i n ↦ Classical.choose (hrep n) i
  have ha_mem : ∀ n i, a i n ∈ insert 0 A := fun n i ↦ (Classical.choose_spec (hrep n)).1 i
  have ha_sum : ∀ n, ∑ i : Fin h, a i n = s n := fun n ↦ (Classical.choose_spec (hrep n)).2
  -- Extract subsequence `φ` with constant coordinates outside `J` and diverging inside `J`.
  obtain ⟨φ, J, b, hφ, hconst, htend⟩ := exists_subseq_coords a
  have hJ_ne : J.Nonempty := by
    by_contra hJe
    rw [Finset.not_nonempty_iff_eq_empty] at hJe
    let B := ∑ i : Fin h, b i
    have hle : φ (B + 1) ≤ B := by
      calc φ (B + 1) ≤ s (φ (B + 1)) := hs_ge_n _
        _ = ∑ i : Fin h, a i (φ (B + 1)) := (ha_sum _).symm
        _ = ∑ i : Fin h, b i := Finset.sum_congr rfl fun i _ ↦ hconst i (by simp [hJe]) _
    have hge : B + 1 ≤ φ (B + 1) := hφ.id_le _
    omega
  let j : ℕ := J.card
  let u : ℕ := ∑ i ∈ Finset.univ \ J, b i
  have hj1 : 1 ≤ j := Finset.card_pos.2 hJ_ne
  have hjh : j ≤ h := by simpa [j] using (Finset.card_le_univ J)
  have hu_mem : u ∈ sumSetAtMost A (h - j) := by
    let M0 : Multiset ℕ := (Finset.univ \ J).val.map b
    let S : Multiset ℕ := M0.filter (· ≠ 0)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro y hy
      rcases Multiset.mem_filter.1 hy with ⟨hmap, hy0⟩
      rcases Multiset.mem_map.1 hmap with ⟨i, hi, rfl⟩
      have hiJ : i ∉ J := (Finset.mem_sdiff.1 hi).2
      have := ha_mem (φ 0) i
      rw [hconst i hiJ 0] at this
      exact this.resolve_left hy0
    · calc S.card ≤ M0.card := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = h - j := by simp [M0, j]
    · have hsum_filt : S.sum = M0.sum := by
        have hpart := Multiset.sum_filter_add_sum_filter_not (s := M0) (p := (· ≠ 0))
        have hz : (M0.filter (fun y ↦ ¬ y ≠ 0)).sum = 0 :=
          Multiset.sum_eq_zero fun y hy ↦ by simpa using (Multiset.mem_filter.1 hy).2
        rw [hz, add_zero] at hpart
        exact hpart
      rw [hsum_filt]
      rfl
  -- Show `x v - u ∈ jFoldC A (M v) j` for EVERY `v : ℕ`.
  have hx_in : ∀ v : ℕ, x v - (u : ZMod (M v)) ∈ jFoldC A (M v) j := by
    intro v
    have : NeZero (M v) := ⟨Nat.ne_of_gt (M_pos v)⟩
    let tuple : ℕ → (J → ZMod (M v)) := fun k i ↦ (a i.1 (φ k) : ZMod (M v))
    have hinf_dom : {k : ℕ | v ≤ φ k}.Infinite :=
      (Set.Ici_infinite v).mono fun k hk ↦ hk.trans (hφ.id_le k)
    have : Infinite {k // v ≤ φ k} := hinf_dom.to_subtype
    obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber (fun k : {k // v ≤ φ k} ↦ tuple k.1)
    let Iv : Set ℕ := {k : ℕ | v ≤ φ k ∧ tuple k = c}
    have hIv_inf : Iv.Infinite := by
      have hc_set : ({k : {k // v ≤ φ k} | tuple k.1 = c}).Infinite :=
        Set.infinite_coe_iff.1 hc_inf
      have h1 : (Subtype.val '' {k : {k // v ≤ φ k} | tuple k.1 = c}).Infinite :=
        hc_set.image (Subtype.val_injective.injOn)
      refine h1.mono ?_
      rintro k ⟨⟨k', hk'⟩, htc, rfl⟩
      exact ⟨hk', htc⟩
    have hc_mem : ∀ i : J, c i ∈ zeroOrInfResidues A (M v) := by
      intro i
      right
      have h1 : (fun k ↦ a i.1 (φ k)) '' (Iv ∩ {k | 1 ≤ a i.1 (φ k)}) ⊆
          {y ∈ A | (y : ZMod (M v)) = c i} := by
        rintro y ⟨k, ⟨⟨_, htc⟩, hpos⟩, rfl⟩
        have hpos' : 1 ≤ a i.1 (φ k) := hpos
        refine ⟨(ha_mem (φ k) i.1).resolve_left (by omega), ?_⟩
        exact congrFun htc i
      refine Set.Infinite.mono h1 ?_
      have hfin_zero : {k : ℕ | a i.1 (φ k) < 1}.Finite := by
        obtain ⟨K, hK⟩ := eventually_atTop.1 ((htend i.1 i.2).eventually (eventually_ge_atTop 1))
        refine (Finset.range K).finite_toSet.subset fun k hk ↦ ?_
        by_contra hge
        have : K ≤ k := Nat.le_of_not_lt (by simpa using hge)
        have := hK k this
        have : a i.1 (φ k) < 1 := hk
        omega
      have hIv_pos : (Iv ∩ {k | 1 ≤ a i.1 (φ k)}).Infinite := by
        have hdiff : Iv \ {k | a i.1 (φ k) < 1} ⊆ Iv ∩ {k | 1 ≤ a i.1 (φ k)} := by
          rintro k ⟨hk1, hk2⟩
          exact ⟨hk1, Nat.le_of_not_lt hk2⟩
        exact (hIv_inf.sdiff hfin_zero).mono hdiff
      by_contra hfin_img
      rw [Set.not_infinite] at hfin_img
      obtain ⟨B, hB⟩ := hfin_img.bddAbove
      obtain ⟨K, hK⟩ := eventually_atTop.1 ((htend i.1 i.2).eventually (eventually_gt_atTop B))
      have hsub : Iv ∩ {k | 1 ≤ a i.1 (φ k)} ⊆ (Finset.range K : Set ℕ) := by
        intro k hk
        by_contra hge
        have : K ≤ k := Nat.le_of_not_lt (by simpa using hge)
        have hgt : B < a i.1 (φ k) := hK k this
        have hle : a i.1 (φ k) ≤ B := hB ⟨k, hk, rfl⟩
        omega
      exact hIv_pos ((Finset.range K).finite_toSet.subset hsub)
    obtain ⟨k, hk_ge, hk_c⟩ := hIv_inf.nonempty
    have hxv : x v = (u : ZMod (M v)) + ∑ i : J, c i := by
      have h1 : x v = (s (φ k) : ZMod (M v)) := by
        rw [← hx_compat hk_ge, ← hs_mod (φ k), map_natCast]
      rw [h1, ← ha_sum (φ k), Nat.cast_sum]
      rw [← Finset.sum_sdiff (Finset.subset_univ J)]
      congr 1
      · simp only [u, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hconst i (Finset.mem_sdiff.1 hi).2 k]
      · rw [← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact congrFun hk_c i
    let e : Fin j ≃ J := (Fintype.equivFinOfCardEq (by simp [j])).symm
    refine ⟨c ∘ e, fun i ↦ hc_mem (e i), ?_⟩
    rw [Fintype.sum_equiv e (c ∘ e) c (fun _ ↦ rfl)]
    rw [hxv, add_sub_cancel_left]
  -- Pick `k` with `enum k = ⟨(j, u), ...⟩` to contradict `hr_avoid k`!
  obtain ⟨k, hk⟩ := henum_surj ⟨(j, u), hj1, hjh, hu_mem⟩
  have hmem := hx_in (nSeq (k + 1))
  rw [hx_at_nSeq (k + 1)] at hmem
  have havoid := hr_avoid k
  rw [hk] at havoid
  exact havoid hmem

/-- Pigeonhole lemma: every residue class modulo `g ≥ 1` attainable by `Σ(A)` is attainable
using at most `g - 1` distinct elements of `A`. -/
private lemma exists_finset_card_lt_of_subsetSums_mod {A : Set ℕ} {g : ℕ} (hg : 1 ≤ g)
    {v : ℕ} (hv : ∃ n ∈ subsetSums A, n % g = v % g) :
    ∃ E : Finset ℕ, (∀ a ∈ E, a ∈ A) ∧ E.card ≤ g - 1 ∧ (∑ a ∈ E, a) % g = v % g := by
  classical
  have hex : ∃ m : ℕ, ∃ E : Finset ℕ, (∀ a ∈ E, a ∈ A) ∧ E.card = m ∧ (∑ a ∈ E, a) % g = v % g := by
    rcases hv with ⟨n, ⟨E, hEA, rfl⟩, hmod⟩
    exact ⟨E.card, E, hEA, rfl, hmod⟩
  let m := Nat.find hex
  obtain ⟨E, hEA, hEcard, hEmod⟩ := Nat.find_spec hex
  have hmin : ∀ E' : Finset ℕ, (∀ a ∈ E', a ∈ A) → (∑ a ∈ E', a) % g = v % g → m ≤ E'.card :=
    fun E' h1 h2 ↦ Nat.find_min' hex ⟨E', h1, rfl, h2⟩
  refine ⟨E, hEA, ?_, hEmod⟩
  by_contra hgt
  have hge : g ≤ E.card := by omega
  obtain ⟨T, hTE, hTcard⟩ := Finset.exists_subset_card_eq hge
  let e : Fin g ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let prefSum : Fin (g + 1) → ZMod g :=
    fun i ↦ ∑ k ∈ (Finset.univ : Finset (Fin g)).filter (fun k ↦ k.1 < i.1), ((e k).1 : ZMod g)
  have : NeZero g := ⟨by omega⟩
  have hcard_lt : Fintype.card (ZMod g) < Fintype.card (Fin (g + 1)) := by
    rw [ZMod.card g, Fintype.card_fin]; omega
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt prefSum hcard_lt
  wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm heq.symm (by omega)
  let I : Finset (Fin g) := Finset.univ.filter (fun k ↦ i₁.1 ≤ k.1 ∧ k.1 < i₂.1)
  have hI_nonempty : I.Nonempty := ⟨⟨i₁.1, by omega⟩, by simp [I, hlt]⟩
  let D : Finset ℕ := I.image (fun k ↦ (e k).1)
  have hD_sub : D ⊆ E := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
    exact hTE (e k).2
  have hD_nonempty : D.Nonempty := hI_nonempty.image _
  have hD_sum_zero : ((∑ a ∈ D, a : ℕ) : ZMod g) = 0 := by
    have hinj : Set.InjOn (fun k : Fin g ↦ (e k).1) (I : Set (Fin g)) := by
      intro x _ y _ hxy
      exact e.injective (Subtype.ext hxy)
    rw [Finset.sum_image hinj, Nat.cast_sum]
    have hsplit : (Finset.univ.filter (fun k : Fin g ↦ k.1 < i₂.1)) =
        (Finset.univ.filter (fun k : Fin g ↦ k.1 < i₁.1)) ∪ I := by
      ext k; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin g ↦ k.1 < i₁.1)) I := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hpref : prefSum i₂ = prefSum i₁ + ∑ k ∈ I, ((e k).1 : ZMod g) := by
      dsimp [prefSum]; rw [hsplit, Finset.sum_union hdisj]
    rw [heq] at hpref
    linear_combination -hpref
  let E' := E \ D
  have hE'A : ∀ a ∈ E', a ∈ A := fun a ha ↦ hEA a (Finset.mem_sdiff.1 ha).1
  have hE'_sum : ∑ a ∈ E', a + ∑ a ∈ D, a = ∑ a ∈ E, a := Finset.sum_sdiff hD_sub
  have hE'_mod : (∑ a ∈ E', a) % g = v % g := by
    rw [← hEmod]
    have h1 : ((∑ a ∈ E', a : ℕ) : ZMod g) = ((∑ a ∈ E, a : ℕ) : ZMod g) := by
      rw [← hE'_sum, Nat.cast_add, hD_sum_zero, add_zero]
    exact (ZMod.natCast_eq_natCast_iff _ _ g).1 h1
  have hE'_card : E'.card < m := by
    dsimp [m]
    rw [← hEcard, Finset.card_sdiff_of_subset hD_sub]
    have hpos : 0 < D.card := Finset.card_pos.2 hD_nonempty
    have hle : D.card ≤ E.card := Finset.card_le_card hD_sub
    omega
  exact not_lt_of_ge (hmin E' hE'A hE'_mod) hE'_card

end UniformLocalHelpers

/-- **Theorem 3 of Chen–Yang–Zhao (`arXiv:2611.33191`)**:
Every locally complete asymptotic basis of finite order is uniformly locally complete. -/
theorem locallyComplete_implies_uniformlyLocallyComplete {A : Set ℕ} {h : ℕ}
    (hh : 1 ≤ h) (hA : HasOrder A h) (hlc : IsLocallyComplete A) :
    IsUniformlyLocallyComplete A := by
  classical
  obtain ⟨j, u, m, t, hj1, hjh, _, hm, hstab⟩ :=
    exists_stable_progression_mod_factorial hh hA
  let g := M m
  have hg : 1 ≤ g := M_pos m
  have : NeZero g := ⟨by omega⟩
  -- Step 1 (eq. 31): for any `Q ≥ 1` with `g ∣ Q`, every `r : ZMod Q` with `r ≡ 0 (mod g)`
  -- belongs to `jFoldC A Q (g * j)`.
  have hTQ0 : ∀ (Q : ℕ) (hQpos : 1 ≤ Q) (hgQ : g ∣ Q) (r : ZMod Q),
      ZMod.castHom hgQ (ZMod g) r = 0 → r ∈ jFoldC A Q (g * j) := by
    intro Q hQpos hgQ r hr0
    let n := max m Q
    have hmn : m ≤ n := le_max_left _ _
    have hQn : Q ≤ n := le_max_right _ _
    have hQMn : Q ∣ M n := dvd_M_of_le hQpos hQn
    have htu : ∀ y : ZMod Q, ZMod.castHom hgQ (ZMod g) y = t - (u : ZMod g) →
        y ∈ jFoldC A Q j := by
      intro y hy
      let y' : ZMod (M n) := ((y + (u : ZMod Q)).val : ZMod (M n))
      have : NeZero Q := ⟨by omega⟩
      have hy'_castQ : ZMod.castHom hQMn (ZMod Q) y' = y + (u : ZMod Q) := by
        simp [y']
      have hy'_castg : ZMod.castHom (M_dvd_M hmn) (ZMod g) y' = t := by
        have hcomp : ZMod.castHom (M_dvd_M hmn) (ZMod g) y' =
            ZMod.castHom hgQ (ZMod g) (ZMod.castHom hQMn (ZMod Q) y') := by
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        rw [hcomp, hy'_castQ, map_add, map_natCast, hy, sub_add_cancel]
      have hmemMn := hstab n hmn y' hy'_castg
      have hmemQ := castHom_add_jFoldC hQMn hmemMn
      rw [hy'_castQ, add_sub_cancel_right] at hmemQ
      exact hmemQ
    let w : ZMod Q := ((t - (u : ZMod g)).val : ZMod Q)
    have hw : ZMod.castHom hgQ (ZMod g) w = t - (u : ZMod g) := by simp [w]
    let wlast : ZMod Q := r - ((g - 1 : ℕ) : ZMod Q) * w
    have hwlast : ZMod.castHom hgQ (ZMod g) wlast = t - (u : ZMod g) := by
      change ZMod.castHom hgQ (ZMod g) (r - ((g - 1 : ℕ) : ZMod Q) * w) = t - (u : ZMod g)
      rw [map_sub, hr0, map_mul, map_natCast, hw]
      have hgz : (g : ZMod g) = 0 := ZMod.natCast_self g
      have h1 : ((g - 1 : ℕ) : ZMod g) = -1 := by
        have hadd : ((g - 1 : ℕ) : ZMod g) + ((1 : ℕ) : ZMod g) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hg, hgz]
        exact eq_neg_of_add_eq_zero_left (by simpa using hadd)
      rw [h1]; ring
    obtain ⟨fw, hfw_mem, hfw_sum⟩ := htu w hw
    obtain ⟨fl, hfl_mem, hfl_sum⟩ := htu wlast hwlast
    let f : Fin (g * j) → ZMod Q := fun idx ↦
      if idx.1 / j < g - 1 then fw ⟨idx.1 % j, Nat.mod_lt _ (by omega)⟩
      else fl ⟨idx.1 % j, Nat.mod_lt _ (by omega)⟩
    refine ⟨f, fun idx ↦ ?_, ?_⟩
    · dsimp [f]; split_ifs
      · exact hfw_mem _
      · exact hfl_mem _
    · let e : Fin g × Fin j ≃ Fin (g * j) := finProdFinEquiv
      rw [← Fintype.sum_equiv e (f ∘ e) f (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin g, ∑ b : Fin j, f (e (a, b)) =
          if a.1 < g - 1 then w else wlast := by
        intro a
        have hdiv : ∀ b : Fin j, (e (a, b)).1 / j = a.1 ∧ (e (a, b)).1 % j = b.1 := by
          intro b
          have hval : (e (a, b)).1 = b.1 + j * a.1 := by
            simp [e, finProdFinEquiv]
          have hjpos : 0 < j := by omega
          constructor
          · rw [hval, Nat.add_mul_div_left _ _ hjpos, Nat.div_eq_of_lt b.2, zero_add]
          · rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
        by_cases ha : a.1 < g - 1
        · rw [if_pos ha]
          calc ∑ b : Fin j, f (e (a, b)) = ∑ b : Fin j, fw b := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                have ⟨h1, h2⟩ := hdiv b
                simp [f, h1, ha, h2]
            _ = w := hfw_sum
        · rw [if_neg ha]
          calc ∑ b : Fin j, f (e (a, b)) = ∑ b : Fin j, fl b := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                have ⟨h1, h2⟩ := hdiv b
                simp [f, h1, ha, h2]
            _ = wlast := hfl_sum
      dsimp only [Function.comp_apply]
      simp_rw [hinner]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨g - 1, by omega⟩ : Fin g))]
      have hlast_if : (if (⟨g - 1, by omega⟩ : Fin g).1 < g - 1 then w else wlast) = wlast :=
        if_neg (lt_irrefl _)
      rw [hlast_if]
      have hrest : ∑ a ∈ Finset.univ.erase (⟨g - 1, by omega⟩ : Fin g),
          (if a.1 < g - 1 then w else wlast) = ((g - 1 : ℕ) : ZMod Q) * w := by
        have hcongr : ∀ a ∈ Finset.univ.erase (⟨g - 1, by omega⟩ : Fin g),
            (if a.1 < g - 1 then w else wlast) = w := by
          intro a ha
          have hne : a ≠ ⟨g - 1, by omega⟩ := Finset.ne_of_mem_erase ha
          have hlt : a.1 < g - 1 := by
            have := a.2
            have : a.1 ≠ g - 1 := fun heq ↦ hne (Fin.ext heq)
            omega
          exact if_pos hlt
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrest]
      dsimp [wlast]
      ring
  -- Step 2: Take `H = g - 1 + g * j`.
  refine ⟨g - 1 + g * j, fun q hq w hw ↦ ?_⟩
  have hlc_g : ∃ n ∈ subsetSums A, n % g = w % g := by
    obtain ⟨n, hn, hmod⟩ := hlc g hg (w % g) (Nat.mod_lt w hg)
    exact ⟨n, hn, hmod⟩
  obtain ⟨E, hEA, hEcard, hEmod⟩ := exists_finset_card_lt_of_subsetSums_mod hg hlc_g
  let eVal := ∑ a ∈ E, a
  let Q := Nat.lcm g q
  have hgQ : g ∣ Q := Nat.dvd_lcm_left g q
  have hqQ : q ∣ Q := Nat.dvd_lcm_right g q
  have hQpos : 1 ≤ Q := Nat.lcm_pos hg hq
  have : NeZero Q := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hdiff0 : ZMod.castHom hgQ (ZMod g) ((w : ZMod Q) - (eVal : ZMod Q)) = 0 := by
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff w eVal g).2 hEmod.symm
  obtain ⟨c, hc_mem, hc_sum⟩ := hTQ0 Q hQpos hgQ ((w : ZMod Q) - (eVal : ZMod Q)) hdiff0
  have hpick : ∀ k : ℕ, k ≤ g * j →
      ∃ (S : Finset ℕ), (∀ a ∈ S, a ∈ A) ∧ Disjoint S E ∧ S.card ≤ k ∧
        ((∑ a ∈ S, a : ℕ) : ZMod Q) =
          ∑ i ∈ (Finset.univ : Finset (Fin (g * j))).filter (fun i ↦ i.1 < k), c i := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨∅, by simp, Finset.disjoint_empty_left E, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hSA, hSdisj, hScard, hSsum⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin (g * j) := ⟨k, hk⟩
      have hsplit : (Finset.univ : Finset (Fin (g * j))).filter (fun i ↦ i.1 < k + 1) =
          insert idx ((Finset.univ : Finset (Fin (g * j))).filter (fun i ↦ i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnotmem : idx ∉ (Finset.univ : Finset (Fin (g * j))).filter (fun i ↦ i.1 < k) := by
        simp [idx]
      rw [hsplit, Finset.sum_insert hnotmem]
      by_cases hc0 : c idx = 0
      · refine ⟨S, hSA, hSdisj, hScard.trans (Nat.le_succ k), ?_⟩
        rw [hc0, zero_add, hSsum]
      · have hinf : {a ∈ A | (a : ZMod Q) = c idx}.Infinite := (hc_mem idx).resolve_left hc0
        obtain ⟨a_new, ⟨haA, ha_mod⟩, ha_notin⟩ :=
          (hinf.sdiff (S ∪ E).finite_toSet).nonempty
        have haS : a_new ∉ S := fun h ↦ ha_notin (Finset.mem_union_left E h)
        have haE : a_new ∉ E := fun h ↦ ha_notin (Finset.mem_union_right S h)
        refine ⟨insert a_new S, ?_, ?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha'
          · exact haA
          · exact hSA a ha'
        · exact Finset.disjoint_insert_left.2 ⟨haE, hSdisj⟩
        · rw [Finset.card_insert_of_notMem haS]; omega
        · rw [Finset.sum_insert haS, Nat.cast_add, ha_mod, hSsum]
  obtain ⟨S, hSA, hSdisj, hScard, hSsum⟩ := hpick (g * j) le_rfl
  have hSsum' : ((∑ a ∈ S, a : ℕ) : ZMod Q) = (w : ZMod Q) - (eVal : ZMod Q) := by
    rw [hSsum]
    have huniv : (Finset.univ : Finset (Fin (g * j))).filter (fun i ↦ i.1 < g * j) = Finset.univ := by
      ext i; simp
    rw [huniv, hc_sum]
  let F := E ∪ S
  refine ⟨∑ a ∈ F, a, ⟨F, ?_, ?_, rfl⟩, ?_⟩
  · intro a ha
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hEA a h1
    · exact hSA a h2
  · calc F.card ≤ E.card + S.card := Finset.card_union_le E S
      _ ≤ (g - 1) + g * j := Nat.add_le_add hEcard hScard
  · have hFsum : ∑ a ∈ F, a = eVal + ∑ a ∈ S, a := Finset.sum_union hSdisj.symm
    have hFQ : ((∑ a ∈ F, a : ℕ) : ZMod Q) = (w : ZMod Q) := by
      rw [hFsum, Nat.cast_add, hSsum', add_sub_cancel]
    have hFq : ((∑ a ∈ F, a : ℕ) : ZMod q) = (w : ZMod q) := by
      have := congrArg (ZMod.castHom hqQ (ZMod q)) hFQ
      simpa using this
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ q).1 hFq
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hw] at hmod

end Erdos338
