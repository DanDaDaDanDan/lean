import Erdos338.Defs
import Erdos338.HHP
import Erdos338.UniformLocal
import Erdos338.DisjointRep

/-!
# Main Theorems for Erdős Problem #338 (JSP-000280)

Formalizes **Theorems 1, 2, and 3** of Shi-Qiang Chen, Quan-Hui Yang, and Lilu Zhao,
*On a Problem of Erdős and Graham Related to Restricted Order* (`arXiv:2611.33191`,
15 November 2026), resolving Erdős Problem #338 (`JSP-000280`):

- **Theorem 2 (`erdos_338_local_to_global` / `erdos_338`)**: For any asymptotic basis
  `A ⊆ ℕ` of finite ordinary order, `A` has finite restricted order if and only if `A`
  is locally complete (`∀ q ≥ 1, Σ(A) mod q = ZMod q`).
- **Theorem 1 (`erdos_338_basis_after_finite_removal`)**: If `A \ F` has finite ordinary
  order for every finite subset `F ⊆ A`, then `A` has finite restricted order.
- **Corollary (`erdos_338_same_order_after_finite_removal`)**: Special case where all
  `A \ F` share the same basis order `h`.
-/

namespace Erdos338

open Filter
open scoped BigOperators

/-- If `HasOrder A h`, then `HasOrder A (max h 1)` (monotone in `h`). -/
private lemma hasOrder_mono {A : Set ℕ} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (hA : HasOrder A h₁) :
    HasOrder A h₂ := by
  filter_upwards [hA] with m ⟨S, hSA, hSc, hSs⟩
  exact ⟨S, hSA, hSc.trans hle, hSs⟩

/-- **Theorem 2 of Chen–Yang–Zhao (`arXiv:2611.33191`) — Local-to-Global Principle**:
Let `A ⊆ ℕ` be an asymptotic additive basis of finite order. Then `A` has finite
restricted order if and only if `A` is locally complete. -/
theorem erdos_338_local_to_global {A : Set ℕ} (hbasis : ∃ h, HasOrder A h) :
    (∃ t, HasRestrictedOrder A t) ↔ IsLocallyComplete A := by
  classical
  constructor
  · -- Necessity: `R_t(A)` contains all large integers, hence hits every residue class mod `q`.
    rintro ⟨t, ht⟩ q hq r hr
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    let m := r + N * q
    have hm : N ≤ m := by
      have : N ≤ N * q := Nat.le_mul_of_pos_right N hq
      omega
    obtain ⟨S, hSA, _, hSsum⟩ := hN m hm
    refine ⟨m, ⟨S, hSA, hSsum⟩, ?_⟩
    dsimp [m]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · -- Sufficiency: combine Theorem 3, Lemma 2 (HHP03), and Lemma 4.
    intro hlc
    rcases hbasis with ⟨h0, hA0⟩
    let h := max h0 1
    have hh : 1 ≤ h := le_max_right _ _
    have hA : HasOrder A h := hasOrder_mono (le_max_left _ _) hA0
    obtain ⟨H, hH⟩ := locallyComplete_implies_uniformlyLocallyComplete hh hA hlc
    have hdens : 0 < lowerDens (restrictedSumSet A h) := hhp_lowerDens_pos hh hA
    obtain ⟨K, g, N₀, a, _, hg1, _, hag, hAP⟩ := lemma4_exists_ap_sdiff hh hdens H
    -- For each `v ∈ Fin g`, pick `E_v ⊆ A` with `|E_v| ≤ H` and `∑ E_v ≡ (v + g - a) (mod g)`.
    have hEv_ex : ∀ v : Fin g, ∃ E : Finset ℕ, (∀ u ∈ E, u ∈ A) ∧ E.card ≤ H ∧
        ((∑ u ∈ E, u) + a) % g = v.1 := by
      intro v
      let target := (v.1 + g - a % g) % g
      have htarget : target < g := Nat.mod_lt _ hg1
      obtain ⟨n, ⟨E, hEA, hEcard, hEsum⟩, hmod⟩ := hH g hg1 target htarget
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
    refine ⟨K + H, eventually_atTop.2 ⟨M, fun n hn ↦ ?_⟩⟩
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

/-- The necessary and sufficient condition answering `Erdos338.erdos_338`. -/
def erdos_338_answer : Set ℕ → Prop := IsLocallyComplete

/-- **Erdős Problem #338 (Main Characterization)**:
Necessary and sufficient conditions for a basis `A ⊆ ℕ` to have finite restricted order. -/
theorem erdos_338 :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) → ((∃ t, HasRestrictedOrder A t) ↔ erdos_338_answer A) :=
  fun _ hbasis ↦ erdos_338_local_to_global hbasis

/-- **Theorem 1 of Chen–Yang–Zhao (`arXiv:2611.33191`) — Resolution of the Erdős–Graham Problem**:
If `A \ F` is an asymptotic basis of finite order for every finite subset `F ⊆ A`,
then `A` has finite restricted order. -/
theorem erdos_338_basis_after_finite_removal :
    ∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) →
      ∃ t, HasRestrictedOrder A t := by
  classical
  intro A hdel
  -- First note `A` itself has finite ordinary order (take `F = ∅`).
  have hA_basis : ∃ h, HasOrder A h := by
    obtain ⟨h, hh⟩ := hdel ∅ Set.finite_empty
    rw [Set.sdiff_empty] at hh
    exact ⟨h, hh⟩
  -- Apply Theorem 2: it suffices to show `A` is locally complete.
  rw [erdos_338_local_to_global hA_basis]
  intro q hq r hr
  -- Define `P_q = {u < q | {a ∈ A | a % q = u}.Infinite}`.
  let Pq : Finset ℕ := (Finset.range q).filter (fun u ↦ {a ∈ A | a % q = u}.Infinite)
  -- Show no integer `d ≥ 2` divides `q` and every `u ∈ Pq`.
  have hgcd1 : ∀ d : ℕ, d ∣ q → (∀ u ∈ Pq, d ∣ u) → d = 1 := by
    intro d hdq hdPq
    by_contra hd1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
    have hd_ge2 : 2 ≤ d := by omega
    -- Elements of `A` whose residue mod `q` is not in `Pq` form a finite set `F`.
    let F : Set ℕ := {a ∈ A | a % q ∉ Pq}
    have hFfin : F.Finite := by
      have hcov : F ⊆ ⋃ u ∈ (Finset.range q) \ Pq, {a ∈ A | a % q = u} := by
        intro a ⟨haA, hanot⟩
        refine Set.mem_biUnion (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (Nat.mod_lt a hq), hanot⟩) ?_
        exact ⟨haA, rfl⟩
      refine ((Finset.range q \ Pq).finite_toSet.biUnion fun u hu ↦ ?_).subset hcov
      have hnotinf : ¬ {a ∈ A | a % q = u}.Infinite := by
        intro hinf
        exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hu).1, hinf⟩)
      exact Set.not_infinite.1 hnotinf
    -- Every element of `A \ F` is divisible by `d`!
    have hdvd_rem : ∀ a ∈ A \ F, d ∣ a := by
      intro a ⟨haA, hanF⟩
      have hmemPq : a % q ∈ Pq := by
        by_contra hnot; exact hanF ⟨haA, hnot⟩
      have hdu : d ∣ a % q := hdPq (a % q) hmemPq
      have hdiv : a = q * (a / q) + a % q := (Nat.div_add_mod a q).symm
      rw [hdiv]
      exact dvd_add (dvd_mul_of_dvd_left hdq _) hdu
    -- Yet `A \ F` is an asymptotic basis of finite order `h`, so every large integer is divisible by `d`!
    obtain ⟨h, hh⟩ := hdel F hFfin
    obtain ⟨N, hN⟩ := eventually_atTop.1 hh
    let m := N * d + 1
    have hm : N ≤ m := by
      have : N ≤ N * d := Nat.le_mul_of_pos_right N hd_pos
      omega
    obtain ⟨S, hSAF, _, hSsum⟩ := hN m hm
    have hdm : d ∣ m := by
      rw [← hSsum]
      exact Multiset.dvd_sum fun x hx ↦ hdvd_rem x (hSAF x hx)
    have hd1' : d ∣ 1 := by
      have h1 : d ∣ N * d := dvd_mul_left d N
      exact (Nat.dvd_add_right h1).1 hdm
    have := Nat.le_of_dvd one_pos hd1'
    omega
  -- Therefore `Finset.gcd (insert q Pq) id = 1`!
  let Gset : Finset ℕ := insert q Pq
  have hGgcd : Gset.gcd id = 1 := by
    apply hgcd1
    · exact Finset.gcd_dvd (Finset.mem_insert_self q Pq)
    · intro u hu; exact Finset.gcd_dvd (Finset.mem_insert_of_mem hu)
  -- Express `1 = ∑_{x ∈ Gset} z x * x` in `ℤ` via Bézout (`Finset.gcd` as an ideal / `Int.gcd`).
  have hbezout : ∃ z : ℕ → ℤ, (1 : ℤ) = ∑ x ∈ Gset, z x * (x : ℤ) := by
    suffices ∀ S : Finset ℕ, ∃ z : ℕ → ℤ, ((S.gcd id : ℕ) : ℤ) = ∑ x ∈ S, z x * (x : ℤ) by
      obtain ⟨z, hz⟩ := this Gset
      rw [hGgcd] at hz
      exact ⟨z, by simpa using hz⟩
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, by simp⟩
    | @insert a s has ih =>
      obtain ⟨z, hz⟩ := ih
      rw [Finset.gcd_insert]
      let g := s.gcd id
      let u := Nat.gcdA a g
      let v := Nat.gcdB a g
      have hbez : (Nat.gcd a g : ℤ) = (a : ℤ) * u + (g : ℤ) * v := by
        simpa [mul_comm] using Nat.gcd_eq_gcd_ab a g
      refine ⟨fun x ↦ if x = a then u else v * z x, ?_⟩
      rw [Finset.sum_insert has]
      dsimp only
      rw [if_pos rfl]
      have hrest : ∑ x ∈ s, (if x = a then u else v * z x) * (x : ℤ) =
          v * ∑ x ∈ s, z x * (x : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ has (h ▸ hx)
        rw [if_neg hne]; ring
      rw [hrest, ← hz]
      change (Nat.gcd a g : ℤ) = u * (a : ℤ) + v * (g : ℤ)
      rw [hbez]; ring
  obtain ⟨z, hz⟩ := hbezout
  -- Take nonnegative `k u = Int.toNat ((r * z u) % q)` for `u ∈ Pq`, so `∑_{u ∈ Pq} k u * u ≡ r (mod q)`.
  let k (u : ℕ) : ℕ := ((r : ℤ) * z u % (q : ℤ)).toNat
  have hk_mod : ∀ u, (k u : ℤ) ≡ (r : ℤ) * z u [ZMOD (q : ℤ)] := by
    intro u
    have hnn : 0 ≤ (r : ℤ) * z u % (q : ℤ) := Int.emod_nonneg _ (by omega)
    dsimp [k]
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mod_modEq _ _
  have hsum_mod_Z : (∑ u ∈ Pq, (k u : ℤ) * (u : ℤ)) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
    have h1 : (r : ℤ) = ∑ x ∈ Gset, ((r : ℤ) * z x) * (x : ℤ) := by
      calc (r : ℤ) = (r : ℤ) * 1 := (mul_one _).symm
        _ = (r : ℤ) * ∑ x ∈ Gset, z x * (x : ℤ) := by rw [hz]
        _ = ∑ x ∈ Gset, ((r : ℤ) * z x) * (x : ℤ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hq_notin : q ∉ Pq := fun h ↦ by
      have := Finset.mem_range.1 (Finset.mem_filter.1 h).1; omega
    rw [Finset.sum_insert hq_notin] at h1
    have h2 : (∑ u ∈ Pq, (k u : ℤ) * (u : ℤ)) ≡
        (∑ u ∈ Pq, ((r : ℤ) * z u) * (u : ℤ)) [ZMOD (q : ℤ)] :=
      Int.ModEq.sum fun u _ ↦ (hk_mod u).mul_right (u : ℤ)
    have h3 : (∑ u ∈ Pq, ((r : ℤ) * z u) * (u : ℤ)) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
      conv_rhs => rw [h1]
      have hq0 : ((r : ℤ) * z q) * (q : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]; exact dvd_mul_left _ _
      have h4 := hq0.symm.add_right (∑ u ∈ Pq, ((r : ℤ) * z u) * (u : ℤ))
      rwa [zero_add] at h4
    exact h2.trans h3
  -- For each `u ∈ Pq`, choose a finite subset `T u ⊆ {a ∈ A | a % q = u}` of cardinality `k u`.
  have hTu_ex : ∀ u ∈ Pq, ∃ T : Finset ℕ, (∀ a ∈ T, a ∈ A ∧ a % q = u) ∧ T.card = k u := by
    intro u hu
    have hinf : {a ∈ A | a % q = u}.Infinite := (Finset.mem_filter.1 hu).2
    obtain ⟨S, hSsub, hSfin, hScard⟩ := hinf.exists_subset_ncard_eq (k u)
    refine ⟨hSfin.toFinset, fun a ha ↦ hSsub (hSfin.mem_toFinset.1 ha), ?_⟩
    rw [← Set.ncard_eq_toFinset_card S hSfin, hScard]
  let T : ℕ → Finset ℕ := fun u ↦ if hu : u ∈ Pq then Classical.choose (hTu_ex u hu) else ∅
  have hTA : ∀ u ∈ Pq, ∀ a ∈ T u, a ∈ A ∧ a % q = u := fun u hu ↦ by
    simp only [T, dif_pos hu]; exact (Classical.choose_spec (hTu_ex u hu)).1
  have hTcard : ∀ u ∈ Pq, (T u).card = k u := fun u hu ↦ by
    simp only [T, dif_pos hu]; exact (Classical.choose_spec (hTu_ex u hu)).2
  have hTdisj : ∀ u₁ ∈ Pq, ∀ u₂ ∈ Pq, u₁ ≠ u₂ → Disjoint (T u₁) (T u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact hne ((hTA u₁ hu₁ a ha1).2.symm.trans (hTA u₂ hu₂ a ha2).2)
  let S := Pq.biUnion T
  refine ⟨∑ a ∈ S, a, ⟨S, fun a ha ↦ ?_, rfl⟩, ?_⟩
  · rcases Finset.mem_biUnion.1 ha with ⟨u, hu, haT⟩
    exact (hTA u hu a haT).1
  · have hSsum : ((∑ a ∈ S, a : ℕ) : ZMod q) = (r : ZMod q) := by
      have : NeZero q := ⟨by omega⟩
      rw [Finset.sum_biUnion hTdisj, Nat.cast_sum]
      have hinner : ∀ u ∈ Pq, ((∑ a ∈ T u, a : ℕ) : ZMod q) = ((k u : ℕ) : ZMod q) * (u : ZMod q) := by
        intro u hu
        rw [Nat.cast_sum]
        calc ∑ a ∈ T u, (a : ZMod q)
            = ∑ _a ∈ T u, (u : ZMod q) := Finset.sum_congr rfl fun a ha ↦ by
                apply (ZMod.natCast_eq_natCast_iff a u q).2
                rw [Nat.ModEq, (hTA u hu a ha).2,
                  Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hu).1)]
          _ = ((T u).card : ZMod q) * (u : ZMod q) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((k u : ℕ) : ZMod q) * (u : ZMod q) := by rw [hTcard u hu]
      rw [Finset.sum_congr rfl hinner]
      have hcastZ := (ZMod.intCast_eq_intCast_iff _ _ q).2 hsum_mod_Z
      simpa using hcastZ
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ q).1 hSsum
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hr] at hmod

/-- **Corollary (`erdos_338.variants.same_order_after_finite_removal`)**:
If every `A \ F` (for finite `F`) has the same finite basis order `h`, then `A` has finite
restricted order. -/
theorem erdos_338_same_order_after_finite_removal :
    ∀ A : Set ℕ,
      (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
      ∃ t, HasRestrictedOrder A t := by
  intro A ⟨h, hh⟩
  apply erdos_338_basis_after_finite_removal
  intro F hF
  have hord := hh F hF
  by_contra hno
  push Not at hno
  have htop : basisOrder (A \ F) = ⊤ := by
    dsimp [basisOrder]
    simp [hno]
  rw [htop] at hord
  exact ENat.top_ne_natCast h hord

end Erdos338
