import Erdos143.Bipartite
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# GCD Graphs & First Iteration Propositions (Sections 6.1 & 7 of KLL25)

Implements:
- `GCDGraph`: weighted bipartite graph on positive rationals with multiplicative data `(P, f, g)`
- `quality`, `IsSubgraph`, `IsExact`, `IsNumExact`, `IsDenExact`, `restrictP` (`G_{p^k, p^ℓ}`)
- `R`, `RSharp`, `RFlat`, `IsStructured`, `RPos`, `RNeg`
- `GCDParams`: constants `τ = θ - 2 ∈ (0, 1/100)`, `M ≥ 2`, and `C₁ .. C₈`
- `quality_restrictP_div` (Lemma 7.1, `lem:InducedGraphs`)
- `unbalanced_edges_right` & `unbalanced_edges_left` (Lemmas 7.2–7.3, `lem:UnbalancedSetEdges1 & 2`)
- `main_lemma_large_prime` (Lemma 7.4, `lem:MainLem`)
- `iteration_step_1` (Proposition 6.2 / `prop:IterationStep1`)
- `small_iteration` (Lemma 7.6, `lem:SmallIteration`) & `small_primes_prop` (`prop:SmallPrimes`)
-/

namespace Erdos143

open Finset Real
open scoped Classical

/-! ### Positive / Negative Parts of Integers and Rational `p`-adic Valuations -/

def intPosPart (k : ℤ) : ℕ := (max k 0).toNat
def intNegPart (k : ℤ) : ℕ := (max (-k) 0).toNat

lemma intPosPart_eq_of_nonneg {k : ℤ} (hk : 0 ≤ k) : (intPosPart k : ℤ) = k := by
  simp only [intPosPart, max_eq_left hk, Int.toNat_of_nonneg hk]

lemma intPosPart_eq_zero_of_nonpos {k : ℤ} (hk : k ≤ 0) : intPosPart k = 0 := by
  simp only [intPosPart, max_eq_right hk]; rfl

lemma intNegPart_eq_of_nonpos {k : ℤ} (hk : k ≤ 0) : (intNegPart k : ℤ) = -k := by
  simp only [intNegPart, max_eq_left (neg_nonneg.mpr hk), Int.toNat_of_nonneg (neg_nonneg.mpr hk)]

lemma intNegPart_eq_zero_of_nonneg {k : ℤ} (hk : 0 ≤ k) : intNegPart k = 0 := by
  simp only [intNegPart, max_eq_right (neg_nonpos.mpr hk)]; rfl

lemma intPosPart_sub_intNegPart (k : ℤ) : (intPosPart k : ℤ) - (intNegPart k : ℤ) = k := by
  rcases le_total 0 k with hk | hk
  · rw [intPosPart_eq_of_nonneg hk, intNegPart_eq_zero_of_nonneg hk]; omega
  · rw [intPosPart_eq_zero_of_nonpos hk, intNegPart_eq_of_nonpos hk]; omega

lemma padicValRatInt_parts {p : ℕ} (hp : p.Prime) {v : ℚ} (hv : 0 < v) :
    v.num.natAbs.factorization p = intPosPart (padicValRatInt p v) ∧
    v.den.factorization p = intNegPart (padicValRatInt p v) := by
  have hdisj : v.num.natAbs.factorization p = 0 ∨ v.den.factorization p = 0 := by
    by_contra h
    push Not at h
    have h1 : p ∣ v.num.natAbs := (hp.dvd_iff_one_le_factorization (rat_num_pos_of_pos hv).ne').mpr (by omega)
    have h2 : p ∣ v.den := (hp.dvd_iff_one_le_factorization v.den_pos.ne').mpr (by omega)
    exact hp.not_dvd_one ((Nat.dvd_gcd h1 h2).trans (by rw [v.reduced.gcd_eq_one]))
  simp only [padicValRatInt]
  rcases hdisj with h1 | h2
  · rw [h1, Nat.cast_zero, zero_sub]
    constructor
    · rw [intPosPart_eq_zero_of_nonpos (by omega)]
    · have := intNegPart_eq_of_nonpos (k := -(v.den.factorization p : ℤ)) (by omega)
      omega
  · rw [h2, Nat.cast_zero, sub_zero]
    constructor
    · have := intPosPart_eq_of_nonneg (k := (v.num.natAbs.factorization p : ℤ)) (by omega)
      omega
    · rw [intNegPart_eq_zero_of_nonneg (by omega)]

lemma gcd_factorization_eq_min {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ha hb]; rfl

/-! ### GCD Graph Structure and Basic Definitions -/

/-- A GCD graph `G = (μ, V, W, E, P, f, g)` on positive rationals (`dfn:GCDgraph`). -/
structure GCDGraph where
  G : WBGraph ℚ
  V_pos : ∀ v ∈ G.V, 0 < v
  W_pos : ∀ w ∈ G.W, 0 < w
  P : Finset ℕ
  P_prime : ∀ p ∈ P, p.Prime
  f : ℕ → ℤ
  g : ℕ → ℤ
  num_dvd_V : ∀ p ∈ P, ∀ v ∈ G.V, p ^ intPosPart (f p) ∣ v.num.natAbs
  num_dvd_W : ∀ p ∈ P, ∀ w ∈ G.W, p ^ intPosPart (g p) ∣ w.num.natAbs
  den_dvd_V : ∀ p ∈ P, ∀ v ∈ G.V, p ^ intNegPart (f p) ∣ v.den
  den_dvd_W : ∀ p ∈ P, ∀ w ∈ G.W, p ^ intNegPart (g p) ∣ w.den
  gcd_num_exact : ∀ p ∈ P, ∀ e ∈ G.E,
    (Nat.gcd e.1.num.natAbs e.2.num.natAbs).factorization p =
      min (intPosPart (f p)) (intPosPart (g p))
  gcd_den_exact : ∀ p ∈ P, ∀ e ∈ G.E,
    (Nat.gcd e.1.den e.2.den).factorization p =
      min (intNegPart (f p)) (intNegPart (g p))

namespace GCDGraph

def NonTrivial (G : GCDGraph) : Prop := G.G.NonTrivial
def IsMaximal (θ : ℝ) (G : GCDGraph) : Prop := G.G.IsMaximal θ

def IsExact (G : GCDGraph) : Prop :=
  ∀ p ∈ G.P, (∀ v ∈ G.G.V, padicValRatInt p v = G.f p) ∧
    (∀ w ∈ G.G.W, padicValRatInt p w = G.g p)

def IsNumExact (G : GCDGraph) : Prop :=
  ∀ p ∈ G.P, (∀ v ∈ G.G.V, v.num.natAbs.factorization p = intPosPart (G.f p)) ∧
    (∀ w ∈ G.G.W, w.num.natAbs.factorization p = intPosPart (G.g p))

def IsDenExact (G : GCDGraph) : Prop :=
  ∀ p ∈ G.P, (∀ v ∈ G.G.V, v.den.factorization p = intNegPart (G.f p)) ∧
    (∀ w ∈ G.G.W, w.den.factorization p = intNegPart (G.g p))

lemma IsExact.isNumExact {G : GCDGraph} (h : G.IsExact) : G.IsNumExact := by
  intro p hp
  have hpp := G.P_prime p hp
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · rw [(padicValRatInt_parts hpp (G.V_pos v hv)).1, (h p hp).1 v hv]
  · rw [(padicValRatInt_parts hpp (G.W_pos w hw)).1, (h p hp).2 w hw]

/-- `θ`-quality `q^(θ)(G) = μ^(θ)(G) * ∏_{p ∈ P} p^{|f(p) - g(p)|}` (`dfn:quality`). -/
noncomputable def quality (θ : ℝ) (G : GCDGraph) : ℝ :=
  G.G.thetaWeight θ * ∏ p ∈ G.P, (p : ℝ) ^ (G.f p - G.g p).natAbs

lemma quality_nonneg (θ : ℝ) (G : GCDGraph) : 0 ≤ G.quality θ :=
  mul_nonneg (G.G.thetaWeight_nonneg θ) (prod_nonneg fun p _ => by positivity)

lemma quality_pos_of_nonTrivial (θ : ℝ) {G : GCDGraph} (hG : G.NonTrivial) :
    0 < G.quality θ :=
  mul_pos (WBGraph.thetaWeight_pos_of_nonTrivial θ hG)
    (prod_pos fun p hp => pow_pos (by exact_mod_cast (G.P_prime p hp).pos) _)

lemma nonTrivial_of_quality_pos {θ : ℝ} (hθ : 0 < θ) {G : GCDGraph} (hq : 0 < G.quality θ) :
    G.NonTrivial := by
  by_contra h
  have h0 := WBGraph.thetaWeight_eq_zero_of_not_nonTrivial hθ h
  simp only [quality, h0, zero_mul] at hq
  linarith

/-- GCD subgraph relation (`dfn:GCDsubgraph`). -/
def IsSubgraph (G' G : GCDGraph) : Prop :=
  G'.G.IsSubgraph G.G ∧ G.P ⊆ G'.P ∧
    (∀ p ∈ G.P, G'.f p = G.f p) ∧ (∀ p ∈ G.P, G'.g p = G.g p)

lemma IsSubgraph.refl (G : GCDGraph) : G.IsSubgraph G :=
  ⟨WBGraph.IsSubgraph.refl G.G, Subset.rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma IsSubgraph.trans {G₁ G₂ G₃ : GCDGraph} (h1 : G₁.IsSubgraph G₂) (h2 : G₂.IsSubgraph G₃) :
    G₁.IsSubgraph G₃ :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1,
   fun p hp => (h1.2.2.1 p (h2.2.1 hp)).trans (h2.2.2.1 p hp),
   fun p hp => (h1.2.2.2 p (h2.2.1 hp)).trans (h2.2.2.2 p hp)⟩

def IsExactSubgraph (G' G : GCDGraph) : Prop :=
  G'.IsSubgraph G ∧
    ∀ p ∈ G'.P \ G.P, (∀ v ∈ G'.G.V, padicValRatInt p v = G'.f p) ∧
      (∀ w ∈ G'.G.W, padicValRatInt p w = G'.g p)

def IsNumExactSubgraph (G' G : GCDGraph) : Prop :=
  G'.IsSubgraph G ∧
    ∀ p ∈ G'.P \ G.P, (∀ v ∈ G'.G.V, v.num.natAbs.factorization p = intPosPart (G'.f p)) ∧
      (∀ w ∈ G'.G.W, w.num.natAbs.factorization p = intPosPart (G'.g p))

def IsDenExactSubgraph (G' G : GCDGraph) : Prop :=
  G'.IsSubgraph G ∧
    ∀ p ∈ G'.P \ G.P, (∀ v ∈ G'.G.V, v.den.factorization p = intNegPart (G'.f p)) ∧
      (∀ w ∈ G'.G.W, w.den.factorization p = intNegPart (G'.g p))

lemma IsExactSubgraph.isNumExactSubgraph {G' G : GCDGraph} (h : G'.IsExactSubgraph G) :
    G'.IsNumExactSubgraph G := by
  refine ⟨h.1, fun p hp => ?_⟩
  have hpp := G'.P_prime p (mem_sdiff.mp hp).1
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · rw [(padicValRatInt_parts hpp (G'.V_pos v hv)).1, (h.2 p hp).1 v hv]
  · rw [(padicValRatInt_parts hpp (G'.W_pos w hw)).1, (h.2 p hp).2 w hw]

lemma IsExactSubgraph.isExact {G' G : GCDGraph} (h : G'.IsExactSubgraph G) (hG : G.IsExact) :
    G'.IsExact := by
  intro p hp
  by_cases hpG : p ∈ G.P
  · rw [h.1.2.2.1 p hpG, h.1.2.2.2 p hpG]
    exact ⟨fun v hv => (hG p hpG).1 v (h.1.1.2.1 hv), fun w hw => (hG p hpG).2 w (h.1.1.2.2.1 hw)⟩
  · exact h.2 p (mem_sdiff.mpr ⟨hp, hpG⟩)

lemma IsNumExactSubgraph.isNumExact {G' G : GCDGraph} (h : G'.IsNumExactSubgraph G) (hG : G.IsNumExact) :
    G'.IsNumExact := by
  intro p hp
  by_cases hpG : p ∈ G.P
  · rw [h.1.2.2.1 p hpG, h.1.2.2.2 p hpG]
    exact ⟨fun v hv => (hG p hpG).1 v (h.1.1.2.1 hv), fun w hw => (hG p hpG).2 w (h.1.1.2.2.1 hw)⟩
  · exact h.2 p (mem_sdiff.mpr ⟨hp, hpG⟩)

/-- Lift a `WBGraph` subgraph of `G.G` to a `GCDGraph` with the same multiplicative data `(P, f, g)`. -/
def ofWBSubgraph (G : GCDGraph) {H : WBGraph ℚ} (hH : H.IsSubgraph G.G) : GCDGraph where
  G := H
  V_pos := fun v hv => G.V_pos v (hH.2.1 hv)
  W_pos := fun w hw => G.W_pos w (hH.2.2.1 hw)
  P := G.P
  P_prime := G.P_prime
  f := G.f
  g := G.g
  num_dvd_V := fun p hp v hv => G.num_dvd_V p hp v (hH.2.1 hv)
  num_dvd_W := fun p hp w hw => G.num_dvd_W p hp w (hH.2.2.1 hw)
  den_dvd_V := fun p hp v hv => G.den_dvd_V p hp v (hH.2.1 hv)
  den_dvd_W := fun p hp w hw => G.den_dvd_W p hp w (hH.2.2.1 hw)
  gcd_num_exact := fun p hp e he => G.gcd_num_exact p hp e (hH.2.2.2 he)
  gcd_den_exact := fun p hp e he => G.gcd_den_exact p hp e (hH.2.2.2 he)

lemma ofWBSubgraph_isExactSubgraph (G : GCDGraph) {H : WBGraph ℚ} (hH : H.IsSubgraph G.G) :
    (G.ofWBSubgraph hH).IsExactSubgraph G := by
  refine ⟨⟨hH, Subset.rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun p hp => ?_⟩
  simp [ofWBSubgraph] at hp

/-- Pass to a `θ`-maximal GCD subgraph with the same multiplicative data `(P, f, g)`. -/
lemma exists_maximal_gcd_subgraph (θ : ℝ) (G : GCDGraph) :
    ∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧
      G'.IsMaximal θ ∧ G.quality θ ≤ G'.quality θ := by
  obtain ⟨H, hHsub, hHmax, hHtw⟩ := WBGraph.exists_maximal_subgraph θ G.G
  refine ⟨G.ofWBSubgraph hHsub, G.ofWBSubgraph_isExactSubgraph hHsub, rfl, rfl, rfl, hHmax, ?_⟩
  simp only [quality, ofWBSubgraph]
  exact mul_le_mul_of_nonneg_right hHtw (prod_nonneg fun p _ => by positivity)

/-- Valuation fibers `V_{p^k}`, `W_{p^ℓ}`, `E_{p^k, p^ℓ}` (`def:special graphs`). -/
def Vp (G : GCDGraph) (p : ℕ) (k : ℤ) : Finset ℚ :=
  G.G.V.filter (fun v => padicValRatInt p v = k)

def Wp (G : GCDGraph) (p : ℕ) (l : ℤ) : Finset ℚ :=
  G.G.W.filter (fun w => padicValRatInt p w = l)

def Ep (G : GCDGraph) (p : ℕ) (k l : ℤ) : Finset (ℚ × ℚ) :=
  G.G.inducedEdges (G.Vp p k) (G.Wp p l)

/-- Special GCD subgraph `G_{p^k, p^ℓ}` (`def:special graphs`). -/
def restrictP (G : GCDGraph) (p : ℕ) (hp : p.Prime) (hp_not : p ∉ G.P) (k l : ℤ) : GCDGraph where
  G := G.G.induce (G.Vp p k) (G.Wp p l)
  V_pos := fun v hv => G.V_pos v (filter_subset _ _ hv)
  W_pos := fun w hw => G.W_pos w (filter_subset _ _ hw)
  P := insert p G.P
  P_prime := fun q hq => by rcases mem_insert.mp hq with rfl | hq'; exact hp; exact G.P_prime q hq'
  f := Function.update G.f p k
  g := Function.update G.g p l
  num_dvd_V := fun q hq v hv => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hv_val : padicValRatInt q v = k := (mem_filter.mp hv).2
      have hpart := (padicValRatInt_parts hp (G.V_pos v (filter_subset _ _ hv))).1
      rw [hv_val] at hpart
      rw [← hpart]
      exact Nat.ordProj_dvd v.num.natAbs q
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.num_dvd_V q hq' v (filter_subset _ _ hv)
  num_dvd_W := fun q hq w hw => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hw_val : padicValRatInt q w = l := (mem_filter.mp hw).2
      have hpart := (padicValRatInt_parts hp (G.W_pos w (filter_subset _ _ hw))).1
      rw [hw_val] at hpart
      rw [← hpart]
      exact Nat.ordProj_dvd w.num.natAbs q
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.num_dvd_W q hq' w (filter_subset _ _ hw)
  den_dvd_V := fun q hq v hv => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hv_val : padicValRatInt q v = k := (mem_filter.mp hv).2
      have hpart := (padicValRatInt_parts hp (G.V_pos v (filter_subset _ _ hv))).2
      rw [hv_val] at hpart
      rw [← hpart]
      exact Nat.ordProj_dvd v.den q
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.den_dvd_V q hq' v (filter_subset _ _ hv)
  den_dvd_W := fun q hq w hw => by
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hw_val : padicValRatInt q w = l := (mem_filter.mp hw).2
      have hpart := (padicValRatInt_parts hp (G.W_pos w (filter_subset _ _ hw))).2
      rw [hw_val] at hpart
      rw [← hpart]
      exact Nat.ordProj_dvd w.den q
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.den_dvd_W q hq' w (filter_subset _ _ hw)
  gcd_num_exact := fun q hq e he => by
    have heE : e ∈ G.G.E := (mem_inter.mp he).1
    have he1 : e.1 ∈ G.Vp p k := (mem_product.mp (mem_inter.mp he).2).1
    have he2 : e.2 ∈ G.Wp p l := (mem_product.mp (mem_inter.mp he).2).2
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      have hpos1 := rat_num_pos_of_pos (G.V_pos e.1 (filter_subset _ _ he1))
      have hpos2 := rat_num_pos_of_pos (G.W_pos e.2 (filter_subset _ _ he2))
      rw [gcd_factorization_eq_min hpos1.ne' hpos2.ne',
          (padicValRatInt_parts hp (G.V_pos e.1 (filter_subset _ _ he1))).1,
          (padicValRatInt_parts hp (G.W_pos e.2 (filter_subset _ _ he2))).1,
          (mem_filter.mp he1).2, (mem_filter.mp he2).2]
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.gcd_num_exact q hq' e heE
  gcd_den_exact := fun q hq e he => by
    have heE : e ∈ G.G.E := (mem_inter.mp he).1
    have he1 : e.1 ∈ G.Vp p k := (mem_product.mp (mem_inter.mp he).2).1
    have he2 : e.2 ∈ G.Wp p l := (mem_product.mp (mem_inter.mp he).2).2
    rcases mem_insert.mp hq with rfl | hq'
    · simp only [Function.update_self]
      rw [gcd_factorization_eq_min e.1.den_pos.ne' e.2.den_pos.ne',
          (padicValRatInt_parts hp (G.V_pos e.1 (filter_subset _ _ he1))).2,
          (padicValRatInt_parts hp (G.W_pos e.2 (filter_subset _ _ he2))).2,
          (mem_filter.mp he1).2, (mem_filter.mp he2).2]
    · have hne : q ≠ p := fun h => hp_not (h ▸ hq')
      simp only [Function.update_of_ne hne]
      exact G.gcd_den_exact q hq' e heE

lemma restrictP_isExactSubgraph (G : GCDGraph) (p : ℕ) (hp : p.Prime) (hp_not : p ∉ G.P) (k l : ℤ) :
    (G.restrictP p hp hp_not k l).IsExactSubgraph G := by
  refine ⟨⟨WBGraph.induce_isSubgraph (filter_subset _ _) (filter_subset _ _),
    subset_insert p G.P,
    fun q hq => Function.update_of_ne (show q ≠ p from fun h => hp_not (h ▸ hq)) _ _,
    fun q hq => Function.update_of_ne (show q ≠ p from fun h => hp_not (h ▸ hq)) _ _⟩, fun q hq => ?_⟩
  simp only [restrictP, mem_sdiff, mem_insert] at hq
  have hqp : q = p := by rcases hq.1 with rfl | h; rfl; exact absurd h hq.2
  subst hqp
  simp only [restrictP, WBGraph.induce, Function.update_self]
  exact ⟨fun v hv => (mem_filter.mp hv).2, fun w hw => (mem_filter.mp hw).2⟩

/-- `R(G)`: primes not in `P` dividing `gcd(a, b) * gcd(q, r)` for some edge `(a/q, b/r) ∈ E` (`dfn:R(G)`). -/
def R (G : GCDGraph) : Finset ℕ :=
  (G.G.E.biUnion fun e => (Nat.gcd e.1.num.natAbs e.2.num.natAbs * Nat.gcd e.1.den e.2.den).primeFactors) \ G.P

lemma mem_R_iff {G : GCDGraph} {p : ℕ} :
    p ∈ G.R ↔ p.Prime ∧ p ∉ G.P ∧ ∃ e ∈ G.G.E,
      p ∣ Nat.gcd e.1.num.natAbs e.2.num.natAbs * Nat.gcd e.1.den e.2.den := by
  simp only [R, mem_sdiff, mem_biUnion, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨e, he, hp, hdvd, _⟩, hp_not⟩
    exact ⟨hp, hp_not, e, he, hdvd⟩
  · rintro ⟨hp, hp_not, e, he, hdvd⟩
    have hv := G.V_pos e.1 (mem_product.mp (G.G.E_sub he)).1
    have hw := G.W_pos e.2 (mem_product.mp (G.G.E_sub he)).2
    have hne : Nat.gcd e.1.num.natAbs e.2.num.natAbs * Nat.gcd e.1.den e.2.den ≠ 0 :=
      mul_ne_zero (Nat.gcd_pos_of_pos_left _ (rat_num_pos_of_pos hv)).ne'
        (Nat.gcd_pos_of_pos_left _ e.1.den_pos).ne'
    exact ⟨⟨e, he, hp, hdvd, hne⟩, hp_not⟩

lemma R_mono_subgraph {G' G : GCDGraph} (h : G'.IsSubgraph G) :
    G'.R ⊆ G.R \ (G'.P \ G.P) := by
  intro p hp
  rw [mem_R_iff] at hp
  rw [mem_sdiff, mem_R_iff]
  refine ⟨⟨hp.1, fun hpG => hp.2.1 (h.2.1 hpG), ?_⟩, fun hmem => hp.2.1 (mem_sdiff.mp hmem).1⟩
  obtain ⟨e, he, hdvd⟩ := hp.2.2
  exact ⟨e, h.1.2.2.2 he, hdvd⟩

lemma R_subset_of_subgraph {G' G : GCDGraph} (h : G'.IsSubgraph G) : G'.R ⊆ G.R :=
  (R_mono_subgraph h).trans sdiff_subset

lemma R_restrictP_subset (G : GCDGraph) (p : ℕ) (hp : p.Prime) (hp_not : p ∉ G.P) (k l : ℤ) :
    (G.restrictP p hp hp_not k l).R ⊆ G.R.erase p := by
  intro q hq
  have hsub := R_mono_subgraph (G.restrictP_isExactSubgraph p hp hp_not k l).1 hq
  rw [mem_sdiff] at hsub
  refine mem_erase.mpr ⟨fun heq => hsub.2 (mem_sdiff.mpr ⟨by rw [heq]; exact mem_insert_self p G.P, heq ▸ hp_not⟩), hsub.1⟩

/-- Parameters `(θ, M)` and constants `C₁ .. C₈` from `eq:CDefs` of KLL25. -/
structure GCDParams where
  θ : ℝ
  M : ℝ
  hτ_pos : 0 < θ - 2
  hτ_lt : θ - 2 < 1 / 100
  hM : 2 ≤ M

namespace GCDParams

def τ (P : GCDParams) : ℝ := P.θ - 2
noncomputable def C₁ (P : GCDParams) : ℝ := 10 ^ 4 / P.τ
noncomputable def C₂ (P : GCDParams) : ℝ := 10 * P.M * P.C₁ ^ 3
noncomputable def C₃ (P : GCDParams) : ℝ := 10 ^ 3 * P.C₁ ^ 3
noncomputable def C₄ (P : GCDParams) : ℝ := 10 ^ 10 * P.M ^ 2 * P.C₂ ^ 2
noncomputable def C₅ (P : GCDParams) : ℝ := max P.C₃ ((50 * Real.log P.C₄) ^ 3)
noncomputable def C₆ (P : GCDParams) : ℝ := max P.C₄ (max (10 ^ 4 * P.M * P.C₂) (P.C₂ ^ (10 / P.τ)))
noncomputable def C₇ (P : GCDParams) : ℝ := P.C₅ ^ P.C₆
noncomputable def C₈ (P : GCDParams) : ℝ := 100 * P.M * P.C₂

lemma τ_pos (P : GCDParams) : 0 < P.τ := P.hτ_pos
lemma τ_lt (P : GCDParams) : P.τ < 1 / 100 := P.hτ_lt
lemma θ_eq (P : GCDParams) : P.θ = 2 + P.τ := by simp [τ]
lemma θ_gt_two (P : GCDParams) : 2 < P.θ := by linarith [P.hτ_pos]
lemma θ_lt (P : GCDParams) : P.θ < 2.01 := by linarith [P.hτ_lt]

lemma C₁_ge (P : GCDParams) : 10 ^ 6 ≤ P.C₁ := by
  simp only [C₁, τ]
  rw [le_div_iff₀ P.hτ_pos]
  linarith [P.hτ_lt]

lemma C₂_ge (P : GCDParams) : 10 ^ 19 ≤ P.C₂ := by
  simp only [C₂]
  have h1 := P.C₁_ge
  have h2 := P.hM
  have h3 : (10 ^ 6 : ℝ) ^ 3 ≤ P.C₁ ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  nlinarith

lemma C₃_ge (P : GCDParams) : 10 ^ 21 ≤ P.C₃ := by
  simp only [C₃]
  have h3 : (10 ^ 6 : ℝ) ^ 3 ≤ P.C₁ ^ 3 := pow_le_pow_left₀ (by norm_num) P.C₁_ge 3
  nlinarith

lemma C₄_pos (P : GCDParams) : 0 < P.C₄ := by
  have := P.C₂_ge; have := P.hM; simp only [C₄]; positivity

lemma C₅_ge_C₃ (P : GCDParams) : P.C₃ ≤ P.C₅ := le_max_left _ _
lemma C₅_pos (P : GCDParams) : 0 < P.C₅ := lt_of_lt_of_le (by linarith [P.C₃_ge]) P.C₅_ge_C₃
lemma C₆_ge_C₄ (P : GCDParams) : P.C₄ ≤ P.C₆ := le_max_left _ _
lemma C₆_ge_C₂_pow (P : GCDParams) : P.C₂ ^ (10 / P.τ) ≤ P.C₆ :=
  (le_max_right _ _).trans (le_max_right _ _)
lemma C₆_ge_C₂ (P : GCDParams) : P.C₂ ≤ P.C₆ := by
  have h1 : P.C₂ ≤ 10 ^ 4 * P.M * P.C₂ := by have := P.C₂_ge; have := P.hM; nlinarith
  exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
lemma C₇_pos (P : GCDParams) : 0 < P.C₇ := Real.rpow_pos_of_pos P.C₅_pos _

end GCDParams

/-- `R^♯_{θ, M}(G)` and `R^♭_{θ, M}(G)` (`dfn:R(G)`). -/
noncomputable def RSharp (P : GCDParams) (G : GCDGraph) : Finset ℕ :=
  G.R.filter fun p =>
    (∃ k : ℤ,
      WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V ≥ 1 - P.C₂ / p ∧
      WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W ≥ 1 - P.C₂ / p) ∧
    (∀ (hp : p.Prime) (hnot : p ∉ G.P) (i j : ℤ), i ≠ j →
      (G.restrictP p hp hnot i j).quality P.θ < P.M * G.quality P.θ)

noncomputable def RFlat (P : GCDParams) (G : GCDGraph) : Finset ℕ :=
  G.R \ G.RSharp P

/-- Structured GCD graph (`dfn:structured-GCD-graph`). -/
def IsStructured (G : GCDGraph) : Prop :=
  ∀ p ∈ G.R, ∃ k : ℤ, ∀ e ∈ G.G.E,
    (padicValRatInt p e.1 - k, padicValRatInt p e.2 - k) ∈
      ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))

lemma IsStructured.of_subgraph {G' G : GCDGraph} (h : G'.IsSubgraph G) (hs : G.IsStructured) :
    G'.IsStructured := fun p hp => by
  obtain ⟨k, hk⟩ := hs p (R_subset_of_subgraph h hp)
  exact ⟨k, fun e he => hk e (h.1.2.2.2 he)⟩

/-- Remark 6.2(c): In a structured GCD graph, `k_p ≠ 0` for every `p ∈ R(G)`. -/
lemma structured_k_ne_zero {G : GCDGraph} {p : ℕ} (hp : p ∈ G.R) {k : ℤ}
    (hk : ∀ e ∈ G.G.E, (padicValRatInt p e.1 - k, padicValRatInt p e.2 - k) ∈
      ({(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)} : Set (ℤ × ℤ))) : k ≠ 0 := by
  rintro rfl
  obtain ⟨hpp, _, e, he, hdvd⟩ := mem_R_iff.mp hp
  have hmem := hk e he
  simp only [sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hv := G.V_pos e.1 (mem_product.mp (G.G.E_sub he)).1
  have hw := G.W_pos e.2 (mem_product.mp (G.G.E_sub he)).2
  rcases hpp.dvd_mul.mp hdvd with h1 | h2
  · have ha : 0 < padicValRatInt p e.1 := (padicValRatInt_pos_iff hpp hv).mpr (h1.trans (Nat.gcd_dvd_left _ _))
    have hb : 0 < padicValRatInt p e.2 := (padicValRatInt_pos_iff hpp hw).mpr (h1.trans (Nat.gcd_dvd_right _ _))
    omega
  · have hq : padicValRatInt p e.1 < 0 := (padicValRatInt_neg_iff hpp).mpr (h2.trans (Nat.gcd_dvd_left _ _))
    have hr : padicValRatInt p e.2 < 0 := (padicValRatInt_neg_iff hpp).mpr (h2.trans (Nat.gcd_dvd_right _ _))
    omega

/-- `R_+(G)` and `R_-(G)` for structured GCD graphs (`dfn:R(G) of structured`). -/
def RPos (G : GCDGraph) : Finset ℕ :=
  G.R.filter fun p => ∀ e ∈ G.G.E, 0 ≤ padicValRatInt p e.1 ∧ 0 ≤ padicValRatInt p e.2

def RNeg (G : GCDGraph) : Finset ℕ :=
  G.R.filter fun p => ∀ e ∈ G.G.E, padicValRatInt p e.1 ≤ 0 ∧ padicValRatInt p e.2 ≤ 0

lemma RPos_mono_subgraph {G' G : GCDGraph} (h : G'.IsSubgraph G) (hs : G.IsStructured) :
    G'.RPos ⊆ G.RPos := by
  intro p hp
  rw [RPos, mem_filter] at hp ⊢
  have hpG : p ∈ G.R := R_subset_of_subgraph h hp.1
  refine ⟨hpG, ?_⟩
  obtain ⟨k, hk⟩ := hs p hpG
  have hk_ne := structured_k_ne_zero hpG hk
  -- Since `p ∈ G'.R`, there is an edge `e ∈ G'.E` with `p ∣ gcd(a,b)*gcd(q,r)`, so not both valuations are 0
  obtain ⟨hpp, _, e, he, hdvd⟩ := mem_R_iff.mp hp.1
  have hge := hp.2 e he
  have hmem := hk e (h.1.2.2.2 he)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hk_pos : 0 < k := by
    by_contra hle; push Not at hle
    have hkn : k ≤ -1 := by omega
    -- Then `e_p(e.1) ≤ 0` and `e_p(e.2) ≤ 0`, so `e_p(e.1) = 0` and `e_p(e.2) = 0`, contradicting `hdvd`!
    have h01 : padicValRatInt p e.1 = 0 := by omega
    have h02 : padicValRatInt p e.2 = 0 := by omega
    have hv := G'.V_pos e.1 (mem_product.mp (G'.G.E_sub he)).1
    have hw := G'.W_pos e.2 (mem_product.mp (G'.G.E_sub he)).2
    rcases hpp.dvd_mul.mp hdvd with h1 | h2
    · exact absurd ((padicValRatInt_pos_iff hpp hv).mpr (h1.trans (Nat.gcd_dvd_left _ _))) (by omega)
    · exact absurd ((padicValRatInt_neg_iff hpp).mpr (h2.trans (Nat.gcd_dvd_left _ _))) (by omega)
  intro e' he'
  have hmem' := hk e' he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
  omega

lemma RNeg_mono_subgraph {G' G : GCDGraph} (h : G'.IsSubgraph G) (hs : G.IsStructured) :
    G'.RNeg ⊆ G.RNeg := by
  intro p hp
  rw [RNeg, mem_filter] at hp ⊢
  have hpG : p ∈ G.R := R_subset_of_subgraph h hp.1
  refine ⟨hpG, ?_⟩
  obtain ⟨k, hk⟩ := hs p hpG
  have hk_ne := structured_k_ne_zero hpG hk
  obtain ⟨hpp, _, e, he, hdvd⟩ := mem_R_iff.mp hp.1
  have hle := hp.2 e he
  have hmem := hk e (h.1.2.2.2 he)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hk_neg : k < 0 := by
    by_contra hge; push Not at hge
    have hkp : 1 ≤ k := by omega
    have h01 : padicValRatInt p e.1 = 0 := by omega
    have h02 : padicValRatInt p e.2 = 0 := by omega
    have hv := G'.V_pos e.1 (mem_product.mp (G'.G.E_sub he)).1
    have hw := G'.W_pos e.2 (mem_product.mp (G'.G.E_sub he)).2
    rcases hpp.dvd_mul.mp hdvd with h1 | h2
    · exact absurd ((padicValRatInt_pos_iff hpp hv).mpr (h1.trans (Nat.gcd_dvd_left _ _))) (by omega)
    · exact absurd ((padicValRatInt_neg_iff hpp).mpr (h2.trans (Nat.gcd_dvd_left _ _))) (by omega)
  intro e' he'
  have hmem' := hk e' he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
  omega

/-! ### Lemma 7.1 (`lem:InducedGraphs`): Quality Ratio Formula -/

/-- Lemma 7.1 (`lem:InducedGraphs`): Exact quality ratio of `G_{p^k, p^ℓ}` over `G`. -/
lemma quality_restrictP_div {θ : ℝ} (hθ : 1 < θ) {G : GCDGraph} (hG : G.NonTrivial)
    {p : ℕ} (hp : p.Prime) (hp_not : p ∉ G.P) (k l : ℤ)
    (hV : 0 < WBGraph.vWeight G.G.μ (G.Vp p k)) (hW : 0 < WBGraph.vWeight G.G.μ (G.Wp p l)) :
    (G.restrictP p hp hp_not k l).quality θ / G.quality θ =
      (WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E) ^ θ *
      (WBGraph.vWeight G.G.μ G.G.V / WBGraph.vWeight G.G.μ (G.Vp p k)) ^ (θ - 1) *
      (WBGraph.vWeight G.G.μ G.G.W / WBGraph.vWeight G.G.μ (G.Wp p l)) ^ (θ - 1) *
      (p : ℝ) ^ (k - l).natAbs := by
  have hprod_eq : ∏ q ∈ insert p G.P, (q : ℝ) ^ (Function.update G.f p k q - Function.update G.g p l q).natAbs =
      (p : ℝ) ^ (k - l).natAbs * ∏ q ∈ G.P, (q : ℝ) ^ (G.f q - G.g q).natAbs := by
    rw [prod_insert hp_not, Function.update_self, Function.update_self]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    have hne : q ≠ p := fun h => hp_not (h ▸ hq)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  have hprod_pos : 0 < ∏ q ∈ G.P, (q : ℝ) ^ (G.f q - G.g q).natAbs :=
    prod_pos fun q hq => pow_pos (by exact_mod_cast (G.P_prime q hq).pos) _
  set H := G.restrictP p hp hp_not k l
  by_cases hH : H.NonTrivial
  · have htwG := WBGraph.thetaWeight_eq_div θ hG
    have htwH := WBGraph.thetaWeight_eq_div θ hH
    change H.quality θ / G.quality θ = _
    simp only [quality]
    rw [htwG, htwH]
    simp only [H, restrictP, WBGraph.induce, hprod_eq]
    have hE_pos := hG.eWeight_pos
    have hV_pos := hG.vWeight_V_pos
    have hW_pos := hG.vWeight_W_pos
    have hEH_nn : 0 ≤ WBGraph.eWeight G.G.μ (G.Ep p k l) := WBGraph.eWeight_nonneg G.G.μ_pos _
    rw [Real.div_rpow hEH_nn hE_pos.le, Real.div_rpow hV_pos.le hV.le, Real.div_rpow hW_pos.le hW.le]
    have h1 : WBGraph.eWeight G.G.μ G.G.E ^ θ ≠ 0 := (Real.rpow_pos_of_pos hE_pos _).ne'
    have h2 : WBGraph.vWeight G.G.μ G.G.V ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hV_pos _).ne'
    have h3 : WBGraph.vWeight G.G.μ G.G.W ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hW_pos _).ne'
    have h4 : WBGraph.vWeight G.G.μ (G.Vp p k) ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
    have h5 : WBGraph.vWeight G.G.μ (G.Wp p l) ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hW _).ne'
    change (WBGraph.eWeight G.G.μ (G.Ep p k l) ^ θ / (WBGraph.vWeight G.G.μ (G.Vp p k) ^ (θ - 1) * WBGraph.vWeight G.G.μ (G.Wp p l) ^ (θ - 1))) * _ / _ = _
    field_simp
  · have hE0 : WBGraph.eWeight G.G.μ (G.Ep p k l) = 0 := by
      have hemp : G.Ep p k l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      simp [WBGraph.eWeight, hemp]
    have htw0 : H.G.thetaWeight θ = 0 := WBGraph.thetaWeight_eq_zero_of_not_nonTrivial (by linarith) hH
    simp only [quality, htw0, zero_mul, zero_div, hE0, Real.zero_rpow (by linarith : θ ≠ 0)]

/-- Consequence of Lemma 7.1: `μ(E_{p^k, p^ℓ})/μ(E)` bound from a quality upper bound (even if fibers are empty!). -/
lemma edge_ratio_le_of_quality_le {θ : ℝ} (hθ : 1 < θ) {G : GCDGraph} (hG : G.NonTrivial)
    {p : ℕ} (hp : p.Prime) (hp_not : p ∉ G.P) (k l : ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hq : (G.restrictP p hp hp_not k l).quality θ ≤ K * G.quality θ) :
    WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E ≤
      K ^ (1 / θ) *
      (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ ((θ - 1) / θ) *
      (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((θ - 1) / θ) *
      (p : ℝ) ^ (-((k - l).natAbs : ℝ) / θ) := by
  by_cases hE : (G.Ep p k l).Nonempty
  · obtain ⟨e, he⟩ := hE
    have hV : 0 < WBGraph.vWeight G.G.μ (G.Vp p k) :=
      (WBGraph.vWeight_pos_iff G.G.μ_pos).mpr ⟨e.1, (mem_product.mp (mem_inter.mp he).2).1⟩
    have hW : 0 < WBGraph.vWeight G.G.μ (G.Wp p l) :=
      (WBGraph.vWeight_pos_iff G.G.μ_pos).mpr ⟨e.2, (mem_product.mp (mem_inter.mp he).2).2⟩
    have hq_div : (G.restrictP p hp hp_not k l).quality θ / G.quality θ ≤ K :=
      (div_le_iff₀ (quality_pos_of_nonTrivial θ hG)).mpr hq
    rw [quality_restrictP_div hθ hG hp hp_not k l hV hW] at hq_div
    have hV_pos := hG.vWeight_V_pos
    have hW_pos := hG.vWeight_W_pos
    have hE_pos := hG.eWeight_pos
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpow : (WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E) ^ θ ≤
        K * (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ (θ - 1) *
          (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ (θ - 1) *
          ((p : ℝ) ^ (k - l).natAbs)⁻¹ := by
      have h1 : (WBGraph.vWeight G.G.μ G.G.V / WBGraph.vWeight G.G.μ (G.Vp p k)) ^ (θ - 1) =
          ((WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ (θ - 1))⁻¹ := by
        rw [← Real.inv_rpow (div_nonneg hV.le hV_pos.le), inv_div]
      have h2 : (WBGraph.vWeight G.G.μ G.G.W / WBGraph.vWeight G.G.μ (G.Wp p l)) ^ (θ - 1) =
          ((WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ (θ - 1))⁻¹ := by
        rw [← Real.inv_rpow (div_nonneg hW.le hW_pos.le), inv_div]
      rw [h1, h2] at hq_div
      have hp1 : 0 < (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ (θ - 1) :=
        Real.rpow_pos_of_pos (div_pos hV hV_pos) _
      have hp2 : 0 < (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ (θ - 1) :=
        Real.rpow_pos_of_pos (div_pos hW hW_pos) _
      have hp3 : 0 < (p : ℝ) ^ (k - l).natAbs := pow_pos hp_pos _
      have hmul := mul_le_mul_of_nonneg_right hq_div (mul_pos (mul_pos hp1 hp2) (inv_pos.mpr hp3)).le
      have hlhs : (WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E) ^ θ *
          ((WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ (θ - 1))⁻¹ *
          ((WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ (θ - 1))⁻¹ *
          (p : ℝ) ^ (k - l).natAbs *
          (((WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ (θ - 1)) *
           ((WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ (θ - 1)) *
           ((p : ℝ) ^ (k - l).natAbs)⁻¹) =
          (WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E) ^ θ := by
        field_simp
      rw [hlhs] at hmul
      linarith
    have htake := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (WBGraph.eWeight_nonneg G.G.μ_pos _) hE_pos.le) _)
      hpow (show 0 ≤ 1 / θ by positivity)
    rw [← Real.rpow_mul (div_nonneg (WBGraph.eWeight_nonneg G.G.μ_pos _) hE_pos.le),
        mul_one_div_cancel (by linarith), Real.rpow_one] at htake
    refine htake.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hK (by positivity),
        ← Real.rpow_mul (div_nonneg hV.le hV_pos.le),
        ← Real.rpow_mul (div_nonneg hW.le hW_pos.le),
        mul_one_div]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_one_div]
  · have hemp : G.Ep p k l = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [hemp, WBGraph.eWeight, sum_empty, zero_div]
    have hV_nn : 0 ≤ WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V :=
      div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) (WBGraph.vWeight_nonneg G.G.μ_pos _)
    have hW_nn : 0 ≤ WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W :=
      div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) (WBGraph.vWeight_nonneg G.G.μ_pos _)
    positivity

/-! ### Partition Identities for Valuation Fibers -/

def valSupport (G : GCDGraph) (p : ℕ) : Finset ℤ :=
  G.G.V.image (padicValRatInt p) ∪ G.G.W.image (padicValRatInt p)

lemma sum_vWeight_Vp (G : GCDGraph) (p : ℕ) :
    ∑ k ∈ G.valSupport p, WBGraph.vWeight G.G.μ (G.Vp p k) = WBGraph.vWeight G.G.μ G.G.V := by
  simp only [WBGraph.vWeight, Vp]
  rw [← sum_fiberwise_of_maps_to (g := padicValRatInt p) (t := G.valSupport p)
    (fun v hv => mem_union_left _ (mem_image_of_mem _ hv))]

lemma sum_vWeight_Wp (G : GCDGraph) (p : ℕ) :
    ∑ l ∈ G.valSupport p, WBGraph.vWeight G.G.μ (G.Wp p l) = WBGraph.vWeight G.G.μ G.G.W := by
  simp only [WBGraph.vWeight, Wp]
  rw [← sum_fiberwise_of_maps_to (g := padicValRatInt p) (t := G.valSupport p)
    (fun w hw => mem_union_right _ (mem_image_of_mem _ hw))]

lemma sum_eWeight_Ep (G : GCDGraph) (p : ℕ) :
    ∑ k ∈ G.valSupport p, ∑ l ∈ G.valSupport p, WBGraph.eWeight G.G.μ (G.Ep p k l) =
      WBGraph.eWeight G.G.μ G.G.E := by
  rw [← sum_product']
  simp only [WBGraph.eWeight, Ep, WBGraph.inducedEdges, Vp, Wp]
  have heq : ∀ e ∈ G.G.E, (padicValRatInt p e.1, padicValRatInt p e.2) ∈ G.valSupport p ×ˢ G.valSupport p := by
    intro e he
    have hp := mem_product.mp (G.G.E_sub he)
    exact mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ hp.1),
      mem_union_right _ (mem_image_of_mem _ hp.2)⟩
  rw [← sum_fiberwise_of_maps_to heq]
  refine sum_congr rfl fun ⟨k, l⟩ _ => ?_
  congr 1; ext e
  simp only [mem_inter, mem_product, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨he, ⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨he, h1, h2⟩
  · rintro ⟨he, h1, h2⟩
    have hp := mem_product.mp (G.G.E_sub he)
    exact ⟨he, ⟨hp.1, h1⟩, ⟨hp.2, h2⟩⟩

lemma sum_inv_pow_abs_ge (p : ℝ) (hp : 2 ≤ p) (r : ℕ) (S : Finset ℤ) (k : ℤ) :
    ∑ l ∈ S.filter (fun l => r + 1 ≤ (l - k).natAbs), p ^ (-(l - k).natAbs : ℤ) ≤
      4 * p ^ (-(r + 1 : ℤ)) := by
  -- Map `l ↦ (l - k).natAbs`, at most 2 values of `l` per `j = (l - k).natAbs` (`k + j` and `k - j`)
  set T := S.filter (fun l => r + 1 ≤ (l - k).natAbs)
  set M := T.sup (fun l => (l - k).natAbs)
  have hbound : ∑ l ∈ T, p ^ (-(l - k).natAbs : ℤ) ≤ 2 * ∑ j ∈ Icc (r + 1) M, (1 / p) ^ j := by
    rw [mul_sum]
    have hmap : ∀ l ∈ T, (l - k).natAbs ∈ Icc (r + 1) M := fun l hl =>
      mem_Icc.mpr ⟨(mem_filter.mp hl).2, le_sup (f := fun l => (l - k).natAbs) hl⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_le_sum fun j _ => ?_
    have hcard : (T.filter (fun l => (l - k).natAbs = j)).card ≤ 2 := by
      have hsub : T.filter (fun l => (l - k).natAbs = j) ⊆ {k + (j : ℤ), k - (j : ℤ)} := fun l hl => by
        have h := (mem_filter.mp hl).2
        simp only [mem_insert, mem_singleton]
        rcases Int.natAbs_eq (l - k) with h1 | h2 <;> omega
      exact (card_le_card hsub).trans (card_le_two)
    calc ∑ l ∈ T.filter (fun l => (l - k).natAbs = j), p ^ (-(l - k).natAbs : ℤ)
        = ∑ _l ∈ T.filter (fun l => (l - k).natAbs = j), (1 / p) ^ j := by
          refine sum_congr rfl fun l hl => ?_
          rw [(mem_filter.mp hl).2, zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
      _ = ((T.filter (fun l => (l - k).natAbs = j)).card : ℝ) * (1 / p) ^ j := by simp
      _ ≤ 2 * (1 / p) ^ j := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hgeom : ∑ j ∈ Icc (r + 1) M, (1 / p) ^ j ≤ 2 * p ^ (-(r + 1 : ℤ)) := by
    rcases lt_or_ge M (r + 1) with hlt | hge
    · rw [Icc_eq_empty_of_lt hlt, sum_empty]; positivity
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
      rw [hm]
      have hshift : ∑ j ∈ Icc (r + 1) (m + (r + 1)), (1 / p) ^ j =
          (1 / p) ^ (r + 1) * ∑ t ∈ range (m + 1), (1 / p) ^ t := by
        rw [mul_sum]
        refine sum_nbij (· - (r + 1))
          (fun j hj => by rw [mem_Icc] at hj; rw [mem_range]; omega)
          (fun a ha b hb h => by rw [mem_coe, mem_Icc] at ha hb; dsimp at h; omega)
          (fun t ht => by
            rw [mem_coe, mem_range] at ht
            exact ⟨t + (r + 1), mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩)
          (fun j hj => by rw [mem_Icc] at hj; rw [← pow_add, show r + 1 + (j - (r + 1)) = j by omega])
      rw [hshift]
      have hlt1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
      rw [geom_sum_eq hlt1.ne]
      have hden : (1 : ℝ) / 2 ≤ 1 - 1 / p := by
        have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
        linarith
      have hsum_le : ((1 / p) ^ (m + 1) - 1) / (1 / p - 1) ≤ 2 := by
        rw [← neg_div_neg_eq, show -((1 / p) ^ (m + 1) - 1) = 1 - (1 / p) ^ (m + 1) by ring,
            show -(1 / p - 1) = 1 - 1 / p by ring, div_le_iff₀ (by linarith)]
        have : 0 ≤ (1 / p) ^ (m + 1) := by positivity
        linarith
      calc (1 / p) ^ (r + 1) * (((1 / p) ^ (m + 1) - 1) / (1 / p - 1))
          ≤ (1 / p) ^ (r + 1) * 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * p ^ (-(r + 1 : ℤ)) := by
            rw [zpow_neg, show (r + 1 : ℤ) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
                zpow_natCast, one_div_pow, inv_eq_one_div]; ring
  linarith

/-! ### Lemmas 7.2 & 7.3 (`lem:UnbalancedSetEdges1 & 2`) -/

/-- Lemma 7.2 (`lem:UnbalancedSetEdges1`): Few edges between unbalanced valuation fibers (right). -/
lemma unbalanced_edges_right {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    {p : ℕ} (hp : p ∈ G.R) {r : ℕ} (hr : 1 ≤ r) (hpr : P.C₄ < (p : ℝ) ^ r)
    (k : ℤ) (hW : 1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W) :
    (∃ l : ℤ, r + 1 ≤ (l - k).natAbs ∧
      P.M * G.quality P.θ < (G.restrictP p (mem_R_iff.mp hp).1 (mem_R_iff.mp hp).2.1 k l).quality P.θ) ∨
    ∑ l ∈ (G.valSupport p).filter (fun l => r + 1 ≤ (l - k).natAbs),
      WBGraph.eWeight G.G.μ (G.Ep p k l) ≤
      WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) := by
  have hpp := (mem_R_iff.mp hp).1
  have hp_not := (mem_R_iff.mp hp).2.1
  by_cases hex : ∃ l : ℤ, r + 1 ≤ (l - k).natAbs ∧
      P.M * G.quality P.θ < (G.restrictP p hpp hp_not k l).quality P.θ
  · exact Or.inl hex
  · right
    push Not at hex
    set S := (G.valSupport p).filter (fun l => r + 1 ≤ (l - k).natAbs)
    have hE_pos := hG.eWeight_pos
    have hW_pos := hG.vWeight_W_pos
    have hV_pos := hG.vWeight_V_pos
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [show WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) =
        WBGraph.eWeight G.G.μ G.G.E * (1 / (4 * (p : ℝ) ^ (1 + P.τ / 4))) by ring,
      ← div_le_iff₀' hE_pos, sum_div]
    have hterm : ∀ l ∈ S,
        WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E ≤
        P.M ^ (1 / P.θ) *
          (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
          (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) := by
      intro l hl
      have h1 := edge_ratio_le_of_quality_le (by linarith [P.θ_gt_two]) hG hpp hp_not k l
        (by linarith [P.hM]) (hex l (mem_filter.mp hl).2)
      have hV_le1 : (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ ((P.θ - 1) / P.θ) ≤ 1 :=
        Real.rpow_le_one (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le)
          ((div_le_one hV_pos).mpr (WBGraph.vWeight_mono G.G.μ_pos (filter_subset _ _)))
          (div_nonneg (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
      have hkl : (k - l).natAbs = (l - k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      rw [hkl] at h1
      calc WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E
          ≤ P.M ^ (1 / P.θ) *
              (WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V) ^ ((P.θ - 1) / P.θ) *
              (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
              (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) := h1
        _ ≤ P.M ^ (1 / P.θ) * 1 *
              (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
              (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) := by
            gcongr
            · exact Real.rpow_nonneg (div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le) _
            · exact Real.rpow_nonneg (by linarith [P.hM]) _
        _ = P.M ^ (1 / P.θ) *
              (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
              (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) := by ring
    -- Apply Hölder with `p_H = θ / (θ - 1)` and `q_H = θ`
    have hconj : Real.HolderConjugate (P.θ / (P.θ - 1)) P.θ := by
      refine Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div (by linarith [P.θ_gt_two])]; linarith [P.θ_gt_two], ?_⟩
      field_simp [show P.θ ≠ 0 by linarith [P.θ_gt_two], show P.θ - 1 ≠ 0 by linarith [P.θ_gt_two]]; ring
    have hhold := Real.inner_le_Lp_mul_Lq S
      (fun l => (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ))
      (fun l => (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ)) hconj
    have hS_W : ∑ l ∈ S, WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W ≤ P.C₂ / p := by
      have hsub : S ⊆ (G.valSupport p).erase k := fun l hl => by
        rw [mem_filter] at hl
        exact mem_erase.mpr ⟨by omega, hl.1⟩
      have h1 : ∑ l ∈ S, WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W ≤
          ∑ l ∈ (G.valSupport p).erase k, WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
      have h2 : ∑ l ∈ (G.valSupport p).erase k, WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W ≤
          1 - WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W := by
        by_cases hk : k ∈ G.valSupport p
        · have htot : ∑ l ∈ G.valSupport p, WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W = 1 := by
            rw [← sum_div, sum_vWeight_Wp, div_self hW_pos.ne']
          rw [← sum_erase_add _ _ hk] at htot; linarith
        · have hW0 : G.Wp p k = ∅ := by
            ext w; simp only [Wp, mem_filter, notMem_empty, iff_false, not_and]
            intro hw hval; exact hk (mem_union_right _ (mem_image.mpr ⟨w, hw, hval⟩))
          have hW0_w : WBGraph.vWeight G.G.μ (G.Wp p k) = 0 := by simp [hW0, WBGraph.vWeight]
          rw [hW0_w, zero_div, sub_zero, erase_eq_of_notMem hk,
              ← sum_div, sum_vWeight_Wp, div_self hW_pos.ne']
      linarith
    have hC₂pos : 0 < P.C₂ := by linarith [P.C₂_ge]
    have hMpos : 0 < P.M := by linarith [P.hM]
    have hθpos : 0 < P.θ := by linarith [P.θ_gt_two]
    have hS_p : ∑ l ∈ S, (p : ℝ) ^ (-(l - k).natAbs : ℤ) ≤ 4 * (p : ℝ) ^ (-(r + 1 : ℤ)) :=
      sum_inv_pow_abs_ge p hp2 r (G.valSupport p) k
    have hLp : (∑ l ∈ S, |((WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ))| ^
        (P.θ / (P.θ - 1))) ^ (1 / (P.θ / (P.θ - 1))) ≤ (P.C₂ / p) ^ ((P.θ - 1) / P.θ) := by
      have hsimp : ∑ l ∈ S, |((WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ))| ^
          (P.θ / (P.θ - 1)) = ∑ l ∈ S, WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W := by
        refine sum_congr rfl fun l _ => ?_
        have hnn : 0 ≤ WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W :=
          div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
        rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
            div_mul_div_cancel₀ (by linarith [P.θ_gt_two]), div_self (by linarith [P.θ_gt_two]), Real.rpow_one]
      rw [hsimp, one_div_div]
      exact Real.rpow_le_rpow (sum_nonneg fun _ _ => div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le)
        hS_W (div_nonneg (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
    have hLq : (∑ l ∈ S, |((p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ))| ^ P.θ) ^ (1 / P.θ) ≤
        (4 * (p : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / P.θ) := by
      have hsimp : ∑ l ∈ S, |((p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ))| ^ P.θ =
          ∑ l ∈ S, (p : ℝ) ^ (-(l - k).natAbs : ℤ) := by
        refine sum_congr rfl fun l _ => ?_
        rw [abs_of_nonneg (Real.rpow_nonneg hp_pos.le _), ← Real.rpow_mul hp_pos.le,
            div_mul_cancel₀ _ (by linarith [P.θ_gt_two]), ← Real.rpow_intCast]; simp
      rw [hsimp]
      exact Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hS_p (by positivity)
    have hprod_bound : P.M ^ (1 / P.θ) * (P.C₂ / p) ^ ((P.θ - 1) / P.θ) * (4 * (p : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / P.θ) ≤
        1 / (4 * (p : ℝ) ^ (1 + P.τ / 4)) := by
      -- Raise both sides to the power `P.θ > 0`
      suffices hpow : (P.M ^ (1 / P.θ) * (P.C₂ / p) ^ ((P.θ - 1) / P.θ) * (4 * (p : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / P.θ)) ^ P.θ ≤
          (1 / (4 * (p : ℝ) ^ (1 + P.τ / 4))) ^ P.θ by
        have h1 := Real.rpow_le_rpow (by positivity) hpow (show 0 ≤ 1 / P.θ by positivity)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hθpos.ne', Real.rpow_one,
             ← Real.rpow_mul (by positivity), mul_one_div_cancel hθpos.ne', Real.rpow_one] at h1
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hMpos.le, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hθpos.ne', Real.rpow_one,
          div_mul_cancel₀ _ hθpos.ne', Real.rpow_one,
          Real.div_rpow hC₂pos.le hp_pos.le,
          Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le]
      -- Simplify LHS to `4 * M * C₂^(θ-1) / p^(θ + r)` and RHS to `1 / (4^θ * p^((1 + τ/4)*θ))`
      rw [le_div_iff₀ (by positivity)]
      have hlhs : P.M * (P.C₂ ^ (P.θ - 1) / (p : ℝ) ^ (P.θ - 1)) * (4 * (p : ℝ) ^ (-(r + 1 : ℤ))) *
          ((4 : ℝ) ^ P.θ * (p : ℝ) ^ ((1 + P.τ / 4) * P.θ)) =
          (4 * (4 : ℝ) ^ P.θ * P.M * P.C₂ ^ (P.θ - 1)) * (p : ℝ) ^ (P.τ / 4 * P.θ - (r : ℝ)) := by
        have hpz : (p : ℝ) ^ (-(r + 1 : ℤ)) = (p : ℝ) ^ (-(r : ℝ) - 1) := by
          rw [← Real.rpow_intCast]; congr 1; push_cast; ring
        rw [hpz, div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
        have hcomb : (p : ℝ) ^ (-(P.θ - 1)) * (p : ℝ) ^ (-(r : ℝ) - 1) * (p : ℝ) ^ ((1 + P.τ / 4) * P.θ) =
            (p : ℝ) ^ (P.τ / 4 * P.θ - (r : ℝ)) := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
        calc P.M * (P.C₂ ^ (P.θ - 1) * (p : ℝ) ^ (-(P.θ - 1))) * (4 * (p : ℝ) ^ (-(r : ℝ) - 1)) *
              ((4 : ℝ) ^ P.θ * (p : ℝ) ^ ((1 + P.τ / 4) * P.θ))
            = (4 * (4 : ℝ) ^ P.θ * P.M * P.C₂ ^ (P.θ - 1)) *
              ((p : ℝ) ^ (-(P.θ - 1)) * (p : ℝ) ^ (-(r : ℝ) - 1) * (p : ℝ) ^ ((1 + P.τ / 4) * P.θ)) := by ring
          _ = (4 * (4 : ℝ) ^ P.θ * P.M * P.C₂ ^ (P.θ - 1)) * (p : ℝ) ^ (P.τ / 4 * P.θ - (r : ℝ)) := by rw [hcomb]
      rw [hlhs]
      have h4pow : 4 * (4 : ℝ) ^ P.θ ≤ 256 := by
        have : (4 : ℝ) ^ P.θ ≤ (4 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [P.θ_lt])
        have h43 : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
        linarith
      have hC₂pow : P.C₂ ^ (P.θ - 1) ≤ P.C₂ ^ (1.1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by linarith [P.θ_lt])
      have hexp_le : (p : ℝ) ^ (P.τ / 4 * P.θ - (r : ℝ)) ≤ ((p : ℝ) ^ r) ^ (-0.9 : ℝ) := by
        rw [← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul hp_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have hτ1 : P.τ / 4 * P.θ ≤ 0.01 := by nlinarith [P.τ_pos, P.τ_lt, P.θ_lt]
        nlinarith
      have hC₄pos := P.C₄_pos
      have hC₄_pow : ((p : ℝ) ^ r) ^ (-0.9 : ℝ) ≤ P.C₄ ^ (-0.9 : ℝ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hC₄pos.le, inv_le_inv₀ (by positivity) (by positivity)]
        exact Real.rpow_le_rpow hC₄pos.le hpr.le (by norm_num)
      have hC₄_big : 256 * P.M * P.C₂ ^ (1.1 : ℝ) ≤ P.C₄ ^ (0.9 : ℝ) := by
        have hC₄_eq : P.C₄ ^ (0.9 : ℝ) = (10 : ℝ) ^ (9 : ℝ) * P.M ^ (1.8 : ℝ) * P.C₂ ^ (1.8 : ℝ) := by
          simp only [GCDParams.C₄]
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
          have h1 : ((10 : ℝ) ^ 10) ^ (0.9 : ℝ) = (10 : ℝ) ^ (9 : ℝ) := by
            rw [← Real.rpow_natCast (10 : ℝ) 10, ← Real.rpow_mul (by norm_num)]; norm_num
          have h2 : (P.M ^ 2) ^ (0.9 : ℝ) = P.M ^ (1.8 : ℝ) := by
            rw [← Real.rpow_natCast P.M 2, ← Real.rpow_mul hMpos.le]; norm_num
          have h3 : (P.C₂ ^ 2) ^ (0.9 : ℝ) = P.C₂ ^ (1.8 : ℝ) := by
            rw [← Real.rpow_natCast P.C₂ 2, ← Real.rpow_mul hC₂pos.le]; norm_num
          rw [h1, h2, h3]
        rw [hC₄_eq]
        have h1 : (256 : ℝ) ≤ (10 : ℝ) ^ (9 : ℝ) := by norm_num
        have h2 : P.M ≤ P.M ^ (1.8 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one P.M]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [P.hM]) (by norm_num)
        have h3 : P.C₂ ^ (1.1 : ℝ) ≤ P.C₂ ^ (1.8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₂_ge]) (by norm_num)
        gcongr
      calc (4 * (4 : ℝ) ^ P.θ * P.M * P.C₂ ^ (P.θ - 1)) * (p : ℝ) ^ (P.τ / 4 * P.θ - (r : ℝ))
          ≤ (256 * P.M * P.C₂ ^ (1.1 : ℝ)) * P.C₄ ^ (-0.9 : ℝ) := by
            refine mul_le_mul ?_ (hexp_le.trans hC₄_pow) (by positivity) (by positivity)
            gcongr
        _ ≤ P.C₄ ^ (0.9 : ℝ) * P.C₄ ^ (-0.9 : ℝ) := mul_le_mul_of_nonneg_right hC₄_big (by positivity)
        _ = 1 := by rw [← Real.rpow_add P.C₄_pos]; norm_num
    calc ∑ l ∈ S, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E
        ≤ ∑ l ∈ S, P.M ^ (1 / P.θ) *
            ((WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
             (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ)) := by
          refine sum_le_sum fun l hl => (hterm l hl).trans_eq (by ring)
      _ = P.M ^ (1 / P.θ) * ∑ l ∈ S,
            (WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W) ^ ((P.θ - 1) / P.θ) *
            (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) := (mul_sum _ _ _).symm
      _ ≤ P.M ^ (1 / P.θ) * ((P.C₂ / p) ^ ((P.θ - 1) / P.θ) * (4 * (p : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / P.θ)) := by
          refine mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul hLp hLq (by positivity) (by positivity))) (by positivity)
      _ = P.M ^ (1 / P.θ) * (P.C₂ / p) ^ ((P.θ - 1) / P.θ) * (4 * (p : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / P.θ) := by ring
      _ ≤ 1 / (4 * (p : ℝ) ^ (1 + P.τ / 4)) := hprod_bound

/-- Swapping `V ↔ W` and `f ↔ g` of a GCD graph. -/
def swap (G : GCDGraph) : GCDGraph where
  G := {
    μ := G.G.μ
    μ_pos := G.G.μ_pos
    V := G.G.W
    W := G.G.V
    E := G.G.E.image Prod.swap
    E_sub := fun e he => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
      have hp := mem_product.mp (G.G.E_sub hab)
      exact mem_product.mpr ⟨hp.2, hp.1⟩
  }
  V_pos := G.W_pos
  W_pos := G.V_pos
  P := G.P
  P_prime := G.P_prime
  f := G.g
  g := G.f
  num_dvd_V := G.num_dvd_W
  num_dvd_W := G.num_dvd_V
  den_dvd_V := G.den_dvd_W
  den_dvd_W := G.den_dvd_V
  gcd_num_exact := fun p hp e he => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
    simp only [Prod.swap_prod_mk, Nat.gcd_comm b.num.natAbs a.num.natAbs, min_comm]
    exact G.gcd_num_exact p hp (a, b) hab
  gcd_den_exact := fun p hp e he => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
    simp only [Prod.swap_prod_mk, Nat.gcd_comm b.den a.den, min_comm]
    exact G.gcd_den_exact p hp (a, b) hab

lemma swap_eWeight (G : GCDGraph) :
    WBGraph.eWeight G.swap.G.μ G.swap.G.E = WBGraph.eWeight G.G.μ G.G.E := by
  simp only [swap, WBGraph.eWeight]
  rw [sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma swap_quality (θ : ℝ) (G : GCDGraph) : G.swap.quality θ = G.quality θ := by
  have hew : WBGraph.eWeight G.G.μ (G.G.E.image Prod.swap) = WBGraph.eWeight G.G.μ G.G.E := G.swap_eWeight
  have hne : (G.G.E.image Prod.swap).Nonempty ↔ G.G.E.Nonempty := Finset.image_nonempty
  simp only [quality, WBGraph.thetaWeight, WBGraph.density, swap, hew, hne,
    mul_comm (WBGraph.vWeight G.G.μ G.G.W) (WBGraph.vWeight G.G.μ G.G.V)]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1; rw [← Int.natAbs_neg]; congr 1; ring

lemma swap_R (G : GCDGraph) : G.swap.R = G.R := by
  ext p
  simp only [mem_R_iff, swap]
  constructor
  · rintro ⟨hp, hp_not, e, he, hdvd⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
    simp only [Prod.swap_prod_mk, Nat.gcd_comm b.num.natAbs a.num.natAbs, Nat.gcd_comm b.den a.den] at hdvd
    exact ⟨hp, hp_not, (a, b), hab, hdvd⟩
  · rintro ⟨hp, hp_not, ⟨a, b⟩, hab, hdvd⟩
    refine ⟨hp, hp_not, (b, a), mem_image.mpr ⟨(a, b), hab, rfl⟩, ?_⟩
    simp only [Nat.gcd_comm b.num.natAbs a.num.natAbs, Nat.gcd_comm b.den a.den]
    exact hdvd

/-- Lemma 7.3 (`lem:UnbalancedSetEdges2`): Few edges between unbalanced valuation fibers (left). -/
lemma unbalanced_edges_left {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    {p : ℕ} (hp : p ∈ G.R) {r : ℕ} (hr : 1 ≤ r) (hpr : P.C₄ < (p : ℝ) ^ r)
    (l : ℤ) (hV : 1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Vp p l) / WBGraph.vWeight G.G.μ G.G.V) :
    (∃ k : ℤ, r + 1 ≤ (k - l).natAbs ∧
      P.M * G.quality P.θ < (G.restrictP p (mem_R_iff.mp hp).1 (mem_R_iff.mp hp).2.1 k l).quality P.θ) ∨
    ∑ k ∈ (G.valSupport p).filter (fun k => r + 1 ≤ (k - l).natAbs),
      WBGraph.eWeight G.G.μ (G.Ep p k l) ≤
      WBGraph.eWeight G.G.μ G.G.E / (4 * (p : ℝ) ^ (1 + P.τ / 4)) := by
  have hG_s : G.swap.NonTrivial := Finset.image_nonempty.mpr hG
  have hp_s : p ∈ G.swap.R := by rwa [swap_R]
  have hres := unbalanced_edges_right (P := P) hG_s hp_s hr hpr l hV
  have hpp := (mem_R_iff.mp hp).1
  have hp_not := (mem_R_iff.mp hp).2.1
  have hq_eq : ∀ k : ℤ, (G.swap.restrictP p hpp hp_not l k).quality P.θ = (G.restrictP p hpp hp_not k l).quality P.θ := by
    intro k
    have hsw : (G.restrictP p hpp hp_not k l).swap.G.E = (G.swap.restrictP p hpp hp_not l k).G.E := by
      ext ⟨b, a⟩
      simp only [swap, restrictP, WBGraph.induce, WBGraph.inducedEdges, Vp, Wp,
        mem_image, mem_inter, mem_product, mem_filter]
      constructor
      · rintro ⟨⟨a', b'⟩, ⟨he, ⟨ha', hka'⟩, ⟨hb', hlb'⟩⟩, hswap⟩
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
        rcases hswap with ⟨rfl, rfl⟩
        exact ⟨⟨(a', b'), he, rfl⟩, ⟨hb', hlb'⟩, ⟨ha', hka'⟩⟩
      · rintro ⟨⟨⟨a', b'⟩, he, hswap⟩, ⟨hb, hlb⟩, ⟨ha, hka⟩⟩
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
        rcases hswap with ⟨rfl, rfl⟩
        exact ⟨(a', b'), ⟨he, ⟨ha, hka⟩, ⟨hb, hlb⟩⟩, rfl⟩
    rw [← swap_quality P.θ (G.restrictP p hpp hp_not k l)]
    simp only [quality, WBGraph.thetaWeight, WBGraph.density, hsw]
    simp only [swap, restrictP, WBGraph.induce, Vp, Wp]
  rcases hres with ⟨k, hkl, hq⟩ | hsum
  · left
    refine ⟨k, hkl, ?_⟩
    rw [swap_quality, hq_eq k] at hq
    exact hq
  · right
    have hval_s : G.swap.valSupport p = G.valSupport p := union_comm _ _
    have hEp_s : ∀ k : ℤ, WBGraph.eWeight G.swap.G.μ (G.swap.Ep p l k) = WBGraph.eWeight G.G.μ (G.Ep p k l) := by
      intro k
      have heq : G.swap.Ep p l k = (G.Ep p k l).image Prod.swap := by
        ext ⟨b, a⟩
        simp only [swap, Ep, WBGraph.inducedEdges, Vp, Wp, mem_inter, mem_product, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨⟨a', b'⟩, he, hswap⟩, ⟨hb, hlb⟩, ⟨ha, hka⟩⟩
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
          rcases hswap with ⟨rfl, rfl⟩
          exact ⟨(a', b'), ⟨he, ⟨ha, hka⟩, ⟨hb, hlb⟩⟩, rfl⟩
        · rintro ⟨⟨a', b'⟩, ⟨he, ⟨ha', hka'⟩, ⟨hb', hlb'⟩⟩, hswap⟩
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
          rcases hswap with ⟨rfl, rfl⟩
          exact ⟨⟨(a', b'), he, rfl⟩, ⟨hb', hlb'⟩, ⟨ha', hka'⟩⟩
      rw [heq]
      simp only [swap, WBGraph.eWeight]
      rw [sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hval_s, swap_eWeight] at hsum
    have heq_sum : ∑ k ∈ (G.valSupport p).filter (fun k => r + 1 ≤ (k - l).natAbs), WBGraph.eWeight G.G.μ (G.Ep p k l) =
        ∑ k ∈ (G.valSupport p).filter (fun k => r + 1 ≤ (k - l).natAbs), WBGraph.eWeight G.swap.G.μ (G.swap.Ep p l k) :=
      sum_congr rfl fun k _ => (hEp_s k).symm
    linarith

/-! ### Helper Probability-Vector Bounds for Lemmas 7.4 and 7.6 -/

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    {r : ℝ} (hr : 1 ≤ r) : ∑ i ∈ s, (a i) ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  set S := ∑ i ∈ s, a i
  have hS : 0 ≤ S := sum_nonneg ha
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      le_antisymm (by linarith [single_le_sum ha hi]) (ha i hi)
    rw [← hS0, Real.zero_rpow (by linarith)]
    exact (sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow (by linarith)]).le
  · calc ∑ i ∈ s, (a i) ^ r
        ≤ ∑ i ∈ s, a i * S ^ (r - 1) := by
          refine sum_le_sum fun i hi => ?_
          rcases eq_or_lt_of_le (ha i hi) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
          · have hle : a i ≤ S := single_le_sum ha hi
            calc (a i) ^ r = a i * (a i) ^ (r - 1) := by
                  rw [Real.rpow_sub hpos, Real.rpow_one]; field_simp
              _ ≤ a i * S ^ (r - 1) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hle (by linarith)) hpos.le
      _ = S * S ^ (r - 1) := (sum_mul _ _ _).symm
      _ = S ^ r := by rw [Real.rpow_sub hSpos, Real.rpow_one]; field_simp

/-- Cauchy–Schwarz shift bound: for any `d : ℤ`, `∑_{k ∈ S, k+d ∈ S} √(α k * β (k+d)) ≤ 1`. -/
private lemma sum_sqrt_shift_le_one (S : Finset ℤ) {α β : ℤ → ℝ}
    (hα : ∀ k ∈ S, 0 ≤ α k) (hβ : ∀ l ∈ S, 0 ≤ β l)
    (hα_sum : ∑ k ∈ S, α k ≤ 1) (hβ_sum : ∑ l ∈ S, β l ≤ 1) (d : ℤ) :
    ∑ k ∈ S.filter (fun k => k + d ∈ S), Real.sqrt (α k * β (k + d)) ≤ 1 := by
  set T := S.filter (fun k => k + d ∈ S)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt T (fun k => Real.sqrt (α k)) (fun k => Real.sqrt (β (k + d)))
  have hlhs : ∑ k ∈ T, Real.sqrt (α k * β (k + d)) = ∑ k ∈ T, Real.sqrt (α k) * Real.sqrt (β (k + d)) :=
    sum_congr rfl fun k hk => Real.sqrt_mul (hα k (mem_filter.mp hk).1) _
  have h1 : ∑ k ∈ T, (Real.sqrt (α k)) ^ 2 ≤ 1 := by
    calc ∑ k ∈ T, (Real.sqrt (α k)) ^ 2
        = ∑ k ∈ T, α k := sum_congr rfl fun k hk => Real.sq_sqrt (hα k (mem_filter.mp hk).1)
      _ ≤ ∑ k ∈ S, α k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k hk _ => hα k hk
      _ ≤ 1 := hα_sum
  have h2 : ∑ k ∈ T, (Real.sqrt (β (k + d))) ^ 2 ≤ 1 := by
    have hinj : Set.InjOn (· + d) (T : Set ℤ) := fun a _ b _ h => by dsimp at h; omega
    calc ∑ k ∈ T, (Real.sqrt (β (k + d))) ^ 2
        = ∑ k ∈ T, β (k + d) := sum_congr rfl fun k hk => Real.sq_sqrt (hβ (k + d) (mem_filter.mp hk).2)
      _ = ∑ l ∈ T.image (· + d), β l := (sum_image (f := β) hinj).symm
      _ ≤ ∑ l ∈ S, β l := sum_le_sum_of_subset_of_nonneg
            (fun l hl => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hl; exact (mem_filter.mp hk).2)
            fun l hl _ => hβ l hl
      _ ≤ 1 := hβ_sum
  rw [hlhs]
  calc ∑ k ∈ T, Real.sqrt (α k) * Real.sqrt (β (k + d))
      ≤ Real.sqrt (∑ k ∈ T, (Real.sqrt (α k)) ^ 2) * Real.sqrt (∑ k ∈ T, (Real.sqrt (β (k + d))) ^ 2) := hcs
    _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 := by simp

/-- Geometric sum over `d ≠ 0` of `q ^ (|d|)` for `0 < q < 1`. -/
private lemma sum_geom_nonzero_le (D : Finset ℤ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ d ∈ D.erase 0, q ^ d.natAbs ≤ 2 * q / (1 - q) := by
  set T := D.erase 0
  set M := T.sup Int.natAbs
  have hmap : ∀ d ∈ T, d.natAbs ∈ Icc 1 M := fun d hd => by
    have hd0 : d ≠ 0 := (mem_erase.mp hd).1
    exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr hd0, le_sup (f := Int.natAbs) hd⟩
  have hbound : ∑ d ∈ T, q ^ d.natAbs ≤ 2 * ∑ j ∈ Icc 1 M, q ^ j := by
    rw [mul_sum, ← sum_fiberwise_of_maps_to hmap]
    refine sum_le_sum fun j _ => ?_
    have hcard : (T.filter (fun d => d.natAbs = j)).card ≤ 2 := by
      have hsub : T.filter (fun d => d.natAbs = j) ⊆ {(j : ℤ), -(j : ℤ)} := fun d hd => by
        have h := (mem_filter.mp hd).2
        simp only [mem_insert, mem_singleton]
        rcases Int.natAbs_eq d with h1 | h2 <;> omega
      exact (card_le_card hsub).trans card_le_two
    calc ∑ d ∈ T.filter (fun d => d.natAbs = j), q ^ d.natAbs
        = ∑ _d ∈ T.filter (fun d => d.natAbs = j), q ^ j :=
          sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]
      _ = ((T.filter (fun d => d.natAbs = j)).card : ℝ) * q ^ j := by simp
      _ ≤ 2 * q ^ j := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hgeom : ∑ j ∈ Icc 1 M, q ^ j ≤ q / (1 - q) := by
    rcases Nat.eq_zero_or_pos M with hM0 | hM
    · rw [hM0, Icc_eq_empty_of_lt (by omega), sum_empty]; exact div_nonneg hq0.le (by linarith)
    · have hshift : ∑ j ∈ Icc 1 M, q ^ j = q * ∑ t ∈ range M, q ^ t := by
        rw [mul_sum]
        refine sum_nbij (· - 1)
          (fun j hj => by rw [mem_Icc] at hj; rw [mem_range]; omega)
          (fun a ha b hb h => by rw [mem_coe, mem_Icc] at ha hb; dsimp at h; omega)
          (fun t ht => by
            rw [mem_coe, mem_range] at ht
            exact ⟨t + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp⟩)
          (fun j hj => by rw [mem_Icc] at hj; rw [← pow_succ', show j - 1 + 1 = j by omega])
      rw [hshift, geom_sum_eq hq1.ne]
      rw [← neg_div_neg_eq, show -(q ^ M - 1) = 1 - q ^ M by ring, show -(q - 1) = 1 - q by ring, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : 0 ≤ q ^ M := by positivity
      nlinarith
  have h2q : 2 * (q / (1 - q)) = 2 * q / (1 - q) := by ring
  linarith

/-! ### Lemma 7.6 (`lem:SmallIteration`) & Proposition 6.1 (`prop:SmallPrimes`) -/

/-- Lemma 7.6 (`lem:SmallIteration`): Adding a single prime `p ∈ R(G)` to `P` with quality loss `≤ C₅`. -/
lemma small_iteration {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    {p : ℕ} (hp : p ∈ G.R) :
    ∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.NonTrivial ∧
      G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧ G.quality P.θ / P.C₅ ≤ G'.quality P.θ := by
  have hpp := (mem_R_iff.mp hp).1
  have hp_not := (mem_R_iff.mp hp).2.1
  have hC₃_le_C₅ : P.C₃ ≤ P.C₅ := P.C₅_ge_C₃
  have hC₃_pos : 0 < P.C₃ := by linarith [P.C₃_ge]
  -- We actually prove the stronger bound `G.quality P.θ / P.C₃ ≤ (G.restrictP p hpp hp_not k l).quality P.θ`!
  suffices hex : ∃ k ∈ G.valSupport p, ∃ l ∈ G.valSupport p,
      G.quality P.θ / P.C₃ ≤ (G.restrictP p hpp hp_not k l).quality P.θ by
    obtain ⟨k, _, l, _, hq⟩ := hex
    set G' := G.restrictP p hpp hp_not k l
    have hq₅ : G.quality P.θ / P.C₅ ≤ G'.quality P.θ :=
      (div_le_div_of_nonneg_left (quality_nonneg _ _) hC₃_pos hC₃_le_C₅).trans hq
    have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (by linarith [P.θ_gt_two])
      (lt_of_lt_of_le (div_pos (quality_pos_of_nonTrivial _ hG) P.C₅_pos) hq₅)
    exact ⟨G', G.restrictP_isExactSubgraph p hpp hp_not k l, hnt, rfl, G.R_restrictP_subset p hpp hp_not k l, hq₅⟩
  by_contra hno
  push Not at hno
  set S := G.valSupport p
  set α : ℤ → ℝ := fun k => WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V
  set β : ℤ → ℝ := fun l => WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W
  have hE_pos := hG.eWeight_pos
  have hV_pos := hG.vWeight_V_pos
  have hW_pos := hG.vWeight_W_pos
  have hα_nn : ∀ k ∈ S, 0 ≤ α k := fun k _ => div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le
  have hβ_nn : ∀ l ∈ S, 0 ≤ β l := fun l _ => div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
  have hα_sum : ∑ k ∈ S, α k = 1 := by simp only [α, S, ← sum_div, sum_vWeight_Vp, div_self hV_pos.ne']
  have hβ_sum : ∑ l ∈ S, β l = 1 := by simp only [β, S, ← sum_div, sum_vWeight_Wp, div_self hW_pos.ne']
  have hα_le1 : ∀ k ∈ S, α k ≤ 1 := fun k hk => hα_sum ▸ single_le_sum hα_nn hk
  have hβ_le1 : ∀ l ∈ S, β l ≤ 1 := fun l hl => hβ_sum ▸ single_le_sum hβ_nn hl
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hθ_pos : 0 < P.θ := by linarith [P.θ_gt_two]
  set q : ℝ := (p : ℝ) ^ (-(1 / P.θ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp_pos _
  have hq_le : q ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    simp only [q]
    have h1 : (p : ℝ) ^ (-(1 / P.θ)) ≤ (2 : ℝ) ^ (-(1 / P.θ)) := by
      rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num), inv_le_inv₀ (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have h2 : (2 : ℝ) ^ (-(1 / P.θ)) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [neg_le_neg_iff, one_div_le_one_div (by norm_num) hθ_pos]; linarith [P.θ_lt])
    exact h1.trans h2
  have h2_inv3 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
    rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
    have h54 : (4 / 5 : ℝ)⁻¹ = 5 / 4 := by norm_num
    rw [h54]
    have hpow : ((5 / 4 : ℝ) ^ 3) ≤ ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
  have hq_lt1 : q < 1 := by linarith
  have hC₃pos : 0 < P.C₃ := by simp only [GCDParams.C₃]; have := P.C₁_ge; positivity
  have h1 : (1 : ℝ) = ∑ k ∈ S, ∑ l ∈ S, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E := by
    simp_rw [← sum_div]; rw [sum_eWeight_Ep, div_self hE_pos.ne']
  have hterm : ∀ k ∈ S, ∀ l ∈ S,
      WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E ≤
      (1 / P.C₃) ^ (1 / P.θ) * (Real.sqrt (α k * β l) * q ^ (l - k).natAbs) := by
    intro k hk l hl
    have hq_lt := hno k hk l hl
    have hkl := edge_ratio_le_of_quality_le (θ := P.θ) (K := 1 / P.C₃) (by linarith [P.θ_gt_two]) hG hpp hp_not k l
      (by positivity) (by rw [one_div_mul_eq_div]; exact hq_lt.le)
    have hpow_le : (α k) ^ ((P.θ - 1) / P.θ) * (β l) ^ ((P.θ - 1) / P.θ) ≤ Real.sqrt (α k * β l) := by
      rw [← Real.mul_rpow (hα_nn k hk) (hβ_nn l hl), Real.sqrt_eq_rpow]
      have hprod_le1 : α k * β l ≤ 1 := by nlinarith [hα_nn k hk, hβ_nn l hl, hα_le1 k hk, hβ_le1 l hl]
      have hexp : (1 / 2 : ℝ) ≤ (P.θ - 1) / P.θ := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [P.θ_gt_two])]; linarith [P.θ_gt_two]
      rcases eq_or_lt_of_le (mul_nonneg (hα_nn k hk) (hβ_nn l hl)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hprod_le1 hexp
    have hq_eq : (p : ℝ) ^ (-((k - l).natAbs : ℝ) / P.θ) = q ^ (l - k).natAbs := by
      have habs : (k - l).natAbs = (l - k).natAbs := by rw [← Int.natAbs_neg]; congr 1; ring
      rw [habs, ← Real.rpow_natCast q, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    rw [hq_eq] at hkl
    calc WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E
        ≤ (1 / P.C₃) ^ (1 / P.θ) * (α k) ^ ((P.θ - 1) / P.θ) * (β l) ^ ((P.θ - 1) / P.θ) * q ^ (l - k).natAbs := hkl
      _ = (1 / P.C₃) ^ (1 / P.θ) * ((α k) ^ ((P.θ - 1) / P.θ) * (β l) ^ ((P.θ - 1) / P.θ)) * q ^ (l - k).natAbs := by ring
      _ ≤ (1 / P.C₃) ^ (1 / P.θ) * Real.sqrt (α k * β l) * q ^ (l - k).natAbs := by gcongr
      _ = (1 / P.C₃) ^ (1 / P.θ) * (Real.sqrt (α k * β l) * q ^ (l - k).natAbs) := by ring
  set D : Finset ℤ := (S ×ˢ S).image (fun kl => kl.2 - kl.1)
  have hdouble : ∑ k ∈ S, ∑ l ∈ S, Real.sqrt (α k * β l) * q ^ (l - k).natAbs ≤ 9 := by
    have hreindex : ∑ k ∈ S, ∑ l ∈ S, Real.sqrt (α k * β l) * q ^ (l - k).natAbs =
        ∑ d ∈ D, q ^ d.natAbs * ∑ k ∈ S.filter (fun k => k + d ∈ S), Real.sqrt (α k * β (k + d)) := by
      rw [← sum_product']
      have hmap : ∀ kl ∈ S ×ˢ S, kl.2 - kl.1 ∈ D := fun kl hkl => mem_image_of_mem _ hkl
      rw [← sum_fiberwise_of_maps_to hmap]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_nbij Prod.fst
        (fun kl hkl => by
          rw [mem_filter, mem_product] at hkl
          exact mem_filter.mpr ⟨hkl.1.1, by rw [show kl.1 + d = kl.2 by omega]; exact hkl.1.2⟩)
        (fun a ha b hb h => by
          rw [mem_coe, mem_filter] at ha hb
          exact Prod.ext h (by omega))
        (fun k hk => by
          rw [mem_coe, mem_filter] at hk
          exact ⟨(k, k + d), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hk.1, hk.2⟩, by omega⟩), rfl⟩)
        (fun kl hkl => by
          rw [mem_filter] at hkl
          rw [← hkl.2, mul_comm, show kl.1 + (kl.2 - kl.1) = kl.2 by omega])
    rw [hreindex]
    have hle_D : ∑ d ∈ D, q ^ d.natAbs * ∑ k ∈ S.filter (fun k => k + d ∈ S), Real.sqrt (α k * β (k + d)) ≤
        ∑ d ∈ D, q ^ d.natAbs :=
      sum_le_sum fun d _ => mul_le_of_le_one_right (by positivity)
        (sum_sqrt_shift_le_one S hα_nn hβ_nn hα_sum.le hβ_sum.le d)
    have hD_le : ∑ d ∈ D, q ^ d.natAbs ≤ 1 + 2 * q / (1 - q) := by
      by_cases h0 : (0 : ℤ) ∈ D
      · rw [← add_sum_erase D _ h0]
        simp only [Int.natAbs_zero, pow_zero]
        linarith [sum_geom_nonzero_le D hq0 hq_lt1]
      · rw [← erase_eq_of_notMem h0]
        linarith [sum_geom_nonzero_le D hq0 hq_lt1]
    have h9 : 1 + 2 * q / (1 - q) ≤ 9 := by
      have hden : 1 / 5 ≤ 1 - q := by linarith
      have : 2 * q / (1 - q) ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    exact hle_D.trans (hD_le.trans h9)
  have htot : (1 : ℝ) ≤ (1 / P.C₃) ^ (1 / P.θ) * 9 := by
    calc (1 : ℝ) = ∑ k ∈ S, ∑ l ∈ S, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E := h1
      _ ≤ ∑ k ∈ S, ∑ l ∈ S, (1 / P.C₃) ^ (1 / P.θ) * (Real.sqrt (α k * β l) * q ^ (l - k).natAbs) :=
          sum_le_sum fun k hk => sum_le_sum fun l hl => hterm k hk l hl
      _ = (1 / P.C₃) ^ (1 / P.θ) * ∑ k ∈ S, ∑ l ∈ S, Real.sqrt (α k * β l) * q ^ (l - k).natAbs := by
          simp_rw [← mul_sum]
      _ ≤ (1 / P.C₃) ^ (1 / P.θ) * 9 := mul_le_mul_of_nonneg_left hdouble (by positivity)
  -- Contradiction: `9 ^ P.θ < 9^3 = 729 < 10^21 ≤ P.C₃`
  have hC₃_lt : P.C₃ ≤ 9 ^ P.θ := by
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) htot (by linarith [P.θ_gt_two] : 0 ≤ P.θ)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith [P.θ_gt_two]), Real.rpow_one,
        one_div_mul_eq_div, le_div_iff₀' hC₃_pos] at hpow
    linarith
  have h9_le : (9 : ℝ) ^ P.θ ≤ 729 := by
    calc (9 : ℝ) ^ P.θ ≤ (9 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [P.θ_lt])
      _ = 729 := by norm_num
  linarith [P.C₃_ge]

/-- Proposition 6.1 (`prop:SmallPrimes`): Bounded quality loss removing all small primes `p ≤ C₆`. -/
theorem small_primes_prop {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial) :
    ∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.NonTrivial ∧
      G'.P ⊆ G.P ∪ G.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆) ∧
      (∀ p ∈ G'.R, P.C₆ < (p : ℝ)) ∧
      G.quality P.θ / P.C₇ ≤ G'.quality P.θ := by
  -- Strong induction on the number of small primes `n = (G.R.filter (· ≤ C₆)).card`
  suffices hind : ∀ n : ℕ, ∀ H : GCDGraph, H.NonTrivial →
      (H.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆)).card ≤ n →
      ∃ H' : GCDGraph, H'.IsExactSubgraph H ∧ H'.NonTrivial ∧
        H'.P ⊆ H.P ∪ H.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆) ∧
        (∀ p ∈ H'.R, P.C₆ < (p : ℝ)) ∧
        H.quality P.θ / P.C₅ ^ n ≤ H'.quality P.θ by
    set n := (G.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆)).card
    have hn_le : (n : ℝ) ≤ P.C₆ := by
      have hsub : G.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆) ⊆ Icc 1 ⌊P.C₆⌋₊ := fun p hp => by
        rw [mem_filter] at hp
        exact mem_Icc.mpr ⟨(mem_R_iff.mp hp.1).1.one_le, Nat.le_floor hp.2⟩
      have hcard : n ≤ ⌊P.C₆⌋₊ := (card_le_card hsub).trans (by simp)
      exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith [P.C₆_ge_C₂, P.C₂_ge]))
    obtain ⟨G', hsub, hnt, hP, hR, hq⟩ := hind n G hG le_rfl
    refine ⟨G', hsub, hnt, hP, hR, ?_⟩
    have hpow : P.C₅ ^ n ≤ P.C₇ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₅_ge_C₃, P.C₃_ge]) hn_le
    exact (div_le_div_of_nonneg_left (quality_nonneg _ _) (pow_pos P.C₅_pos n) hpow).trans hq
  intro n
  induction n with
  | zero =>
    intro H hH hcard
    have hemp : H.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨H, ⟨IsSubgraph.refl H, fun p hp => by simp at hp⟩, hH, subset_union_left, ?_, by simp⟩
    intro p hp
    by_contra hle; push Not at hle
    have hmem : p ∈ H.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆) := mem_filter.mpr ⟨hp, hle⟩
    rw [hemp] at hmem; exact notMem_empty _ hmem
  | succ n ih =>
    intro H hH hcard
    by_cases hemp : (H.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆)).Nonempty
    · obtain ⟨p, hp_f⟩ := hemp
      have hp : p ∈ H.R := (mem_filter.mp hp_f).1
      have hp_le : (p : ℝ) ≤ P.C₆ := (mem_filter.mp hp_f).2
      obtain ⟨H₁, hH₁_ex, hH₁_nt, hH₁_P, hH₁_R, hH₁_q⟩ := small_iteration (P := P) hH hp
      have hcard₁ : (H₁.R.filter (fun q : ℕ => (q : ℝ) ≤ P.C₆)).card ≤ n := by
        have hsub : H₁.R.filter (fun q : ℕ => (q : ℝ) ≤ P.C₆) ⊆
            (H.R.filter (fun q : ℕ => (q : ℝ) ≤ P.C₆)).erase p := fun q hq => by
          rw [mem_filter] at hq
          have hq' := mem_erase.mp (hH₁_R hq.1)
          exact mem_erase.mpr ⟨hq'.1, mem_filter.mpr ⟨hq'.2, hq.2⟩⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hp_f] at h1
        omega
      obtain ⟨H', hH'_ex, hH'_nt, hH'_P, hH'_R, hH'_q⟩ := ih H₁ hH₁_nt hcard₁
      refine ⟨H', ?_, hH'_nt, ?_, hH'_R, ?_⟩
      · refine ⟨hH'_ex.1.trans hH₁_ex.1, fun q hq => ?_⟩
        rw [mem_sdiff] at hq
        by_cases hq1 : q ∈ H₁.P
        · rw [hH'_ex.1.2.2.1 q hq1, hH'_ex.1.2.2.2 q hq1]
          have h1 := hH₁_ex.2 q (mem_sdiff.mpr ⟨hq1, hq.2⟩)
          exact ⟨fun v hv => h1.1 v (hH'_ex.1.1.2.1 hv), fun w hw => h1.2 w (hH'_ex.1.1.2.2.1 hw)⟩
        · exact hH'_ex.2 q (mem_sdiff.mpr ⟨hq.1, hq1⟩)
      · intro q hq
        have h1 := hH'_P hq
        rw [mem_union] at h1 ⊢
        rcases h1 with hq1 | hq2
        · rw [hH₁_P, mem_insert] at hq1
          rcases hq1 with rfl | hqH
          · exact Or.inr hp_f
          · exact Or.inl hqH
        · rw [mem_filter] at hq2
          exact Or.inr (mem_filter.mpr ⟨(mem_erase.mp (hH₁_R hq2.1)).2, hq2.2⟩)
      · calc H.quality P.θ / P.C₅ ^ (n + 1)
            = (H.quality P.θ / P.C₅) / P.C₅ ^ n := by rw [pow_succ', div_div]
          _ ≤ H₁.quality P.θ / P.C₅ ^ n := div_le_div_of_nonneg_right hH₁_q (pow_nonneg P.C₅_pos.le n)
          _ ≤ H'.quality P.θ := hH'_q
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨H, ⟨IsSubgraph.refl H, fun p hp => by simp at hp⟩, hH, subset_union_left, ?_, ?_⟩
      · intro p hp
        by_contra hle; push Not at hle
        have hmem : p ∈ H.R.filter (fun p : ℕ => (p : ℝ) ≤ P.C₆) := mem_filter.mpr ⟨hp, hle⟩
        rw [hemp] at hmem; exact notMem_empty _ hmem
      · exact div_le_self (quality_nonneg _ _) (one_le_pow₀ (by linarith [P.C₅_ge_C₃, P.C₃_ge]))

/-! ### Lemma 7.4 (`lem:MainLem`) & Proposition 6.2 (`prop:IterationStep1`) -/

private lemma prod_le_sq_avg (x y : ℝ) :
    (1 - x) * (1 - y) ≤ (1 - (x + y) / 2) ^ 2 ∧ x * y ≤ ((x + y) / 2) ^ 2 :=
  ⟨by nlinarith [sq_nonneg (x - y)], by nlinarith [sq_nonneg (x - y)]⟩

set_option maxHeartbeats 1600000 in
/-- Lemma 7.4 (`lem:MainLem`): For `p ∈ R(G)` with `p > C₂`, either we get a maximal exact
GCD subgraph with quality gain `M^{1_{f'(p) ≠ g'(p)}}`, or some `k ∈ ℤ` captures `≥ 1 - C₂/p`
weight on both sides. -/
lemma main_lemma_large_prime {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    {p : ℕ} (hp : p ∈ G.R) (hp_big : P.C₂ < (p : ℝ)) :
    (∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.NonTrivial ∧ G'.IsMaximal P.θ ∧
      G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧
      (if G'.f p ≠ G'.g p then P.M else 1) * G.quality P.θ ≤ G'.quality P.θ) ∨
    (∃ k : ℤ,
      1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V ∧
      1 - P.C₂ / p ≤ WBGraph.vWeight G.G.μ (G.Wp p k) / WBGraph.vWeight G.G.μ G.G.W) := by
  have hpp := (mem_R_iff.mp hp).1
  have hp_not := (mem_R_iff.mp hp).2.1
  by_cases hex : ∃ k : ℤ, ∃ l : ℤ,
      (if k ≠ l then P.M else 1) * G.quality P.θ ≤ (G.restrictP p hpp hp_not k l).quality P.θ
  · left
    obtain ⟨k, l, hq⟩ := hex
    set H := G.restrictP p hpp hp_not k l
    obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := H.exists_maximal_gcd_subgraph P.θ
    have hq_tot : (if G'.f p ≠ G'.g p then P.M else 1) * G.quality P.θ ≤ G'.quality P.θ := by
      have hf : G'.f p = k := by rw [hG'_f]; exact Function.update_self p k G.f
      have hg : G'.g p = l := by rw [hG'_g]; exact Function.update_self p l G.g
      rw [hf, hg]; exact hq.trans hG'_q
    have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (θ := P.θ) (by linarith [P.θ_gt_two]) (by
      have hfac : 0 < (if G'.f p ≠ G'.g p then P.M else 1) := by split_ifs <;> linarith [P.hM]
      exact lt_of_lt_of_le (mul_pos hfac (quality_pos_of_nonTrivial _ hG)) hq_tot)
    have hex_G : G'.IsExactSubgraph G := by
      refine ⟨hG'_ex.1.trans (G.restrictP_isExactSubgraph p hpp hp_not k l).1, fun q hq => ?_⟩
      have hqH : q ∈ H.P \ G.P := by rwa [← hG'_P]
      have h1 := (G.restrictP_isExactSubgraph p hpp hp_not k l).2 q hqH
      rw [hG'_f, hG'_g]
      exact ⟨fun v hv => h1.1 v (hG'_ex.1.1.2.1 hv), fun w hw => h1.2 w (hG'_ex.1.1.2.2.1 hw)⟩
    refine ⟨G', hex_G, hnt, hG'_max, by rw [hG'_P]; rfl,
      (R_subset_of_subgraph hG'_ex.1).trans (G.R_restrictP_subset p hpp hp_not k l), hq_tot⟩
  · right
    push Not at hex
    set S := G.valSupport p
    have hS_ne : S.Nonempty := by
      obtain ⟨e, he⟩ := hG
      exact ⟨padicValRatInt p e.1, mem_union_left _ (mem_image_of_mem _ (mem_product.mp (G.G.E_sub he)).1)⟩
    set α : ℤ → ℝ := fun k => WBGraph.vWeight G.G.μ (G.Vp p k) / WBGraph.vWeight G.G.μ G.G.V
    set β : ℤ → ℝ := fun l => WBGraph.vWeight G.G.μ (G.Wp p l) / WBGraph.vWeight G.G.μ G.G.W
    have hE_pos := hG.eWeight_pos
    have hV_pos := hG.vWeight_V_pos
    have hW_pos := hG.vWeight_W_pos
    have hα_nn : ∀ k ∈ S, 0 ≤ α k := fun k _ => div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hV_pos.le
    have hβ_nn : ∀ l ∈ S, 0 ≤ β l := fun l _ => div_nonneg (WBGraph.vWeight_nonneg G.G.μ_pos _) hW_pos.le
    have hα_sum : ∑ k ∈ S, α k = 1 := by simp only [α, S, ← sum_div, sum_vWeight_Vp, div_self hV_pos.ne']
    have hβ_sum : ∑ l ∈ S, β l = 1 := by simp only [β, S, ← sum_div, sum_vWeight_Wp, div_self hW_pos.ne']
    have hα_le1 : ∀ k ∈ S, α k ≤ 1 := fun k hk => hα_sum ▸ single_le_sum hα_nn hk
    have hβ_le1 : ∀ l ∈ S, β l ≤ 1 := fun l hl => hβ_sum ▸ single_le_sum hβ_nn hl
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hθ_pos : 0 < P.θ := by linarith [P.θ_gt_two]
    have hM_pos : 0 < P.M := by linarith [P.hM]
    set γ : ℝ := (P.θ - 1) / P.θ
    have hγ_gt : (1 : ℝ) / 2 < γ := by
      simp only [γ]; rw [div_lt_div_iff₀ (by norm_num) (by linarith [P.θ_gt_two])]; linarith [P.θ_gt_two]
    have hγ_lt1 : γ < 1 := by
      simp only [γ]; rw [div_lt_one (by linarith [P.θ_gt_two])]; linarith
    set δ : ℝ := 2 * γ - 1
    have hδ_eq : δ = P.τ / P.θ := by
      simp only [δ, γ, GCDParams.τ]; field_simp [show P.θ ≠ 0 by linarith [P.θ_gt_two]]; ring
    have hδ_pos : 0 < δ := by linarith
    -- Pick `k₀ ∈ S` maximizing `α k * β k`
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S.exists_max_image (fun k => α k * β k) hS_ne
    refine ⟨k₀, ?_⟩
    set x : ℝ := 1 - α k₀
    set y : ℝ := 1 - β k₀
    have hx_nn : 0 ≤ x := by linarith [hα_le1 k₀ hk₀_mem]
    have hy_nn : 0 ≤ y := by linarith [hβ_le1 k₀ hk₀_mem]
    -- Edge ratio bounds from `hex`
    have hdiag_term : ∀ k ∈ S, WBGraph.eWeight G.G.μ (G.Ep p k k) / WBGraph.eWeight G.G.μ G.G.E ≤
        (α k * β k) ^ γ := by
      intro k hk
      have hq := hex k k
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_mul] at hq
      have h1 := edge_ratio_le_of_quality_le (θ := P.θ) (K := 1) (by linarith [P.θ_gt_two]) hG hpp hp_not k k (by norm_num) (by linarith)
      simp only [Real.one_rpow, one_mul, sub_self, Int.natAbs_zero, Nat.cast_zero, neg_zero,
        zero_div, Real.rpow_zero, mul_one] at h1
      rw [← Real.mul_rpow (hα_nn k hk) (hβ_nn k hk)] at h1
      exact h1
    have hoff_term : ∀ k ∈ S, ∀ l ∈ S, k ≠ l →
        WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E ≤
        P.M ^ (1 / P.θ) * (α k) ^ γ * (β l) ^ γ * (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) := by
      intro k hk l hl hne
      have hq := hex k l
      rw [if_pos hne] at hq
      have h1 := edge_ratio_le_of_quality_le (by linarith [P.θ_gt_two]) hG hpp hp_not k l
        (by linarith [P.hM]) hq.le
      have habs : (k - l).natAbs = (l - k).natAbs := by rw [← Int.natAbs_neg]; congr 1; ring
      rwa [habs] at h1
    -- Split `1 = D_sum + O_sum`
    set D_sum := ∑ k ∈ S, WBGraph.eWeight G.G.μ (G.Ep p k k) / WBGraph.eWeight G.G.μ G.G.E
    set O_sum := ∑ k ∈ S, ∑ l ∈ S.erase k, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E
    have hsplit_1 : (1 : ℝ) = D_sum + O_sum := by
      have htot : (1 : ℝ) = ∑ k ∈ S, ∑ l ∈ S, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E := by
        simp_rw [← sum_div]; rw [sum_eWeight_Ep, div_self hE_pos.ne']
      rw [htot, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [← add_sum_erase S _ hk]
    set q : ℝ := (p : ℝ) ^ (-(1 / P.θ))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hp_pos _
    have hq_le_half : q ≤ 1 / 2 := by
      simp only [q]
      rw [Real.rpow_neg hp_pos.le, inv_le_comm₀ (by positivity) (by norm_num)]
      have h2pow : (2 : ℝ) ^ P.θ ≤ (p : ℝ) := by
        calc (2 : ℝ) ^ P.θ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [P.θ_lt])
          _ = 8 := by norm_num
          _ ≤ (p : ℝ) := by linarith [hp_big, P.C₂_ge]
      have htake := Real.rpow_le_rpow (by positivity) h2pow (show 0 ≤ 1 / P.θ by positivity)
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith [P.θ_gt_two]), Real.rpow_one] at htake
      rw [one_div, inv_inv]; exact htake
    have hq_lt1 : q < 1 := by linarith
    -- Helper: `(p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) = q ^ (l - k).natAbs`
    have hq_pow : ∀ k l : ℤ, (p : ℝ) ^ (-((l - k).natAbs : ℝ) / P.θ) = q ^ (l - k).natAbs := fun k l => by
      simp only [q]
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]; congr 1; ring
    -- First rule out `max x y ≥ 1 / 2` (Case A)
    have hxy_lt_half : x < 1 / 2 ∧ y < 1 / 2 := by
      by_contra hbig
      push Not at hbig
      have hm_le : α k₀ * β k₀ ≤ 1 / 2 := by
        rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
        · have : α k₀ ≤ 1 / 2 := by linarith
          nlinarith [hα_nn k₀ hk₀_mem, hβ_nn k₀ hk₀_mem, hβ_le1 k₀ hk₀_mem]
        · have hy : 1 / 2 ≤ y := hbig hx
          have : β k₀ ≤ 1 / 2 := by linarith
          nlinarith [hα_nn k₀ hk₀_mem, hβ_nn k₀ hk₀_mem, hα_le1 k₀ hk₀_mem]
      -- Diagonal bound: `D_sum ≤ (1/2)^(δ/2) ≤ 1 - τ/15`
      have hD_le : D_sum ≤ (1 / 2 : ℝ) ^ (δ / 2) := by
        have hcs : ∑ k ∈ S, Real.sqrt (α k * β k) ≤ 1 := by
          have := sum_sqrt_shift_le_one S hα_nn hβ_nn hα_sum.le hβ_sum.le 0
          have hfilt : S.filter (fun k => k + 0 ∈ S) = S := by ext k; simp
          rw [hfilt] at this; simpa using this
        calc D_sum ≤ ∑ k ∈ S, (α k * β k) ^ γ := sum_le_sum hdiag_term
          _ ≤ ∑ k ∈ S, (1 / 2 : ℝ) ^ (δ / 2) * Real.sqrt (α k * β k) := by
              refine sum_le_sum fun k hk => ?_
              rcases eq_or_lt_of_le (mul_nonneg (hα_nn k hk) (hβ_nn k hk)) with h0 | hpos
              · rw [← h0, Real.zero_rpow (by linarith), Real.sqrt_zero, mul_zero]
              · have hmax_k : α k * β k ≤ 1 / 2 := (hk₀_max k hk).trans hm_le
                have hexp : γ = δ / 2 + 1 / 2 := by simp only [δ]; ring
                rw [hexp, Real.rpow_add hpos, ← Real.sqrt_eq_rpow]
                exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hmax_k (by linarith)) (Real.sqrt_nonneg _)
          _ = (1 / 2 : ℝ) ^ (δ / 2) * ∑ k ∈ S, Real.sqrt (α k * β k) := (mul_sum _ _ _).symm
          _ ≤ (1 / 2 : ℝ) ^ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (1 / 2 : ℝ) ^ (δ / 2) := mul_one _
      have hD_num : (1 / 2 : ℝ) ^ (δ / 2) ≤ 1 - P.τ / 15 := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [hlog2]
        set t : ℝ := (δ / 2) * Real.log 2
        have ht_pos : 0 < t := mul_pos (by linarith) (Real.log_pos (by norm_num))
        have ht_le1 : t ≤ 1 / 2 := by
          have hδ1 : δ ≤ 1 / 200 := by rw [hδ_eq]; rw [div_le_iff₀ (by linarith [P.θ_gt_two])]; linarith [P.τ_lt, P.θ_gt_two]
          have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          simp only [t]; nlinarith
        -- `exp (-t) = 1 / exp t ≤ 1 / (1 + t) = 1 - t / (1 + t) ≤ 1 - (2/3) * t` for `t ∈ [0, 1/2]`
        have hexp_le : Real.exp (-t) ≤ 1 - (2 / 3) * t := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by linarith)]
          have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have h2 : (1 - (2 / 3) * t)⁻¹ ≤ 1 + t := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
          exact h2.trans h1
        have ht_ge : P.τ / 10 ≤ t := by
          have hδ_ge : P.τ / 2.01 ≤ δ := by
            rw [hδ_eq]; exact div_le_div_of_nonneg_left P.τ_pos.le (by linarith [P.θ_gt_two]) P.θ_lt.le
          have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hnum : (1 : ℝ) / 10 ≤ 1 / 2.01 / 2 * 0.69 := by norm_num
          have hmul : P.τ * (1 / 10) ≤ P.τ * (1 / 2.01 / 2 * 0.69) := mul_le_mul_of_nonneg_left hnum P.τ_pos.le
          calc P.τ / 10 ≤ (P.τ / 2.01) / 2 * 0.69 := by convert hmul using 1 <;> ring
            _ ≤ (δ / 2) * Real.log 2 := mul_le_mul (by linarith) hl2 (by norm_num) (by linarith)
        have : Real.exp (-Real.log 2 * (δ / 2)) = Real.exp (-t) := by congr 1; simp only [t]; ring
        rw [this]; linarith
      -- Off-diagonal bound: `O_sum ≤ M^(1/θ) * (2 * q / (1 - q)) ≤ 4 * (M / p)^(1/θ) < τ / 15`
      set D := (S ×ˢ S).image (fun kl => kl.2 - kl.1)
      have hO_le : O_sum ≤ 4 * (P.M / p) ^ (1 / P.θ) := by
        have h1 : O_sum ≤ P.M ^ (1 / P.θ) * ∑ k ∈ S, ∑ l ∈ S.erase k, Real.sqrt (α k * β l) * q ^ (l - k).natAbs := by
          simp_rw [mul_sum]
          refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
          have hne : k ≠ l := (mem_erase.mp hl).1.symm
          have hlS : l ∈ S := (mem_erase.mp hl).2
          have hpow : (α k) ^ γ * (β l) ^ γ ≤ Real.sqrt (α k * β l) := by
            rw [← Real.mul_rpow (hα_nn k hk) (hβ_nn l hlS), Real.sqrt_eq_rpow]
            rcases eq_or_lt_of_le (mul_nonneg (hα_nn k hk) (hβ_nn l hlS)) with h0 | hpos
            · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
            · exact Real.rpow_le_rpow_of_exponent_ge hpos
                (by nlinarith [hα_nn k hk, hβ_nn l hlS, hα_le1 k hk, hβ_le1 l hlS]) hγ_gt.le
          have h2 := hoff_term k hk l hlS hne
          rw [hq_pow] at h2
          calc WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E
              ≤ P.M ^ (1 / P.θ) * ((α k) ^ γ * (β l) ^ γ) * q ^ (l - k).natAbs := h2.trans_eq (by ring)
            _ ≤ P.M ^ (1 / P.θ) * Real.sqrt (α k * β l) * q ^ (l - k).natAbs := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
            _ = P.M ^ (1 / P.θ) * (Real.sqrt (α k * β l) * q ^ (l - k).natAbs) := by ring
        have h2 : ∑ k ∈ S, ∑ l ∈ S.erase k, Real.sqrt (α k * β l) * q ^ (l - k).natAbs ≤ 2 * q / (1 - q) := by
          -- Reindex by `d = l - k ∈ D.erase 0`
          have hreindex : ∑ k ∈ S, ∑ l ∈ S.erase k, Real.sqrt (α k * β l) * q ^ (l - k).natAbs =
              ∑ d ∈ D.erase 0, q ^ d.natAbs * ∑ k ∈ S.filter (fun k => k + d ∈ S), Real.sqrt (α k * β (k + d)) := by
            have hset : ((S ×ˢ S).filter (fun kl => kl.1 ≠ kl.2)) = (S.sigma (fun k => S.erase k)).image (fun s => (s.1, s.2)) := by
              ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, mem_sigma, mem_erase, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨ha, hb⟩, hne⟩; exact ⟨⟨a, b⟩, ⟨ha, hne.symm, hb⟩, rfl, rfl⟩
              · rintro ⟨⟨a', b'⟩, ⟨ha', hne, hb'⟩, rfl, rfl⟩; exact ⟨⟨ha', hb'⟩, hne.symm⟩
            have hlhs : ∑ k ∈ S, ∑ l ∈ S.erase k, Real.sqrt (α k * β l) * q ^ (l - k).natAbs =
                ∑ kl ∈ (S ×ˢ S).filter (fun kl => kl.1 ≠ kl.2), Real.sqrt (α kl.1 * β kl.2) * q ^ (kl.2 - kl.1).natAbs := by
              rw [hset, sum_image (fun a _ b _ h => by
                cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)),
                sum_sigma']
            rw [hlhs]
            have hmap : ∀ kl ∈ (S ×ˢ S).filter (fun kl => kl.1 ≠ kl.2), kl.2 - kl.1 ∈ D.erase 0 := fun kl hkl => by
              rw [mem_filter] at hkl
              exact mem_erase.mpr ⟨by omega, mem_image_of_mem _ hkl.1⟩
            rw [← sum_fiberwise_of_maps_to hmap]
            refine sum_congr rfl fun d hd => ?_
            have hd0 : d ≠ 0 := (mem_erase.mp hd).1
            rw [mul_sum]
            refine sum_nbij Prod.fst
              (fun kl hkl => by
                rw [mem_filter, mem_filter, mem_product] at hkl
                exact mem_filter.mpr ⟨hkl.1.1.1, by rw [show kl.1 + d = kl.2 by omega]; exact hkl.1.1.2⟩)
              (fun a ha b hb h => by
                rw [mem_coe, mem_filter] at ha hb
                exact Prod.ext h (by omega))
              (fun k hk => by
                rw [mem_coe, mem_filter] at hk
                exact ⟨(k, k + d), mem_coe.mpr (mem_filter.mpr
                  ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk.1, hk.2⟩, by omega⟩, by omega⟩), rfl⟩)
              (fun kl hkl => by
                rw [mem_filter] at hkl
                rw [hkl.2, mul_comm, show kl.1 + d = kl.2 by omega])
          rw [hreindex]
          exact (sum_le_sum fun d _ => mul_le_of_le_one_right (by positivity)
            (sum_sqrt_shift_le_one S hα_nn hβ_nn hα_sum.le hβ_sum.le d)).trans (sum_geom_nonzero_le D hq_pos hq_lt1)
        have h3 : 2 * q / (1 - q) ≤ 4 * q := by rw [div_le_iff₀ (by linarith)]; nlinarith
        have h4 : P.M ^ (1 / P.θ) * (4 * q) = 4 * (P.M / p) ^ (1 / P.θ) := by
          simp only [q]
          rw [Real.div_rpow hM_pos.le hp_pos.le, div_eq_mul_inv, Real.rpow_neg hp_pos.le]; ring
        calc O_sum ≤ P.M ^ (1 / P.θ) * (2 * q / (1 - q)) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ P.M ^ (1 / P.θ) * (4 * q) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 4 * (P.M / p) ^ (1 / P.θ) := h4
      have hO_lt : 4 * (P.M / p) ^ (1 / P.θ) < P.τ / 15 := by
        have hpow : (4 * (P.M / p) ^ (1 / P.θ)) ^ P.θ < (P.τ / 15) ^ P.θ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
              one_div_mul_cancel (by linarith [P.θ_gt_two]), Real.rpow_one]
          have h4pow : (4 : ℝ) ^ P.θ ≤ 64 := by
            calc (4 : ℝ) ^ P.θ ≤ (4 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [P.θ_lt])
              _ = 64 := by norm_num
          have hMp : P.M / p < P.τ ^ 3 / 10 ^ 13 := by
            rw [div_lt_div_iff₀ hp_pos (by norm_num)]
            have hC₂_eq : P.C₂ = 10 ^ 13 * P.M / P.τ ^ 3 := by
              simp only [GCDParams.C₂, GCDParams.C₁, div_pow]; ring
            rw [hC₂_eq, div_lt_iff₀ (pow_pos P.τ_pos 3)] at hp_big
            nlinarith
          have hτ_pow : (P.τ / 15) ^ 3 ≤ (P.τ / 15) ^ P.θ := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge (by linarith [P.τ_pos])
              (by linarith [P.τ_lt]) (by norm_num; linarith [P.θ_lt])
          have h64 : 64 * (P.τ ^ 3 / 10 ^ 13) < (P.τ / 15) ^ 3 := by
            have hτ3 : 0 < P.τ ^ 3 := pow_pos P.τ_pos 3
            rw [div_pow]
            nlinarith
          have hstep : (4 : ℝ) ^ P.θ * (P.M / p) < 64 * (P.τ ^ 3 / 10 ^ 13) := by
            calc (4 : ℝ) ^ P.θ * (P.M / p) ≤ 64 * (P.M / p) := mul_le_mul_of_nonneg_right h4pow (by positivity)
              _ < 64 * (P.τ ^ 3 / 10 ^ 13) := mul_lt_mul_of_pos_left hMp (by norm_num)
          linarith
        have htake := Real.rpow_lt_rpow (by positivity) hpow (show 0 < 1 / P.θ by positivity)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hθ_pos.ne', Real.rpow_one,
             ← Real.rpow_mul (by linarith [P.τ_pos]), mul_one_div_cancel hθ_pos.ne', Real.rpow_one] at htake
      linarith
    -- Case B: `x < 1/2` and `y < 1/2`!
    -- Step B1: Diagonal bound `D_sum ≤ 1 - (δ/4) * (x + y)`
    have hx_sum : ∑ k ∈ S.erase k₀, α k = x := by
      have := add_sum_erase S α hk₀_mem; linarith
    have hy_sum : ∑ l ∈ S.erase k₀, β l = y := by
      have := add_sum_erase S β hk₀_mem; linarith
    have hD_B : D_sum ≤ 1 - (δ / 4) * (x + y) := by
      have hD_split : D_sum ≤ ((1 - x) * (1 - y)) ^ γ + (x * y) ^ γ := by
        have h1 : D_sum ≤ ∑ k ∈ S, (α k * β k) ^ γ := sum_le_sum hdiag_term
        rw [← add_sum_erase S _ hk₀_mem] at h1
        have hrest : ∑ k ∈ S.erase k₀, (α k * β k) ^ γ ≤ (x * y) ^ γ := by
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt (S.erase k₀)
            (fun k => (α k) ^ γ) (fun k => (β k) ^ γ)
          have hlhs : ∑ k ∈ S.erase k₀, (α k * β k) ^ γ = ∑ k ∈ S.erase k₀, (α k) ^ γ * (β k) ^ γ :=
            sum_congr rfl fun k hk => Real.mul_rpow (hα_nn k (mem_erase.mp hk).2) (hβ_nn k (mem_erase.mp hk).2)
          have hα2 : ∑ k ∈ S.erase k₀, ((α k) ^ γ) ^ 2 ≤ x ^ (2 * γ) := by
            have heq : ∑ k ∈ S.erase k₀, ((α k) ^ γ) ^ 2 = ∑ k ∈ S.erase k₀, (α k) ^ (2 * γ) :=
              sum_congr rfl fun k hk => by
                rw [← Real.rpow_natCast ((α k) ^ γ), ← Real.rpow_mul (hα_nn k (mem_erase.mp hk).2)]; congr 1; ring
            rw [heq, ← hx_sum]
            exact sum_rpow_le_rpow_sum _ (fun k hk => hα_nn k (mem_erase.mp hk).2) (by linarith)
          have hβ2 : ∑ k ∈ S.erase k₀, ((β k) ^ γ) ^ 2 ≤ y ^ (2 * γ) := by
            have heq : ∑ k ∈ S.erase k₀, ((β k) ^ γ) ^ 2 = ∑ k ∈ S.erase k₀, (β k) ^ (2 * γ) :=
              sum_congr rfl fun k hk => by
                rw [← Real.rpow_natCast ((β k) ^ γ), ← Real.rpow_mul (hβ_nn k (mem_erase.mp hk).2)]; congr 1; ring
            rw [heq, ← hy_sum]
            exact sum_rpow_le_rpow_sum _ (fun k hk => hβ_nn k (mem_erase.mp hk).2) (by linarith)
          rw [hlhs]
          calc ∑ k ∈ S.erase k₀, (α k) ^ γ * (β k) ^ γ
              ≤ Real.sqrt (∑ k ∈ S.erase k₀, ((α k) ^ γ) ^ 2) * Real.sqrt (∑ k ∈ S.erase k₀, ((β k) ^ γ) ^ 2) := hcs
            _ ≤ Real.sqrt (x ^ (2 * γ)) * Real.sqrt (y ^ (2 * γ)) :=
                mul_le_mul (Real.sqrt_le_sqrt hα2) (Real.sqrt_le_sqrt hβ2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = x ^ γ * y ^ γ := by
                rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn, ← Real.rpow_mul hy_nn]
                congr 1 <;> (congr 1; ring)
            _ = (x * y) ^ γ := (Real.mul_rpow hx_nn hy_nn).symm
        have hfirst : (α k₀ * β k₀) ^ γ = ((1 - x) * (1 - y)) ^ γ := by
          congr 1; simp only [x, y]; ring
        linarith
      set w : ℝ := (x + y) / 2
      have hw0 : 0 ≤ w := by simp only [w]; linarith
      have hw_half : w ≤ 1 / 2 := by simp only [w]; linarith
      have hprod1 : (1 - x) * (1 - y) ≤ (1 - w) ^ 2 := (prod_le_sq_avg x y).1
      have hprod2 : x * y ≤ w ^ 2 := (prod_le_sq_avg x y).2
      have ht1 : ((1 - x) * (1 - y)) ^ γ ≤ 1 - w := by
        calc ((1 - x) * (1 - y)) ^ γ ≤ ((1 - w) ^ 2) ^ γ := Real.rpow_le_rpow (by nlinarith) hprod1 (by linarith)
          _ = (1 - w) ^ (2 * γ) := by rw [← Real.rpow_natCast (1 - w), ← Real.rpow_mul (by linarith)]; norm_cast
          _ ≤ (1 - w) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
          _ = 1 - w := Real.rpow_one _
      have ht2 : (x * y) ^ γ ≤ w * (1 - δ / 2) := by
        have h2d : (1 / 2 : ℝ) ^ δ ≤ 1 - δ / 2 := by
          rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
          set t := δ * Real.log 2
          have ht_pos : 0 < t := mul_pos hδ_pos (Real.log_pos (by norm_num))
          have ht_le : t ≤ 1 / 4 := by
            have hδ1 : δ ≤ 1 / 200 := by rw [hδ_eq]; rw [div_le_iff₀ (by linarith [P.θ_gt_two])]; linarith [P.τ_lt, P.θ_gt_two]
            have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            simp only [t]; nlinarith
          have hexp : Real.exp (-t) ≤ 1 - (4 / 5) * t := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by linarith)]
            have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
            have h2 : (1 - (4 / 5) * t)⁻¹ ≤ 1 + t := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [ht_pos]
            exact h2.trans h1
          have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have : Real.exp (-Real.log 2 * δ) = Real.exp (-t) := by congr 1; simp only [t]; ring
          rw [this]; nlinarith [hδ_pos]
        rcases eq_or_lt_of_le hw0 with hw_eq | hw_pos
        · rw [← hw_eq, zero_mul]
          have hx0 : x = 0 := by simp only [w] at hw_eq; linarith
          rw [hx0, zero_mul, Real.zero_rpow (by linarith)]
        · calc (x * y) ^ γ ≤ (w ^ 2) ^ γ := Real.rpow_le_rpow (by positivity) hprod2 (by linarith)
            _ = w ^ (1 + δ) := by
                rw [← Real.rpow_natCast w, ← Real.rpow_mul hw0]; congr 1; simp only [δ]; ring
            _ = w * w ^ δ := by rw [Real.rpow_add hw_pos, Real.rpow_one]
            _ ≤ w * (1 / 2 : ℝ) ^ δ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw0 hw_half hδ_pos.le) hw0
            _ ≤ w * (1 - δ / 2) := mul_le_mul_of_nonneg_left h2d hw0
      have : 1 - w + w * (1 - δ / 2) = 1 - (δ / 4) * (x + y) := by simp only [w]; ring
      linarith
    -- Step B2: Off-diagonal bound `O_sum ≤ 12 * M^(1/θ) * (x + y)^γ * p^(-1/θ)`
    have hO_B : O_sum ≤ 12 * P.M ^ (1 / P.θ) * (x + y) ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by
      -- Split `O_sum = O₁ (k = k₀, l ≠ k₀) + O₂ (k ≠ k₀, l = k₀) + O₃ (k ≠ k₀, l ≠ k₀, k ≠ l)`
      have hO_split : O_sum =
          (∑ l ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k₀ l) / WBGraph.eWeight G.G.μ G.G.E) +
          (∑ k ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k k₀) / WBGraph.eWeight G.G.μ G.G.E) +
          (∑ k ∈ S.erase k₀, ∑ l ∈ (S.erase k₀).erase k, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E) := by
        simp only [O_sum]
        rw [← add_sum_erase S _ hk₀_mem, add_assoc]
        congr 1
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k hk => ?_
        have hk₀_in : k₀ ∈ S.erase k := mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, hk₀_mem⟩
        rw [← add_sum_erase (S.erase k) _ hk₀_in, erase_right_comm]
      -- Hölder conjugate for O₁ and O₂: `p_H = θ / (θ - 1)`, `q_H = θ`
      have hconj : Real.HolderConjugate (P.θ / (P.θ - 1)) P.θ := by
        refine Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div (by linarith [P.θ_gt_two])]; linarith [P.θ_gt_two], ?_⟩
        field_simp [show P.θ ≠ 0 by linarith [P.θ_gt_two], show P.θ - 1 ≠ 0 by linarith [P.θ_gt_two]]; ring
      have hO1 : ∑ l ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k₀ l) / WBGraph.eWeight G.G.μ G.G.E ≤
          4 * P.M ^ (1 / P.θ) * y ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by
        have h1 : ∑ l ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k₀ l) / WBGraph.eWeight G.G.μ G.G.E ≤
            P.M ^ (1 / P.θ) * ∑ l ∈ S.erase k₀, (β l) ^ γ * (p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ) := by
          rw [mul_sum]
          refine sum_le_sum fun l hl => ?_
          have h2 := hoff_term k₀ hk₀_mem l (mem_erase.mp hl).2 (mem_erase.mp hl).1.symm
          have hαk : (α k₀) ^ γ ≤ 1 := Real.rpow_le_one (hα_nn k₀ hk₀_mem) (hα_le1 k₀ hk₀_mem) (by linarith)
          calc WBGraph.eWeight G.G.μ (G.Ep p k₀ l) / WBGraph.eWeight G.G.μ G.G.E
              ≤ P.M ^ (1 / P.θ) * (α k₀) ^ γ * (β l) ^ γ * (p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ) := h2
            _ ≤ P.M ^ (1 / P.θ) * 1 * (β l) ^ γ * (p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ) := by
                gcongr; exact Real.rpow_nonneg (hβ_nn l (mem_erase.mp hl).2) _
            _ = P.M ^ (1 / P.θ) * ((β l) ^ γ * (p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ)) := by ring
        have hhold := Real.inner_le_Lp_mul_Lq (S.erase k₀)
          (fun l => (β l) ^ γ) (fun l => (p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ)) hconj
        have hLp : (∑ l ∈ S.erase k₀, |(β l) ^ γ| ^ (P.θ / (P.θ - 1))) ^ (1 / (P.θ / (P.θ - 1))) = y ^ γ := by
          have hs : ∑ l ∈ S.erase k₀, |(β l) ^ γ| ^ (P.θ / (P.θ - 1)) = y := by
            rw [← hy_sum]
            refine sum_congr rfl fun l hl => ?_
            have hnn := hβ_nn l (mem_erase.mp hl).2
            rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn]
            have hexp : γ * (P.θ / (P.θ - 1)) = 1 := by
              simp only [γ]; field_simp [hθ_pos.ne', show P.θ - 1 ≠ 0 by linarith [P.θ_gt_two]]
            rw [hexp, Real.rpow_one]
          rw [hs, one_div_div]
        have hLq : (∑ l ∈ S.erase k₀, |(p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ)| ^ P.θ) ^ (1 / P.θ) ≤
            4 * (p : ℝ) ^ (-(1 / P.θ)) := by
          have hs : ∑ l ∈ S.erase k₀, |(p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ)| ^ P.θ ≤ 4 * (p : ℝ) ^ (-1 : ℤ) := by
            have heq : ∑ l ∈ S.erase k₀, |(p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ)| ^ P.θ =
                ∑ l ∈ S.filter (fun l => 0 + 1 ≤ (l - k₀).natAbs), (p : ℝ) ^ (-(l - k₀).natAbs : ℤ) := by
              have hsf : S.erase k₀ = S.filter (fun l => 0 + 1 ≤ (l - k₀).natAbs) := by
                ext l; simp only [mem_erase, mem_filter]
                exact ⟨fun ⟨hne, hl⟩ => ⟨hl, by omega⟩, fun ⟨hl, hge⟩ => ⟨by omega, hl⟩⟩
              rw [hsf]
              refine sum_congr rfl fun l _ => ?_
              rw [abs_of_nonneg (Real.rpow_nonneg hp_pos.le _), ← Real.rpow_mul hp_pos.le,
                  div_mul_cancel₀ _ (by linarith [P.θ_gt_two]), ← Real.rpow_intCast]; simp
            rw [heq]
            simpa using sum_inv_pow_abs_ge p hp2 0 S k₀
          calc (∑ l ∈ S.erase k₀, |(p : ℝ) ^ (-((l - k₀).natAbs : ℝ) / P.θ)| ^ P.θ) ^ (1 / P.θ)
              ≤ (4 * (p : ℝ) ^ (-1 : ℤ)) ^ (1 / P.θ) := Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hs (by positivity)
            _ = (4 : ℝ) ^ (1 / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), zpow_neg_one, ← Real.rpow_neg_one,
                    ← Real.rpow_mul hp_pos.le]; congr 2; ring
            _ ≤ 4 * (p : ℝ) ^ (-(1 / P.θ)) := by
                gcongr
                calc (4 : ℝ) ^ (1 / P.θ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
                  _ = 4 := Real.rpow_one 4
        calc ∑ l ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k₀ l) / WBGraph.eWeight G.G.μ G.G.E
            ≤ P.M ^ (1 / P.θ) * (y ^ γ * (4 * (p : ℝ) ^ (-(1 / P.θ)))) :=
              h1.trans (mul_le_mul_of_nonneg_left (hhold.trans (by rw [hLp]; exact mul_le_mul_of_nonneg_left hLq (by positivity))) (by positivity))
          _ = 4 * P.M ^ (1 / P.θ) * y ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by ring
      have hO2 : ∑ k ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k k₀) / WBGraph.eWeight G.G.μ G.G.E ≤
          4 * P.M ^ (1 / P.θ) * x ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by
        have h1 : ∑ k ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k k₀) / WBGraph.eWeight G.G.μ G.G.E ≤
            P.M ^ (1 / P.θ) * ∑ k ∈ S.erase k₀, (α k) ^ γ * (p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ) := by
          rw [mul_sum]
          refine sum_le_sum fun k hk => ?_
          have h2 := hoff_term k (mem_erase.mp hk).2 k₀ hk₀_mem (mem_erase.mp hk).1
          have hβk : (β k₀) ^ γ ≤ 1 := Real.rpow_le_one (hβ_nn k₀ hk₀_mem) (hβ_le1 k₀ hk₀_mem) (by linarith)
          have habs : (k₀ - k).natAbs = (k - k₀).natAbs := by rw [← Int.natAbs_neg]; congr 1; ring
          rw [habs] at h2
          calc WBGraph.eWeight G.G.μ (G.Ep p k k₀) / WBGraph.eWeight G.G.μ G.G.E
              ≤ P.M ^ (1 / P.θ) * (α k) ^ γ * (β k₀) ^ γ * (p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ) := h2
            _ ≤ P.M ^ (1 / P.θ) * (α k) ^ γ * 1 * (p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ) := by
                gcongr; exact mul_nonneg (by positivity) (Real.rpow_nonneg (hα_nn k (mem_erase.mp hk).2) _)
            _ = P.M ^ (1 / P.θ) * ((α k) ^ γ * (p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ)) := by ring
        have hhold := Real.inner_le_Lp_mul_Lq (S.erase k₀)
          (fun k => (α k) ^ γ) (fun k => (p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ)) hconj
        have hLp : (∑ k ∈ S.erase k₀, |(α k) ^ γ| ^ (P.θ / (P.θ - 1))) ^ (1 / (P.θ / (P.θ - 1))) = x ^ γ := by
          have hs : ∑ k ∈ S.erase k₀, |(α k) ^ γ| ^ (P.θ / (P.θ - 1)) = x := by
            rw [← hx_sum]
            refine sum_congr rfl fun k hk => ?_
            have hnn := hα_nn k (mem_erase.mp hk).2
            rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn]
            have hexp : γ * (P.θ / (P.θ - 1)) = 1 := by
              simp only [γ]; field_simp [hθ_pos.ne', show P.θ - 1 ≠ 0 by linarith [P.θ_gt_two]]
            rw [hexp, Real.rpow_one]
          rw [hs, one_div_div]
        have hLq : (∑ k ∈ S.erase k₀, |(p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ)| ^ P.θ) ^ (1 / P.θ) ≤
            4 * (p : ℝ) ^ (-(1 / P.θ)) := by
          have hs : ∑ k ∈ S.erase k₀, |(p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ)| ^ P.θ ≤ 4 * (p : ℝ) ^ (-1 : ℤ) := by
            have heq : ∑ k ∈ S.erase k₀, |(p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ)| ^ P.θ =
                ∑ k ∈ S.filter (fun k => 0 + 1 ≤ (k - k₀).natAbs), (p : ℝ) ^ (-(k - k₀).natAbs : ℤ) := by
              have hsf : S.erase k₀ = S.filter (fun k => 0 + 1 ≤ (k - k₀).natAbs) := by
                ext k; simp only [mem_erase, mem_filter]
                exact ⟨fun ⟨hne, hk⟩ => ⟨hk, by omega⟩, fun ⟨hk, hge⟩ => ⟨by omega, hk⟩⟩
              rw [hsf]
              refine sum_congr rfl fun k _ => ?_
              rw [abs_of_nonneg (Real.rpow_nonneg hp_pos.le _), ← Real.rpow_mul hp_pos.le,
                  div_mul_cancel₀ _ (by linarith [P.θ_gt_two]), ← Real.rpow_intCast]; simp
            rw [heq]
            simpa using sum_inv_pow_abs_ge p hp2 0 S k₀
          calc (∑ k ∈ S.erase k₀, |(p : ℝ) ^ (-((k - k₀).natAbs : ℝ) / P.θ)| ^ P.θ) ^ (1 / P.θ)
              ≤ (4 * (p : ℝ) ^ (-1 : ℤ)) ^ (1 / P.θ) := Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hs (by positivity)
            _ = (4 : ℝ) ^ (1 / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), zpow_neg_one, ← Real.rpow_neg_one,
                    ← Real.rpow_mul hp_pos.le]; congr 2; ring
            _ ≤ 4 * (p : ℝ) ^ (-(1 / P.θ)) := by
                gcongr
                calc (4 : ℝ) ^ (1 / P.θ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by linarith [P.θ_gt_two]) (by linarith [P.θ_gt_two]))
                  _ = 4 := Real.rpow_one 4
        calc ∑ k ∈ S.erase k₀, WBGraph.eWeight G.G.μ (G.Ep p k k₀) / WBGraph.eWeight G.G.μ G.G.E
            ≤ P.M ^ (1 / P.θ) * (x ^ γ * (4 * (p : ℝ) ^ (-(1 / P.θ)))) :=
              h1.trans (mul_le_mul_of_nonneg_left (hhold.trans (by rw [hLp]; exact mul_le_mul_of_nonneg_left hLq (by positivity))) (by positivity))
          _ = 4 * P.M ^ (1 / P.θ) * x ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by ring
      have hO3 : ∑ k ∈ S.erase k₀, ∑ l ∈ (S.erase k₀).erase k,
            WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E ≤
          4 * P.M ^ (1 / P.θ) * (x * y) ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by
        set S' := S.erase k₀
        set D' := (S' ×ˢ S').image (fun kl => kl.2 - kl.1)
        have h1 : ∑ k ∈ S', ∑ l ∈ S'.erase k, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E ≤
            P.M ^ (1 / P.θ) * ∑ k ∈ S', ∑ l ∈ S'.erase k, (α k) ^ γ * (β l) ^ γ * q ^ (l - k).natAbs := by
          simp_rw [mul_sum]
          refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
          have h2 := hoff_term k (mem_erase.mp hk).2 l (mem_erase.mp (mem_erase.mp hl).2).2 (mem_erase.mp hl).1.symm
          rw [hq_pow] at h2
          exact h2.trans_eq (by ring)
        have h2 : ∑ k ∈ S', ∑ l ∈ S'.erase k, (α k) ^ γ * (β l) ^ γ * q ^ (l - k).natAbs ≤
            (2 * q / (1 - q)) * (x * y) ^ γ := by
          have hreindex : ∑ k ∈ S', ∑ l ∈ S'.erase k, (α k) ^ γ * (β l) ^ γ * q ^ (l - k).natAbs =
              ∑ d ∈ D'.erase 0, q ^ d.natAbs * ∑ k ∈ S'.filter (fun k => k + d ∈ S'), (α k) ^ γ * (β (k + d)) ^ γ := by
            have hset : ((S' ×ˢ S').filter (fun kl => kl.1 ≠ kl.2)) = (S'.sigma (fun k => S'.erase k)).image (fun s => (s.1, s.2)) := by
              ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, mem_sigma, mem_erase, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨ha, hb⟩, hne⟩; exact ⟨⟨a, b⟩, ⟨ha, hne.symm, hb⟩, rfl, rfl⟩
              · rintro ⟨⟨a', b'⟩, ⟨ha', hne, hb'⟩, rfl, rfl⟩; exact ⟨⟨ha', hb'⟩, hne.symm⟩
            have hlhs : ∑ k ∈ S', ∑ l ∈ S'.erase k, (α k) ^ γ * (β l) ^ γ * q ^ (l - k).natAbs =
                ∑ kl ∈ (S' ×ˢ S').filter (fun kl => kl.1 ≠ kl.2), (α kl.1) ^ γ * (β kl.2) ^ γ * q ^ (kl.2 - kl.1).natAbs := by
              rw [hset, sum_image (fun a _ b _ h => by
                cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)),
                sum_sigma']
            rw [hlhs]
            have hmap : ∀ kl ∈ (S' ×ˢ S').filter (fun kl => kl.1 ≠ kl.2), kl.2 - kl.1 ∈ D'.erase 0 := fun kl hkl => by
              rw [mem_filter] at hkl
              exact mem_erase.mpr ⟨by omega, mem_image_of_mem _ hkl.1⟩
            rw [← sum_fiberwise_of_maps_to hmap]
            refine sum_congr rfl fun d hd => ?_
            have hd0 : d ≠ 0 := (mem_erase.mp hd).1
            rw [mul_sum]
            refine sum_nbij Prod.fst
              (fun kl hkl => by
                rw [mem_filter, mem_filter, mem_product] at hkl
                exact mem_filter.mpr ⟨hkl.1.1.1, by rw [show kl.1 + d = kl.2 by omega]; exact hkl.1.1.2⟩)
              (fun a ha b hb h => by
                rw [mem_coe, mem_filter] at ha hb
                exact Prod.ext h (by omega))
              (fun k hk => by
                rw [mem_coe, mem_filter] at hk
                exact ⟨(k, k + d), mem_coe.mpr (mem_filter.mpr
                  ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk.1, hk.2⟩, by omega⟩, by omega⟩), rfl⟩)
              (fun kl hkl => by
                rw [mem_filter] at hkl
                rw [hkl.2, mul_comm, show kl.1 + d = kl.2 by omega])
          rw [hreindex]
          have hshift_xy : ∀ d : ℤ, ∑ k ∈ S'.filter (fun k => k + d ∈ S'), (α k) ^ γ * (β (k + d)) ^ γ ≤ (x * y) ^ γ := by
            intro d
            set T := S'.filter (fun k => k + d ∈ S')
            have hcs := Real.sum_mul_le_sqrt_mul_sqrt T (fun k => (α k) ^ γ) (fun k => (β (k + d)) ^ γ)
            have hA : ∑ k ∈ T, ((α k) ^ γ) ^ 2 ≤ x ^ (2 * γ) := by
              calc ∑ k ∈ T, ((α k) ^ γ) ^ 2
                  = ∑ k ∈ T, (α k) ^ (2 * γ) := sum_congr rfl fun k hk => by
                    rw [← Real.rpow_natCast ((α k) ^ γ), ← Real.rpow_mul (hα_nn k (mem_erase.mp (mem_filter.mp hk).1).2)]; congr 1; ring
                _ ≤ ∑ k ∈ S', (α k) ^ (2 * γ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                    fun k hk _ => Real.rpow_nonneg (hα_nn k (mem_erase.mp hk).2) _
                _ ≤ (∑ k ∈ S', α k) ^ (2 * γ) := sum_rpow_le_rpow_sum _ (fun k hk => hα_nn k (mem_erase.mp hk).2) (by linarith)
                _ = x ^ (2 * γ) := by rw [hx_sum]
            have hB : ∑ k ∈ T, ((β (k + d)) ^ γ) ^ 2 ≤ y ^ (2 * γ) := by
              have hinj : Set.InjOn (· + d) (T : Set ℤ) := fun a _ b _ h => by dsimp at h; omega
              calc ∑ k ∈ T, ((β (k + d)) ^ γ) ^ 2
                  = ∑ k ∈ T, (β (k + d)) ^ (2 * γ) := sum_congr rfl fun k hk => by
                    rw [← Real.rpow_natCast ((β (k + d)) ^ γ), ← Real.rpow_mul (hβ_nn (k + d) (mem_erase.mp (mem_filter.mp hk).2).2)]; congr 1; ring
                _ = ∑ l ∈ T.image (· + d), (β l) ^ (2 * γ) := (sum_image (f := fun l => (β l) ^ (2 * γ)) hinj).symm
                _ ≤ ∑ l ∈ S', (β l) ^ (2 * γ) := sum_le_sum_of_subset_of_nonneg
                    (fun l hl => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hl; exact (mem_filter.mp hk).2)
                    fun l hl _ => Real.rpow_nonneg (hβ_nn l (mem_erase.mp hl).2) _
                _ ≤ (∑ l ∈ S', β l) ^ (2 * γ) := sum_rpow_le_rpow_sum _ (fun l hl => hβ_nn l (mem_erase.mp hl).2) (by linarith)
                _ = y ^ (2 * γ) := by rw [hy_sum]
            calc ∑ k ∈ T, (α k) ^ γ * (β (k + d)) ^ γ
                ≤ Real.sqrt (∑ k ∈ T, ((α k) ^ γ) ^ 2) * Real.sqrt (∑ k ∈ T, ((β (k + d)) ^ γ) ^ 2) := hcs
              _ ≤ Real.sqrt (x ^ (2 * γ)) * Real.sqrt (y ^ (2 * γ)) :=
                  mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              _ = x ^ γ * y ^ γ := by
                  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_nn, ← Real.rpow_mul hy_nn]
                  congr 1 <;> (congr 1; ring)
              _ = (x * y) ^ γ := (Real.mul_rpow hx_nn hy_nn).symm
          calc ∑ d ∈ D'.erase 0, q ^ d.natAbs * ∑ k ∈ S'.filter (fun k => k + d ∈ S'), (α k) ^ γ * (β (k + d)) ^ γ
              ≤ ∑ d ∈ D'.erase 0, q ^ d.natAbs * (x * y) ^ γ :=
                sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hshift_xy d) (by positivity)
            _ = (∑ d ∈ D'.erase 0, q ^ d.natAbs) * (x * y) ^ γ := (sum_mul _ _ _).symm
            _ ≤ (2 * q / (1 - q)) * (x * y) ^ γ :=
                mul_le_mul_of_nonneg_right (sum_geom_nonzero_le D' hq_pos hq_lt1) (by positivity)
        have h3 : 2 * q / (1 - q) ≤ 4 * q := by rw [div_le_iff₀ (by linarith)]; nlinarith
        calc ∑ k ∈ S', ∑ l ∈ S'.erase k, WBGraph.eWeight G.G.μ (G.Ep p k l) / WBGraph.eWeight G.G.μ G.G.E
            ≤ P.M ^ (1 / P.θ) * ((2 * q / (1 - q)) * (x * y) ^ γ) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ P.M ^ (1 / P.θ) * ((4 * q) * (x * y) ^ γ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
          _ = 4 * P.M ^ (1 / P.θ) * (x * y) ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by simp only [q]; ring
      have hsum_pow : x ^ γ + y ^ γ + (x * y) ^ γ ≤ 3 * (x + y) ^ γ := by
        have h1 : x ^ γ ≤ (x + y) ^ γ := Real.rpow_le_rpow hx_nn (by linarith) (by linarith)
        have h2 : y ^ γ ≤ (x + y) ^ γ := Real.rpow_le_rpow hy_nn (by linarith) (by linarith)
        have hxy_le_sum : x * y ≤ x + y := by nlinarith [hxy_lt_half.1, hxy_lt_half.2]
        have h3 : (x * y) ^ γ ≤ (x + y) ^ γ := Real.rpow_le_rpow (by positivity) hxy_le_sum (by linarith)
        linarith
      rw [hO_split]
      have hadd3 : 4 * P.M ^ (1 / P.θ) * y ^ γ * (p : ℝ) ^ (-(1 / P.θ)) +
          4 * P.M ^ (1 / P.θ) * x ^ γ * (p : ℝ) ^ (-(1 / P.θ)) +
          4 * P.M ^ (1 / P.θ) * (x * y) ^ γ * (p : ℝ) ^ (-(1 / P.θ)) =
          4 * P.M ^ (1 / P.θ) * (x ^ γ + y ^ γ + (x * y) ^ γ) * (p : ℝ) ^ (-(1 / P.θ)) := by ring
      calc _ ≤ 4 * P.M ^ (1 / P.θ) * (x ^ γ + y ^ γ + (x * y) ^ γ) * (p : ℝ) ^ (-(1 / P.θ)) := by linarith
        _ ≤ 4 * P.M ^ (1 / P.θ) * (3 * (x + y) ^ γ) * (p : ℝ) ^ (-(1 / P.θ)) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_pow (by positivity)) (by positivity)
        _ = 12 * P.M ^ (1 / P.θ) * (x + y) ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by ring
    -- Step B3: Combine `hsplit_1`, `hD_B`, `hO_B` to conclude `x + y ≤ C₂ / p`
    have hxy_le : x + y ≤ P.C₂ / p := by
      rcases eq_or_lt_of_le (add_nonneg hx_nn hy_nn) with h0 | hpos
      · rw [← h0]; have := P.C₂_ge; positivity
      · have hmain : (δ / 4) * (x + y) ≤ 12 * P.M ^ (1 / P.θ) * (x + y) ^ γ * (p : ℝ) ^ (-(1 / P.θ)) := by linarith
        have hdiv : (x + y) ^ (1 / P.θ) ≤ (48 / δ) * (P.M / p) ^ (1 / P.θ) := by
          have h1 : (x + y) / (x + y) ^ γ = (x + y) ^ (1 / P.θ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (x + y)]
            rw [← Real.rpow_sub hpos]
            congr 1; simp only [γ]; field_simp [hθ_pos.ne']; ring
          have h2 : (x + y) ^ (1 / P.θ) ≤ (48 / δ) * P.M ^ (1 / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) := by
            rw [← h1, div_le_iff₀ (Real.rpow_pos_of_pos hpos γ)]
            have h3 := mul_le_mul_of_nonneg_left hmain (show 0 ≤ 4 / δ by positivity)
            have h4 : (4 / δ) * ((δ / 4) * (x + y)) = x + y := by field_simp [hδ_pos.ne']
            have h5 : (4 / δ) * (12 * P.M ^ (1 / P.θ) * (x + y) ^ γ * (p : ℝ) ^ (-(1 / P.θ))) =
                (48 / δ) * P.M ^ (1 / P.θ) * (p : ℝ) ^ (-(1 / P.θ)) * (x + y) ^ γ := by ring
            linarith
          refine h2.trans_eq ?_
          rw [Real.div_rpow hM_pos.le hp_pos.le, div_eq_mul_inv, Real.rpow_neg hp_pos.le]; ring
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hdiv (by linarith [P.θ_gt_two] : 0 ≤ P.θ)
        rw [← Real.rpow_mul hpos.le, one_div_mul_cancel (by linarith [P.θ_gt_two]), Real.rpow_one,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            one_div_mul_cancel (by linarith [P.θ_gt_two]), Real.rpow_one] at hpow
        have hconst : (48 / δ) ^ P.θ * P.M ≤ P.C₂ := by
          have h48 : 48 / δ ≤ P.C₁ := by
            rw [hδ_eq]; simp only [GCDParams.C₁]
            rw [div_div_eq_mul_div, div_le_div_iff₀ P.τ_pos P.τ_pos]
            nlinarith [P.θ_lt, P.τ_pos]
          have hpow1 : (48 / δ) ^ P.θ ≤ P.C₁ ^ 3 := by
            calc (48 / δ) ^ P.θ ≤ P.C₁ ^ P.θ := Real.rpow_le_rpow (by positivity) h48 (by linarith [P.θ_gt_two])
              _ ≤ P.C₁ ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [P.C₁_ge]) (by linarith [P.θ_lt])
              _ = P.C₁ ^ 3 := Real.rpow_natCast _ 3
          simp only [GCDParams.C₂]
          nlinarith [P.hM, show (0 : ℝ) < P.C₁ ^ 3 by have := P.C₁_ge; positivity]
        calc x + y ≤ (48 / δ) ^ P.θ * (P.M / p) := hpow
          _ = ((48 / δ) ^ P.θ * P.M) / p := by ring
          _ ≤ P.C₂ / p := div_le_div_of_nonneg_right hconst hp_pos.le
    have hx_def : x = 1 - α k₀ := rfl
    have hy_def : y = 1 - β k₀ := rfl
    exact ⟨by linarith, by linarith⟩

/-- Proposition 6.2 (`prop:IterationStep1`): When `R(G) ⊆ {p > C₆}` and `R^♭(G) ≠ ∅`, we can
enlarge `P` inside `P ∪ R(G)` with a maximal exact GCD subgraph gaining `M^U` in quality. -/
theorem iteration_step_1 {P : GCDParams} {G : GCDGraph} (hG : G.NonTrivial)
    (hR_big : ∀ p ∈ G.R, P.C₆ < (p : ℝ)) (hflat : (G.RFlat P).Nonempty) :
    ∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.NonTrivial ∧ G'.IsMaximal P.θ ∧
      G.P ⊂ G'.P ∧ G'.P ⊆ G.P ∪ G.R ∧ G'.R ⊂ G.R ∧
      P.M ^ ((G'.P \ G.P).filter (fun p => G'.f p ≠ G'.g p)).card * G.quality P.θ ≤ G'.quality P.θ := by
  obtain ⟨p, hp_flat⟩ := hflat
  have hpR : p ∈ G.R := (mem_sdiff.mp hp_flat).1
  have hp_not_sharp : p ∉ G.RSharp P := (mem_sdiff.mp hp_flat).2
  have hpp := (mem_R_iff.mp hpR).1
  have hp_notP := (mem_R_iff.mp hpR).2.1
  have hp_C₆ : P.C₆ < (p : ℝ) := hR_big p hpR
  have hp_C₂ : P.C₂ < (p : ℝ) := lt_of_le_of_lt P.C₆_ge_C₂ hp_C₆
  -- Since `p ∈ R^♭(G)`, either (1) some `i ≠ j` has `q(G_{p^i, p^j}) ≥ M * q(G)`, OR
  -- (2) no `k` has `α_k, β_k ≥ 1 - C₂/p`, in which case `main_lemma_large_prime` gives case 1!
  have hex : ∃ G' : GCDGraph, G'.IsExactSubgraph G ∧ G'.NonTrivial ∧ G'.IsMaximal P.θ ∧
      G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧
      (if G'.f p ≠ G'.g p then P.M else 1) * G.quality P.θ ≤ G'.quality P.θ := by
    rcases main_lemma_large_prime (P := P) hG hpR hp_C₂ with hcase1 | ⟨k, hkV, hkW⟩
    · exact hcase1
    · -- Since `p ∉ RSharp P` but `k` exists, there must exist `i ≠ j` with `q(G_{p^i, p^j}) ≥ M * q(G)`!
      have hfail : ¬ (∀ (hp' : p.Prime) (hnot' : p ∉ G.P) (i j : ℤ), i ≠ j →
          (G.restrictP p hp' hnot' i j).quality P.θ < P.M * G.quality P.θ) := fun hall =>
        hp_not_sharp (mem_filter.mpr ⟨hpR, ⟨k, hkV, hkW⟩, hall⟩)
      push Not at hfail
      obtain ⟨_, _, i, j, hij, hq⟩ := hfail
      set H := G.restrictP p hpp hp_notP i j
      obtain ⟨G', hG'_ex, hG'_P, hG'_f, hG'_g, hG'_max, hG'_q⟩ := H.exists_maximal_gcd_subgraph P.θ
      have hf : G'.f p = i := by rw [hG'_f]; exact Function.update_self p i G.f
      have hg : G'.g p = j := by rw [hG'_g]; exact Function.update_self p j G.g
      have hq_tot : (if G'.f p ≠ G'.g p then P.M else 1) * G.quality P.θ ≤ G'.quality P.θ := by
        rw [hf, hg, if_pos hij]; exact hq.trans hG'_q
      have hnt : G'.NonTrivial := nonTrivial_of_quality_pos (by linarith [P.θ_gt_two])
        (lt_of_lt_of_le (mul_pos (by linarith [P.hM]) (quality_pos_of_nonTrivial _ hG)) (hq.trans hG'_q))
      have hex_G : G'.IsExactSubgraph G := by
        refine ⟨hG'_ex.1.trans (G.restrictP_isExactSubgraph p hpp hp_notP i j).1, fun q hq => ?_⟩
        have hqH : q ∈ H.P \ G.P := by rwa [← hG'_P]
        have h1 := (G.restrictP_isExactSubgraph p hpp hp_notP i j).2 q hqH
        rw [hG'_f, hG'_g]
        exact ⟨fun v hv => h1.1 v (hG'_ex.1.1.2.1 hv), fun w hw => h1.2 w (hG'_ex.1.1.2.2.1 hw)⟩
      exact ⟨G', hex_G, hnt, hG'_max, by rw [hG'_P]; rfl,
        (R_subset_of_subgraph hG'_ex.1).trans (G.R_restrictP_subset p hpp hp_notP i j), hq_tot⟩
  obtain ⟨G', hG'_ex, hG'_nt, hG'_max, hG'_P, hG'_R, hG'_q⟩ := hex
  have hsdiff : G'.P \ G.P = {p} := by
    rw [hG'_P]; ext q; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | h; rfl; exact absurd h h2, fun h => ⟨Or.inl h, h ▸ hp_notP⟩⟩
  refine ⟨G', hG'_ex, hG'_nt, hG'_max, ?_, ?_, ?_, ?_⟩
  · rw [hG'_P]; exact ssubset_insert hp_notP
  · rw [hG'_P]; exact insert_subset (mem_union_right _ hpR) subset_union_left
  · exact ssubset_of_subset_of_ne (hG'_R.trans (erase_subset _ _))
      (fun heq => by have := hG'_R (heq ▸ hpR); exact (mem_erase.mp this).1 rfl)
  · rw [hsdiff]
    by_cases hne : G'.f p ≠ G'.g p
    · rw [filter_singleton, if_pos hne, card_singleton, pow_one]
      rwa [if_pos hne] at hG'_q
    · rw [filter_singleton, if_neg hne, card_empty, pow_zero]
      rwa [if_neg hne] at hG'_q

end GCDGraph

end Erdos143
