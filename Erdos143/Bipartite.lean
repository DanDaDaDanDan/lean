import Erdos143.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Weighted Bipartite Graphs & Reduction to Rationals (Sections 5 & 6 of KLL25)

Implements weighted bipartite graphs `WBGraph α`, edge density `δ(G)`, `θ`-weight `μ^(θ)(G)`,
`θ`-maximal subgraphs, Lemmas 5.6–5.9 (`lem:weight increase`, `lem:max->connected`,
`lem:common neighbor 1`, `lem:common neighbor 2`, `lem:SmallSetEdges`), and the reduction
of Proposition 2.10 (`prop:key proposition`) to Proposition 6.2 (`prop:key proposition for rationals`).
-/

namespace Erdos143

open Finset Real

/-- A finite weighted bipartite graph on vertex type `α`. -/
structure WBGraph (α : Type*) [DecidableEq α] where
  μ : α → ℝ
  μ_pos : ∀ x, 0 < μ x
  V : Finset α
  W : Finset α
  E : Finset (α × α)
  E_sub : E ⊆ V ×ˢ W

namespace WBGraph

variable {α : Type*}

/-- Weight of a finite vertex set. -/
def vWeight (μ : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, μ x

/-- Weight of a finite edge set. -/
def eWeight (μ : α → ℝ) (E : Finset (α × α)) : ℝ := ∑ e ∈ E, μ e.1 * μ e.2

lemma vWeight_nonneg {μ : α → ℝ} (hμ : ∀ x, 0 < μ x) (S : Finset α) :
    0 ≤ vWeight μ S := sum_nonneg fun x _ => (hμ x).le

lemma eWeight_nonneg {μ : α → ℝ} (hμ : ∀ x, 0 < μ x) (E : Finset (α × α)) :
    0 ≤ eWeight μ E := sum_nonneg fun e _ => mul_nonneg (hμ e.1).le (hμ e.2).le

lemma vWeight_pos_iff {μ : α → ℝ} (hμ : ∀ x, 0 < μ x) {S : Finset α} :
    0 < vWeight μ S ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [vWeight, hemp] at h
  · intro ⟨x, hx⟩
    exact lt_of_lt_of_le (hμ x) (single_le_sum (fun y _ => (hμ y).le) hx)

lemma eWeight_pos_iff {μ : α → ℝ} (hμ : ∀ x, 0 < μ x) {E : Finset (α × α)} :
    0 < eWeight μ E ↔ E.Nonempty := by
  constructor
  · intro h
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [eWeight, hemp] at h
  · intro ⟨e, he⟩
    exact lt_of_lt_of_le (mul_pos (hμ e.1) (hμ e.2))
      (single_le_sum (fun f _ => mul_nonneg (hμ f.1).le (hμ f.2).le) he)

lemma vWeight_mono {μ : α → ℝ} (hμ : ∀ x, 0 < μ x) {S T : Finset α} (h : S ⊆ T) :
    vWeight μ S ≤ vWeight μ T :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => (hμ x).le

lemma eWeight_mono {μ : α → ℝ} (hμ : ∀ x, 0 < μ x) {E₁ E₂ : Finset (α × α)} (h : E₁ ⊆ E₂) :
    eWeight μ E₁ ≤ eWeight μ E₂ :=
  sum_le_sum_of_subset_of_nonneg h fun e _ _ => mul_nonneg (hμ e.1).le (hμ e.2).le

lemma eWeight_product (μ : α → ℝ) (V W : Finset α) :
    eWeight μ (V ×ˢ W) = vWeight μ V * vWeight μ W := by
  simp only [eWeight, vWeight, sum_product, sum_mul, mul_sum]
  exact sum_comm

variable [DecidableEq α]

/-- Non-triviality: `E` is nonempty (equivalently `eWeight μ E > 0`). -/
def NonTrivial (G : WBGraph α) : Prop := G.E.Nonempty

lemma NonTrivial.eWeight_pos {G : WBGraph α} (hG : G.NonTrivial) :
    0 < eWeight G.μ G.E := (eWeight_pos_iff G.μ_pos).mpr hG

lemma NonTrivial.vWeight_V_pos {G : WBGraph α} (hG : G.NonTrivial) :
    0 < vWeight G.μ G.V := by
  obtain ⟨e, he⟩ := hG
  exact (vWeight_pos_iff G.μ_pos).mpr ⟨e.1, (mem_product.mp (G.E_sub he)).1⟩

lemma NonTrivial.vWeight_W_pos {G : WBGraph α} (hG : G.NonTrivial) :
    0 < vWeight G.μ G.W := by
  obtain ⟨e, he⟩ := hG
  exact (vWeight_pos_iff G.μ_pos).mpr ⟨e.2, (mem_product.mp (G.E_sub he)).2⟩

/-- Edge density `δ(G)`. -/
noncomputable def density (G : WBGraph α) : ℝ :=
  if G.E.Nonempty then eWeight G.μ G.E / (vWeight G.μ G.V * vWeight G.μ G.W) else 0

lemma density_nonneg (G : WBGraph α) : 0 ≤ G.density := by
  simp only [density]
  split_ifs with h
  · exact div_nonneg (eWeight_nonneg G.μ_pos G.E)
      (mul_nonneg (vWeight_nonneg G.μ_pos G.V) (vWeight_nonneg G.μ_pos G.W))
  · rfl

lemma density_pos_iff {G : WBGraph α} : 0 < G.density ↔ G.NonTrivial := by
  simp only [density, NonTrivial]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => div_pos ((eWeight_pos_iff G.μ_pos).mpr h)
      (mul_pos (NonTrivial.vWeight_V_pos h) (NonTrivial.vWeight_W_pos h))⟩
  · simp [h]

lemma density_le_one (G : WBGraph α) : G.density ≤ 1 := by
  simp only [density]
  split_ifs with h
  · rw [div_le_one (mul_pos (NonTrivial.vWeight_V_pos h) (NonTrivial.vWeight_W_pos h)),
        ← eWeight_product]
    exact eWeight_mono G.μ_pos G.E_sub
  · norm_num

/-- `θ`-weight `μ^(θ)(G) = δ(G)^θ * μ(V) * μ(W)`. -/
noncomputable def thetaWeight (θ : ℝ) (G : WBGraph α) : ℝ :=
  G.density ^ θ * (vWeight G.μ G.V * vWeight G.μ G.W)

lemma thetaWeight_nonneg (θ : ℝ) (G : WBGraph α) : 0 ≤ G.thetaWeight θ :=
  mul_nonneg (rpow_nonneg G.density_nonneg θ)
    (mul_nonneg (vWeight_nonneg G.μ_pos G.V) (vWeight_nonneg G.μ_pos G.W))

lemma thetaWeight_eq_zero_of_not_nonTrivial {θ : ℝ} (hθ : 0 < θ) {G : WBGraph α}
    (hG : ¬ G.NonTrivial) : G.thetaWeight θ = 0 := by
  have hd : G.density = 0 := if_neg hG
  simp [thetaWeight, hd, Real.zero_rpow hθ.ne']

lemma thetaWeight_pos_of_nonTrivial (θ : ℝ) {G : WBGraph α} (hG : G.NonTrivial) :
    0 < G.thetaWeight θ :=
  mul_pos (rpow_pos_of_pos (density_pos_iff.mpr hG) θ)
    (mul_pos hG.vWeight_V_pos hG.vWeight_W_pos)

/-- Equation `(5.2)`: `μ^(θ)(G) = μ(E)^θ / (μ(V)^(θ-1) * μ(W)^(θ-1))` for non-trivial `G`. -/
lemma thetaWeight_eq_div (θ : ℝ) {G : WBGraph α} (hG : G.NonTrivial) :
    G.thetaWeight θ =
      (eWeight G.μ G.E) ^ θ / ((vWeight G.μ G.V) ^ (θ - 1) * (vWeight G.μ G.W) ^ (θ - 1)) := by
  have hV := hG.vWeight_V_pos
  have hW := hG.vWeight_W_pos
  have hE := hG.eWeight_pos
  have hd : G.density = eWeight G.μ G.E / (vWeight G.μ G.V * vWeight G.μ G.W) := if_pos hG
  simp only [thetaWeight, hd]
  rw [Real.div_rpow hE.le (mul_pos hV hW).le, Real.mul_rpow hV.le hW.le,
      Real.rpow_sub hV, Real.rpow_sub hW, Real.rpow_one, Real.rpow_one]
  field_simp

/-- Equation `(5.1)`: `μ^(θ')(G) ≤ μ^(θ)(G) ≤ μ(E)` for `θ' ≥ θ ≥ 1`. -/
lemma thetaWeight_anti_theta {θ θ' : ℝ} (hθ : 1 ≤ θ) (hle : θ ≤ θ') (G : WBGraph α) :
    G.thetaWeight θ' ≤ G.thetaWeight θ := by
  by_cases hG : G.NonTrivial
  · simp only [thetaWeight]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos hG.vWeight_V_pos hG.vWeight_W_pos).le
    exact Real.rpow_le_rpow_of_exponent_ge (density_pos_iff.mpr hG) G.density_le_one hle
  · rw [thetaWeight_eq_zero_of_not_nonTrivial (by linarith) hG,
        thetaWeight_eq_zero_of_not_nonTrivial (by linarith) hG]

lemma thetaWeight_le_eWeight {θ : ℝ} (hθ : 1 ≤ θ) (G : WBGraph α) :
    G.thetaWeight θ ≤ eWeight G.μ G.E := by
  by_cases hG : G.NonTrivial
  · calc G.thetaWeight θ ≤ G.thetaWeight 1 := thetaWeight_anti_theta le_rfl hθ G
      _ = eWeight G.μ G.E := by
          rw [thetaWeight_eq_div 1 hG]; simp
  · rw [thetaWeight_eq_zero_of_not_nonTrivial (by linarith) hG]
    exact eWeight_nonneg G.μ_pos G.E

/-- Subgraph relation (`dfn:subgraph`). -/
def IsSubgraph (G' G : WBGraph α) : Prop :=
  G'.μ = G.μ ∧ G'.V ⊆ G.V ∧ G'.W ⊆ G.W ∧ G'.E ⊆ G.E

lemma IsSubgraph.refl (G : WBGraph α) : G.IsSubgraph G :=
  ⟨rfl, Subset.rfl, Subset.rfl, Subset.rfl⟩

lemma IsSubgraph.trans {G₁ G₂ G₃ : WBGraph α} (h1 : G₁.IsSubgraph G₂) (h2 : G₂.IsSubgraph G₃) :
    G₁.IsSubgraph G₃ :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- Induced edges `E(V', W')`. -/
def inducedEdges (G : WBGraph α) (V' W' : Finset α) : Finset (α × α) :=
  G.E ∩ (V' ×ˢ W')

/-- Induced subgraph on `(V', W')`. -/
def induce (G : WBGraph α) (V' W' : Finset α) : WBGraph α where
  μ := G.μ
  μ_pos := G.μ_pos
  V := V'
  W := W'
  E := G.inducedEdges V' W'
  E_sub := inter_subset_right

lemma induce_isSubgraph {G : WBGraph α} {V' W' : Finset α} (hV : V' ⊆ G.V) (hW : W' ⊆ G.W) :
    (G.induce V' W').IsSubgraph G :=
  ⟨rfl, hV, hW, inter_subset_left⟩

/-- `θ`-maximal graph (`maximal graph`). -/
def IsMaximal (θ : ℝ) (G : WBGraph α) : Prop :=
  ∀ G' : WBGraph α, G'.IsSubgraph G → G'.thetaWeight θ ≤ G.thetaWeight θ

/-- Every weighted bipartite graph has a `θ`-maximal subgraph (since `V, W, E` are finite!). -/
theorem exists_maximal_subgraph (θ : ℝ) (G : WBGraph α) :
    ∃ G' : WBGraph α, G'.IsSubgraph G ∧ G'.IsMaximal θ ∧
      G.thetaWeight θ ≤ G'.thetaWeight θ := by
  let S : Finset (Finset α × Finset α × Finset (α × α)) :=
    (G.V.powerset ×ˢ (G.W.powerset ×ˢ G.E.powerset)).filter
      (fun t => t.2.2 ⊆ t.1 ×ˢ t.2.1)
  have hS_ne : S.Nonempty := ⟨(G.V, G.W, G.E), by
    simp only [S, mem_filter, mem_product, mem_powerset]
    exact ⟨⟨Subset.rfl, Subset.rfl, Subset.rfl⟩, G.E_sub⟩⟩
  let toG : Finset α × Finset α × Finset (α × α) → WBGraph α := fun t =>
    if h : t.2.2 ⊆ t.1 ×ˢ t.2.1 then
      { μ := G.μ, μ_pos := G.μ_pos, V := t.1, W := t.2.1, E := t.2.2, E_sub := h }
    else G
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := S.exists_max_image (fun t => (toG t).thetaWeight θ) hS_ne
  have ht₀_sub : t₀.2.2 ⊆ t₀.1 ×ˢ t₀.2.1 := (mem_filter.mp ht₀_mem).2
  have ht₀_p : t₀.1 ⊆ G.V ∧ t₀.2.1 ⊆ G.W ∧ t₀.2.2 ⊆ G.E := by
    have := (mem_filter.mp ht₀_mem).1
    simp only [mem_product, mem_powerset] at this
    exact this
  refine ⟨toG t₀, ?_, ?_, ?_⟩
  · simp only [toG, dif_pos ht₀_sub, IsSubgraph]
    exact ⟨trivial, ht₀_p.1, ht₀_p.2.1, ht₀_p.2.2⟩
  · intro H hH
    have hH_mem : (H.V, H.W, H.E) ∈ S := by
      simp only [S, mem_filter, mem_product, mem_powerset]
      have hH_subG : H.IsSubgraph G := hH.trans (by
        simp only [toG, dif_pos ht₀_sub, IsSubgraph]
        exact ⟨trivial, ht₀_p.1, ht₀_p.2.1, ht₀_p.2.2⟩)
      exact ⟨⟨hH_subG.2.1, hH_subG.2.2.1, hH_subG.2.2.2⟩, H.E_sub⟩
    have hle := ht₀_max (H.V, H.W, H.E) hH_mem
    have hHeq : (toG (H.V, H.W, H.E)).thetaWeight θ = H.thetaWeight θ := by
      have hμeq : H.μ = G.μ := hH.1.trans (by simp [toG, dif_pos ht₀_sub])
      simp only [toG, dif_pos H.E_sub, thetaWeight, density, vWeight, eWeight, hμeq]
    rwa [hHeq] at hle
  · have hG_mem : (G.V, G.W, G.E) ∈ S := by
      simp only [S, mem_filter, mem_product, mem_powerset]
      exact ⟨⟨Subset.rfl, Subset.rfl, Subset.rfl⟩, G.E_sub⟩
    have hle := ht₀_max (G.V, G.W, G.E) hG_mem
    have hGeq : (toG (G.V, G.W, G.E)).thetaWeight θ = G.thetaWeight θ := by
      simp only [toG, dif_pos G.E_sub]
    rwa [hGeq] at hle

/-- Lemma 5.6: Weight increase at `θ` implies density increase and weight increase for all `θ' ≥ θ`. -/
lemma weight_increase_mono {θ θ' : ℝ} (hθ : 1 ≤ θ) (hle : θ ≤ θ')
    {G G' : WBGraph α} (hG : G.NonTrivial) (hsub : G'.IsSubgraph G)
    (hinc : G.thetaWeight θ < G'.thetaWeight θ) :
    G.density < G'.density ∧
      G'.thetaWeight θ / G.thetaWeight θ ≤ G'.thetaWeight θ' / G.thetaWeight θ' := by
  have hG'_pos : 0 < G'.thetaWeight θ := lt_trans (thetaWeight_pos_of_nonTrivial θ hG) hinc
  have hG' : G'.NonTrivial := by
    by_contra h
    have := thetaWeight_eq_zero_of_not_nonTrivial (by linarith : 0 < θ) h
    linarith
  have hVle : vWeight G'.μ G'.V ≤ vWeight G.μ G.V := by
    rw [hsub.1]; exact vWeight_mono G.μ_pos hsub.2.1
  have hWle : vWeight G'.μ G'.W ≤ vWeight G.μ G.W := by
    rw [hsub.1]; exact vWeight_mono G.μ_pos hsub.2.2.1
  have hVW_pos : 0 < vWeight G.μ G.V * vWeight G.μ G.W :=
    mul_pos hG.vWeight_V_pos hG.vWeight_W_pos
  have hd_lt : G.density < G'.density := by
    have h1 : G'.thetaWeight θ ≤ G'.density ^ θ * (vWeight G.μ G.V * vWeight G.μ G.W) := by
      simp only [thetaWeight]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hVle hWle (vWeight_nonneg G'.μ_pos G'.W) (vWeight_nonneg G.μ_pos G.V))
        (rpow_nonneg G'.density_nonneg θ)
    have h2 : G.density ^ θ < G'.density ^ θ := by
      have : G.density ^ θ * (vWeight G.μ G.V * vWeight G.μ G.W) <
          G'.density ^ θ * (vWeight G.μ G.V * vWeight G.μ G.W) := lt_of_lt_of_le hinc h1
      exact lt_of_mul_lt_mul_right this hVW_pos.le
    by_contra hge
    push Not at hge
    have := Real.rpow_le_rpow G'.density_nonneg hge (by linarith : 0 ≤ θ)
    linarith
  refine ⟨hd_lt, ?_⟩
  have hdG_pos : 0 < G.density := density_pos_iff.mpr hG
  have hdG'_pos : 0 < G'.density := density_pos_iff.mpr hG'
  have hratio : G'.thetaWeight θ' / G.thetaWeight θ' =
      (G'.thetaWeight θ / G.thetaWeight θ) * (G'.density / G.density) ^ (θ' - θ) := by
    simp only [thetaWeight]
    rw [Real.div_rpow hdG'_pos.le hdG_pos.le, Real.rpow_sub hdG'_pos, Real.rpow_sub hdG_pos]
    field_simp
  rw [hratio]
  have hpow_ge : 1 ≤ (G'.density / G.density) ^ (θ' - θ) :=
    Real.one_le_rpow ((one_le_div hdG_pos).mpr hd_lt.le) (sub_nonneg.mpr hle)
  exact le_mul_of_one_le_right
    (div_nonneg (thetaWeight_nonneg θ G') (thetaWeight_pos_of_nonTrivial θ hG).le) hpow_ge

/-- Neighborhood sets `Γ_G(v)` and `Γ_G(w)` (`dfn:neighborhood sets`). -/
def nbrL (G : WBGraph α) (v : α) : Finset α :=
  G.W.filter (fun w => (v, w) ∈ G.E)

def nbrR (G : WBGraph α) (w : α) : Finset α :=
  G.V.filter (fun v => (v, w) ∈ G.E)

lemma eWeight_eq_sum_nbrL (G : WBGraph α) :
    eWeight G.μ G.E = ∑ v ∈ G.V, G.μ v * vWeight G.μ (G.nbrL v) := by
  simp only [eWeight, vWeight, nbrL, mul_sum]
  rw [sum_sigma']
  refine sum_nbij (fun e => ⟨e.1, e.2⟩) (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun s hs => ?_) (fun _ _ => rfl)
  · simp only [mem_sigma, mem_filter]
    have hp := mem_product.mp (G.E_sub he)
    exact ⟨hp.1, hp.2, he⟩
  · cases e₁; cases e₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2
  · simp only [mem_coe, mem_sigma, mem_filter] at hs
    exact ⟨(s.1, s.2), mem_coe.mpr hs.2.2, rfl⟩

lemma eWeight_eq_sum_nbrR (G : WBGraph α) :
    eWeight G.μ G.E = ∑ w ∈ G.W, G.μ w * vWeight G.μ (G.nbrR w) := by
  simp only [eWeight, vWeight, nbrR, mul_sum]
  rw [sum_sigma']
  refine sum_nbij (fun e => ⟨e.2, e.1⟩) (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun s hs => ?_) (fun _ _ => mul_comm _ _)
  · simp only [mem_sigma, mem_filter]
    have hp := mem_product.mp (G.E_sub he)
    exact ⟨hp.2, hp.1, he⟩
  · cases e₁; cases e₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.2 h.1
  · simp only [mem_coe, mem_sigma, mem_filter] at hs
    exact ⟨(s.2, s.1), mem_coe.mpr hs.2.2, rfl⟩

/-- `η`-connectivity (`dfn:neighborhood sets`). -/
def IsConnected (η : ℝ) (G : WBGraph α) : Prop :=
  (∀ v ∈ G.V, η * vWeight G.μ G.W ≤ vWeight G.μ (G.nbrL v)) ∧
  (∀ w ∈ G.W, η * vWeight G.μ G.V ≤ vWeight G.μ (G.nbrR w))

/-- Strict Bernoulli inequality `1 - r * x < (1 - x)^r` for `0 < x < 1`, `1 < r`. -/
lemma one_sub_mul_lt_rpow {x r : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hr : 1 < r) :
    1 - r * x < (1 - x) ^ r := by
  by_cases hrx : 1 - r * x ≤ 0
  · exact lt_of_le_of_lt hrx (rpow_pos_of_pos (by linarith) r)
  · push Not at hrx
    have hw1 : 0 < 1 / r := by positivity
    have hw2 : 0 < 1 - 1 / r := by
      have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hsum : 1 / r + (1 - 1 / r) = 1 := by ring
    set a := 1 - r * x
    set b := 1 - x
    have ha_pos : 0 < a := hrx
    have hb_pos : 0 < b := by linarith
    have hab_lt : a < b := by simp only [a, b]; nlinarith
    have hb_lt1 : b < 1 := by simp only [b]; linarith
    have hlog1 : Real.log (a / b) < a / b - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos ha_pos hb_pos) (ne_of_lt ((div_lt_one hb_pos).mpr hab_lt))
    have hlog2 : Real.log (1 / b) < 1 / b - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos one_pos hb_pos) (ne_of_gt ((one_lt_div hb_pos).mpr hb_lt1))
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog1
    rw [Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub] at hlog2
    have hcomb : (1 / r) * (Real.log a - Real.log b) + (1 - 1 / r) * (-Real.log b) <
        (1 / r) * (a / b - 1) + (1 - 1 / r) * (1 / b - 1) :=
      add_lt_add (mul_lt_mul_of_pos_left hlog1 hw1) (mul_lt_mul_of_pos_left hlog2 hw2)
    have hrhs : (1 / r) * (a / b - 1) + (1 - 1 / r) * (1 / b - 1) = 0 := by
      have hr0 : r ≠ 0 := by linarith
      have hb0 : b ≠ 0 := hb_pos.ne'
      simp only [a, b] at hr0 hb0 ⊢
      field_simp; ring
    have hlhs : (1 / r) * (Real.log a - Real.log b) + (1 - 1 / r) * (-Real.log b) =
        (1 / r) * Real.log a - Real.log b := by ring
    rw [hlhs, hrhs] at hcomb
    have hlog_lt : Real.log a < Real.log (b ^ r) := by
      rw [Real.log_rpow hb_pos]
      have hmul := mul_lt_mul_of_pos_left hcomb (by linarith : 0 < r)
      rw [mul_zero, mul_sub, ← mul_assoc, mul_one_div_cancel (by linarith : r ≠ 0), one_mul] at hmul
      linarith
    exact (Real.log_lt_log_iff ha_pos (rpow_pos_of_pos hb_pos r)).mp hlog_lt

/-- Lemma 5.7 (`lem:max->connected`): A `θ`-maximal non-trivial graph (`θ > 1`) is
`((θ - 1)/θ * δ)`-connected. -/
lemma IsMaximal.connected {θ : ℝ} (hθ : 1 < θ) {G : WBGraph α}
    (hG : G.NonTrivial) (hmax : G.IsMaximal θ) :
    G.IsConnected ((θ - 1) / θ * G.density) := by
  have hd_pos : 0 < G.density := density_pos_iff.mpr hG
  have hV_pos : 0 < vWeight G.μ G.V := hG.vWeight_V_pos
  have hW_pos : 0 < vWeight G.μ G.W := hG.vWeight_W_pos
  have hE_pos : 0 < eWeight G.μ G.E := hG.eWeight_pos
  have hE_eq : eWeight G.μ G.E = G.density * (vWeight G.μ G.V * vWeight G.μ G.W) := by
    rw [density, if_pos (show G.E.Nonempty from hG)]; field_simp
  constructor
  · intro v hv
    by_contra hlt
    push Not at hlt
    set V' := G.V.erase v
    set G' := G.induce V' G.W
    have hsub : G'.IsSubgraph G := induce_isSubgraph (erase_subset v G.V) Subset.rfl
    have hE_split : eWeight G.μ G.E = eWeight G.μ G'.E + G.μ v * vWeight G.μ (G.nbrL v) := by
      have hdisj : Disjoint G'.E (G.E.filter (fun e => e.1 = v)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [G', induce, inducedEdges, mem_inter, mem_product, V', mem_erase] at he1
        rw [mem_filter] at he2
        exact he1.2.1.1 he2.2
      have hunion : G.E = G'.E ∪ G.E.filter (fun e => e.1 = v) := by
        ext e; simp only [G', induce, inducedEdges, mem_union, mem_inter, mem_product, V', mem_erase, mem_filter]
        constructor
        · intro he
          by_cases h1 : e.1 = v
          · exact Or.inr ⟨he, h1⟩
          · exact Or.inl ⟨he, ⟨h1, (mem_product.mp (G.E_sub he)).1⟩, (mem_product.mp (G.E_sub he)).2⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hfilt : eWeight G.μ (G.E.filter (fun e => e.1 = v)) = G.μ v * vWeight G.μ (G.nbrL v) := by
        simp only [eWeight, vWeight, nbrL, mul_sum]
        refine sum_nbij Prod.snd (fun e he => ?_) (fun e₁ h₁ e₂ h₂ h => ?_) (fun w hw => ?_) (fun e he => ?_)
        · rw [mem_filter] at he ⊢
          exact ⟨(mem_product.mp (G.E_sub he.1)).2, by rw [← he.2]; exact he.1⟩
        · rw [mem_coe, mem_filter] at h₁ h₂; exact Prod.ext (h₁.2.trans h₂.2.symm) h
        · rw [mem_coe, mem_filter] at hw; exact ⟨(v, w), mem_coe.mpr (mem_filter.mpr ⟨hw.2, rfl⟩), rfl⟩
        · rw [mem_filter] at he; rw [he.2]
      conv_lhs => rw [hunion, eWeight, sum_union hdisj]
      rw [← hfilt]; rfl
    have hV_split : vWeight G.μ G.V = vWeight G.μ V' + G.μ v := by
      simp only [vWeight, V']; rw [sum_erase_add _ _ hv]
    have hμv_pos : 0 < G.μ v := G.μ_pos v
    have hE'_gt : eWeight G.μ G.E * (1 - ((θ - 1) / θ) * (G.μ v / vWeight G.μ G.V)) < eWeight G.μ G'.E := by
      have h1 : G.μ v * vWeight G.μ (G.nbrL v) < G.μ v * ((θ - 1) / θ * G.density * vWeight G.μ G.W) :=
        mul_lt_mul_of_pos_left hlt hμv_pos
      have h2 : G.μ v * ((θ - 1) / θ * G.density * vWeight G.μ G.W) =
          eWeight G.μ G.E * (((θ - 1) / θ) * (G.μ v / vWeight G.μ G.V)) := by
        rw [hE_eq]; field_simp
      linarith
    have hle1 : G.μ v / vWeight G.μ G.V ≤ 1 :=
      (div_le_one hV_pos).mpr (single_le_sum (fun x _ => (G.μ_pos x).le) hv)
    have hle2 : (θ - 1) / θ < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hpos1 : 0 < G.μ v / vWeight G.μ G.V := div_pos hμv_pos hV_pos
    have hpos2 : 0 < (θ - 1) / θ := div_pos (by linarith) (by linarith)
    have hx_lt1 : ((θ - 1) / θ) * (G.μ v / vWeight G.μ G.V) < 1 := by nlinarith
    have hE'_pos : 0 < eWeight G.μ G'.E := lt_trans (mul_pos hE_pos (by linarith)) hE'_gt
    have hG' : G'.NonTrivial := (eWeight_pos_iff G.μ_pos).mp hE'_pos
    have hV'_pos : 0 < vWeight G.μ V' := hG'.vWeight_V_pos
    have hratio_E : 1 - ((θ - 1) / θ) * (G.μ v / vWeight G.μ G.V) < eWeight G.μ G'.E / eWeight G.μ G.E := by
      rwa [lt_div_iff₀ hE_pos, mul_comm]
    have hbern := one_sub_mul_lt_rpow (mul_pos hpos2 hpos1) hx_lt1
      (show 1 < θ / (θ - 1) by rw [one_lt_div (by linarith)]; linarith)
    have hsimp : 1 - θ / (θ - 1) * ((θ - 1) / θ * (G.μ v / vWeight G.μ G.V)) =
        vWeight G.μ V' / vWeight G.μ G.V := by
      have hθ1 : θ - 1 ≠ 0 := by linarith
      have hθ0 : θ ≠ 0 := by linarith
      field_simp; linarith
    rw [hsimp] at hbern
    have hpow_gt : vWeight G.μ V' / vWeight G.μ G.V <
        (eWeight G.μ G'.E / eWeight G.μ G.E) ^ (θ / (θ - 1)) :=
      hbern.trans (Real.rpow_lt_rpow (by linarith) hratio_E (div_pos (by linarith) (by linarith)))
    have hpow_gt2 : (vWeight G.μ V' / vWeight G.μ G.V) ^ (θ - 1) <
        (eWeight G.μ G'.E / eWeight G.μ G.E) ^ θ := by
      have := Real.rpow_lt_rpow (div_nonneg hV'_pos.le hV_pos.le) hpow_gt (by linarith : 0 < θ - 1)
      rw [← Real.rpow_mul (div_nonneg hE'_pos.le hE_pos.le),
          div_mul_cancel₀ _ (by linarith : θ - 1 ≠ 0)] at this
      exact this
    have htw_gt : G.thetaWeight θ < G'.thetaWeight θ := by
      rw [thetaWeight_eq_div θ hG, thetaWeight_eq_div θ hG']
      simp only [G', induce]
      rw [Real.div_rpow hV'_pos.le hV_pos.le, Real.div_rpow hE'_pos.le hE_pos.le] at hpow_gt2
      have hden1 : 0 < vWeight G.μ V' ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1) :=
        mul_pos (rpow_pos_of_pos hV'_pos _) (rpow_pos_of_pos hW_pos _)
      have hden2 : 0 < vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1) :=
        mul_pos (rpow_pos_of_pos hV_pos _) (rpow_pos_of_pos hW_pos _)
      rw [div_lt_div_iff₀ hden2 hden1]
      rw [div_lt_div_iff₀ (rpow_pos_of_pos hV_pos _) (rpow_pos_of_pos hE_pos _)] at hpow_gt2
      have hWpow : 0 < vWeight G.μ G.W ^ (θ - 1) := rpow_pos_of_pos hW_pos _
      have hmul := mul_lt_mul_of_pos_right hpow_gt2 hWpow
      change vWeight G.μ V' ^ (θ - 1) * eWeight G.μ G.E ^ θ * vWeight G.μ G.W ^ (θ - 1) <
        eWeight G.μ (G.inducedEdges V' G.W) ^ θ * vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1) at hmul
      linarith
    linarith [hmax G' hsub]
  · intro w hw
    by_contra hlt
    push Not at hlt
    set W' := G.W.erase w
    set G' := G.induce G.V W'
    have hsub : G'.IsSubgraph G := induce_isSubgraph Subset.rfl (erase_subset w G.W)
    have hE_split : eWeight G.μ G.E = eWeight G.μ G'.E + G.μ w * vWeight G.μ (G.nbrR w) := by
      have hdisj : Disjoint G'.E (G.E.filter (fun e => e.2 = w)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [G', induce, inducedEdges, mem_inter, mem_product, W', mem_erase] at he1
        rw [mem_filter] at he2
        exact he1.2.2.1 he2.2
      have hunion : G.E = G'.E ∪ G.E.filter (fun e => e.2 = w) := by
        ext e; simp only [G', induce, inducedEdges, mem_union, mem_inter, mem_product, W', mem_erase, mem_filter]
        constructor
        · intro he
          by_cases h2 : e.2 = w
          · exact Or.inr ⟨he, h2⟩
          · exact Or.inl ⟨he, (mem_product.mp (G.E_sub he)).1, h2, (mem_product.mp (G.E_sub he)).2⟩
        · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      have hfilt : eWeight G.μ (G.E.filter (fun e => e.2 = w)) = G.μ w * vWeight G.μ (G.nbrR w) := by
        simp only [eWeight, vWeight, nbrR, mul_sum]
        refine sum_nbij Prod.fst (fun e he => ?_) (fun e₁ h₁ e₂ h₂ h => ?_) (fun v hv => ?_) (fun e he => ?_)
        · rw [mem_filter] at he ⊢
          exact ⟨(mem_product.mp (G.E_sub he.1)).1, by rw [← he.2]; exact he.1⟩
        · rw [mem_coe, mem_filter] at h₁ h₂; exact Prod.ext h (h₁.2.trans h₂.2.symm)
        · rw [mem_coe, mem_filter] at hv; exact ⟨(v, w), mem_coe.mpr (mem_filter.mpr ⟨hv.2, rfl⟩), rfl⟩
        · rw [mem_filter] at he; rw [he.2, mul_comm]
      conv_lhs => rw [hunion, eWeight, sum_union hdisj]
      rw [← hfilt]; rfl
    have hW_split : vWeight G.μ G.W = vWeight G.μ W' + G.μ w := by
      simp only [vWeight, W']; rw [sum_erase_add _ _ hw]
    have hμw_pos : 0 < G.μ w := G.μ_pos w
    have hE'_gt : eWeight G.μ G.E * (1 - ((θ - 1) / θ) * (G.μ w / vWeight G.μ G.W)) < eWeight G.μ G'.E := by
      have h1 : G.μ w * vWeight G.μ (G.nbrR w) < G.μ w * ((θ - 1) / θ * G.density * vWeight G.μ G.V) :=
        mul_lt_mul_of_pos_left hlt hμw_pos
      have h2 : G.μ w * ((θ - 1) / θ * G.density * vWeight G.μ G.V) =
          eWeight G.μ G.E * (((θ - 1) / θ) * (G.μ w / vWeight G.μ G.W)) := by
        rw [hE_eq]; field_simp
      linarith
    have hle1 : G.μ w / vWeight G.μ G.W ≤ 1 :=
      (div_le_one hW_pos).mpr (single_le_sum (fun x _ => (G.μ_pos x).le) hw)
    have hle2 : (θ - 1) / θ < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hpos1 : 0 < G.μ w / vWeight G.μ G.W := div_pos hμw_pos hW_pos
    have hpos2 : 0 < (θ - 1) / θ := div_pos (by linarith) (by linarith)
    have hx_lt1 : ((θ - 1) / θ) * (G.μ w / vWeight G.μ G.W) < 1 := by nlinarith
    have hE'_pos : 0 < eWeight G.μ G'.E := lt_trans (mul_pos hE_pos (by linarith)) hE'_gt
    have hG' : G'.NonTrivial := (eWeight_pos_iff G.μ_pos).mp hE'_pos
    have hW'_pos : 0 < vWeight G.μ W' := hG'.vWeight_W_pos
    have hratio_E : 1 - ((θ - 1) / θ) * (G.μ w / vWeight G.μ G.W) < eWeight G.μ G'.E / eWeight G.μ G.E := by
      rwa [lt_div_iff₀ hE_pos, mul_comm]
    have hbern := one_sub_mul_lt_rpow (mul_pos hpos2 hpos1) hx_lt1
      (show 1 < θ / (θ - 1) by rw [one_lt_div (by linarith)]; linarith)
    have hsimp : 1 - θ / (θ - 1) * ((θ - 1) / θ * (G.μ w / vWeight G.μ G.W)) =
        vWeight G.μ W' / vWeight G.μ G.W := by
      have hθ1 : θ - 1 ≠ 0 := by linarith
      have hθ0 : θ ≠ 0 := by linarith
      field_simp; linarith
    rw [hsimp] at hbern
    have hpow_gt2 : (vWeight G.μ W' / vWeight G.μ G.W) ^ (θ - 1) <
        (eWeight G.μ G'.E / eWeight G.μ G.E) ^ θ := by
      have hpow_gt := hbern.trans (Real.rpow_lt_rpow (by linarith) hratio_E (div_pos (by linarith) (by linarith)))
      have := Real.rpow_lt_rpow (div_nonneg hW'_pos.le hW_pos.le) hpow_gt (by linarith : 0 < θ - 1)
      rw [← Real.rpow_mul (div_nonneg hE'_pos.le hE_pos.le),
          div_mul_cancel₀ _ (by linarith : θ - 1 ≠ 0)] at this
      exact this
    have htw_gt : G.thetaWeight θ < G'.thetaWeight θ := by
      rw [thetaWeight_eq_div θ hG, thetaWeight_eq_div θ hG']
      simp only [G', induce]
      rw [Real.div_rpow hW'_pos.le hW_pos.le, Real.div_rpow hE'_pos.le hE_pos.le] at hpow_gt2
      have hden1 : 0 < vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ W' ^ (θ - 1) :=
        mul_pos (rpow_pos_of_pos hV_pos _) (rpow_pos_of_pos hW'_pos _)
      have hden2 : 0 < vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1) :=
        mul_pos (rpow_pos_of_pos hV_pos _) (rpow_pos_of_pos hW_pos _)
      rw [div_lt_div_iff₀ hden2 hden1]
      rw [div_lt_div_iff₀ (rpow_pos_of_pos hW_pos _) (rpow_pos_of_pos hE_pos _)] at hpow_gt2
      have hVpow : 0 < vWeight G.μ G.V ^ (θ - 1) := rpow_pos_of_pos hV_pos _
      have hmul := mul_lt_mul_of_pos_right hpow_gt2 hVpow
      change vWeight G.μ W' ^ (θ - 1) * eWeight G.μ G.E ^ θ * vWeight G.μ G.V ^ (θ - 1) <
        eWeight G.μ (G.inducedEdges G.V W') ^ θ * vWeight G.μ G.W ^ (θ - 1) * vWeight G.μ G.V ^ (θ - 1) at hmul
      linarith
    linarith [hmax G' hsub]

/-- Lemma 5.8 (`lem:common neighbor 1`): Subgraph where all left vertices are adjacent to `w₀`
and every right vertex has a left neighbor, losing at most `(1 - 1/θ)^(-θ)` in weight. -/
lemma exists_common_neighbor_right {θ : ℝ} (hθ : 2 < θ) {G : WBGraph α}
    (hG : G.NonTrivial) (hmax : G.IsMaximal θ) {w₀ : α} (hw₀ : w₀ ∈ G.W) :
    ∃ G' : WBGraph α, G'.IsSubgraph G ∧ G'.NonTrivial ∧
      (∀ v ∈ G'.V, (v, w₀) ∈ G.E) ∧
      (∀ w ∈ G'.W, ∃ v ∈ G'.V, (v, w) ∈ G'.E) ∧
      G.thetaWeight θ ≤ (1 - 1 / θ) ^ (-θ) * G'.thetaWeight (θ - 1) := by
  have hconn := hmax.connected (by linarith) hG
  have hd_pos : 0 < G.density := density_pos_iff.mpr hG
  have h1θ_pos : 0 < 1 - 1 / θ := by
    have : 1 / θ < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h1θ_eq : (θ - 1) / θ = 1 - 1 / θ := by field_simp
  set V₁ := G.nbrR w₀
  set G₁ := G.induce V₁ G.W
  have hV₁_sub : V₁ ⊆ G.V := filter_subset _ _
  have hV₁_w : (1 - 1 / θ) * G.density * vWeight G.μ G.V ≤ vWeight G.μ V₁ := by
    rw [← h1θ_eq]; exact hconn.2 w₀ hw₀
  have hV₁_pos : 0 < vWeight G.μ V₁ := lt_of_lt_of_le (mul_pos (mul_pos h1θ_pos hd_pos) hG.vWeight_V_pos) hV₁_w
  have hE₁_ge : (1 - 1 / θ) * G.density * (vWeight G.μ V₁ * vWeight G.μ G.W) ≤ eWeight G.μ G₁.E := by
    have hE₁_eq : eWeight G₁.μ G₁.E = ∑ v ∈ V₁, G.μ v * vWeight G.μ (G.nbrL v) := by
      rw [eWeight_eq_sum_nbrL G₁]
      refine sum_congr rfl fun v hv => ?_
      congr 1; congr 1
      ext w; simp only [G₁, induce, inducedEdges, nbrL, mem_filter, mem_inter, mem_product]
      exact ⟨fun ⟨hw, he, _⟩ => ⟨hw, he⟩, fun ⟨hw, he⟩ => ⟨hw, he, hv, hw⟩⟩
    change eWeight G.μ G₁.E = _ at hE₁_eq
    rw [hE₁_eq]
    calc (1 - 1 / θ) * G.density * (vWeight G.μ V₁ * vWeight G.μ G.W)
        = ∑ v ∈ V₁, G.μ v * ((1 - 1 / θ) * G.density * vWeight G.μ G.W) := by
          conv_lhs => rw [vWeight, sum_mul, mul_sum]
          refine sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ V₁, G.μ v * vWeight G.μ (G.nbrL v) := by
          refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (G.μ_pos v).le
          rw [← h1θ_eq]; exact hconn.1 v (hV₁_sub hv)
  have hG₁ : G₁.NonTrivial :=
    (eWeight_pos_iff G.μ_pos).mp (lt_of_lt_of_le
      (mul_pos (mul_pos h1θ_pos hd_pos) (mul_pos hV₁_pos hG.vWeight_W_pos)) hE₁_ge)
  have hd₁_ge : (1 - 1 / θ) * G.density ≤ G₁.density := by
    conv_rhs => rw [density, if_pos (show G₁.E.Nonempty from hG₁)]
    change (1 - 1 / θ) * G.density ≤ eWeight G.μ G₁.E / (vWeight G.μ V₁ * vWeight G.μ G.W)
    rwa [le_div_iff₀ (mul_pos hV₁_pos hG.vWeight_W_pos)]
  have hG₁_tw : G.thetaWeight θ ≤ (1 - 1 / θ) ^ (-θ) * G₁.thetaWeight (θ - 1) := by
    simp only [thetaWeight]
    have hW_nn : 0 ≤ vWeight G.μ G.W := vWeight_nonneg G.μ_pos G.W
    have hV₁_nn : 0 ≤ vWeight G.μ V₁ := vWeight_nonneg G.μ_pos V₁
    have hV_le : vWeight G.μ G.V ≤ (1 - 1 / θ)⁻¹ * G.density⁻¹ * vWeight G.μ V₁ := by
      have : ((1 - 1 / θ) * G.density) * vWeight G.μ G.V ≤ vWeight G.μ V₁ := by linarith
      have := (le_div_iff₀' (mul_pos h1θ_pos hd_pos)).mpr this
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
    have hd_pow : G.density ^ (θ - 1) ≤ (1 - 1 / θ) ^ (-(θ - 1)) * G₁.density ^ (θ - 1) := by
      have h1 := Real.rpow_le_rpow (mul_pos h1θ_pos hd_pos).le hd₁_ge (by linarith : 0 ≤ θ - 1)
      rw [Real.mul_rpow h1θ_pos.le hd_pos.le] at h1
      rw [Real.rpow_neg h1θ_pos.le, inv_mul_eq_div, le_div_iff₀' (rpow_pos_of_pos h1θ_pos _)]
      exact h1
    have h1 : G.density ^ θ * (vWeight G.μ G.V * vWeight G.μ G.W) ≤
        G.density ^ θ * (((1 - 1 / θ)⁻¹ * G.density⁻¹ * vWeight G.μ V₁) * vWeight G.μ G.W) := by
      gcongr
    have h2 : G.density ^ θ * (((1 - 1 / θ)⁻¹ * G.density⁻¹ * vWeight G.μ V₁) * vWeight G.μ G.W) =
        (1 - 1 / θ)⁻¹ * G.density ^ (θ - 1) * (vWeight G.μ V₁ * vWeight G.μ G.W) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one]; field_simp
    have h3 : (1 - 1 / θ)⁻¹ * G.density ^ (θ - 1) * (vWeight G.μ V₁ * vWeight G.μ G.W) ≤
        (1 - 1 / θ)⁻¹ * ((1 - 1 / θ) ^ (-(θ - 1)) * G₁.density ^ (θ - 1)) * (vWeight G.μ V₁ * vWeight G.μ G.W) := by
      gcongr
    have h4 : (1 - 1 / θ)⁻¹ * ((1 - 1 / θ) ^ (-(θ - 1)) * G₁.density ^ (θ - 1)) *
        (vWeight G.μ V₁ * vWeight G.μ G.W) =
        (1 - 1 / θ) ^ (-θ) * (G₁.density ^ (θ - 1) * (vWeight G.μ V₁ * vWeight G.μ G.W)) := by
      have hcomb : (1 - 1 / θ)⁻¹ * (1 - 1 / θ) ^ (-(θ - 1)) = (1 - 1 / θ) ^ (-θ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1θ_pos]; congr 1; ring
      rw [← hcomb]; ring
    exact h1.trans (h2.le.trans (h3.trans h4.le))
  obtain ⟨G', hG'sub, hG'max, hG'tw⟩ := exists_maximal_subgraph (θ - 1) G₁
  have hG'_nt : G'.NonTrivial := by
    by_contra h
    have h0 := thetaWeight_eq_zero_of_not_nonTrivial (by linarith : 0 < θ - 1) h
    have hpos := thetaWeight_pos_of_nonTrivial (θ - 1) hG₁
    linarith
  have hG'_conn := hG'max.connected (by linarith : 1 < θ - 1) hG'_nt
  refine ⟨G', hG'sub.trans (induce_isSubgraph hV₁_sub Subset.rfl), hG'_nt, ?_, ?_, ?_⟩
  · intro v hv
    have hv1 : v ∈ V₁ := hG'sub.2.1 hv
    exact (mem_filter.mp hv1).2
  · intro w hw
    have hpos : 0 < vWeight G'.μ (G'.nbrR w) :=
      lt_of_lt_of_le (mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (density_pos_iff.mpr hG'_nt))
        hG'_nt.vWeight_V_pos) (hG'_conn.2 w hw)
    obtain ⟨v, hv⟩ := (vWeight_pos_iff G'.μ_pos).mp hpos
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  · exact hG₁_tw.trans (mul_le_mul_of_nonneg_left hG'tw (rpow_nonneg h1θ_pos.le _))

/-- Symmetric Lemma 5.8 (`lem:common neighbor 2`). -/
lemma exists_common_neighbor_left {θ : ℝ} (hθ : 2 < θ) {G : WBGraph α}
    (hG : G.NonTrivial) (hmax : G.IsMaximal θ) {v₀ : α} (hv₀ : v₀ ∈ G.V) :
    ∃ G' : WBGraph α, G'.IsSubgraph G ∧ G'.NonTrivial ∧
      (∀ w ∈ G'.W, (v₀, w) ∈ G.E) ∧
      (∀ v ∈ G'.V, ∃ w ∈ G'.W, (v, w) ∈ G'.E) ∧
      G.thetaWeight θ ≤ (1 - 1 / θ) ^ (-θ) * G'.thetaWeight (θ - 1) := by
  -- Swap V and W and apply `exists_common_neighbor_right`!
  let swapG : WBGraph α → WBGraph α := fun H =>
    { μ := H.μ, μ_pos := H.μ_pos, V := H.W, W := H.V,
      E := H.E.image Prod.swap,
      E_sub := fun e he => by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
        have hp := mem_product.mp (H.E_sub hab)
        exact mem_product.mpr ⟨hp.2, hp.1⟩ }
  have hswap_eWeight : ∀ H : WBGraph α, eWeight (swapG H).μ (swapG H).E = eWeight H.μ H.E := fun H => by
    simp only [swapG, eWeight]
    rw [sum_image (fun a _ b _ h => Prod.swap_injective h)]
    refine sum_congr rfl fun e _ => mul_comm _ _
  have hswap_nt : ∀ H : WBGraph α, (swapG H).NonTrivial ↔ H.NonTrivial := fun H => by
    simp [swapG, NonTrivial]
  have hswap_tw : ∀ H : WBGraph α, ∀ t : ℝ, (swapG H).thetaWeight t = H.thetaWeight t := fun H t => by
    simp only [thetaWeight, density, swapG, hswap_eWeight, mul_comm (vWeight H.μ H.W) (vWeight H.μ H.V)]
    have : (H.E.image Prod.swap).Nonempty ↔ H.E.Nonempty := Finset.image_nonempty
    simp only [this]
  have hswap_max : (swapG G).IsMaximal θ := by
    intro H' hH'
    let K : WBGraph α := swapG H'
    have hKsub : K.IsSubgraph G := by
      refine ⟨hH'.1, hH'.2.2.1, hH'.2.1, fun e he => ?_⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
      have := hH'.2.2.2 hab
      obtain ⟨⟨c, d⟩, hcd, heq⟩ := mem_image.mp this
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rw [← heq.1, ← heq.2]; exact hcd
    rw [hswap_tw G θ, ← hswap_tw H' θ]
    exact hmax K hKsub
  obtain ⟨H', hH'sub, hH'nt, hH'adj, hH'nbr, hH'tw⟩ :=
    exists_common_neighbor_right hθ ((hswap_nt G).mpr hG) hswap_max hv₀
  refine ⟨swapG H', ?_, (hswap_nt H').mpr hH'nt, ?_, ?_, ?_⟩
  · refine ⟨hH'sub.1, hH'sub.2.2.1, hH'sub.2.1, fun e he => ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := mem_image.mp (hH'sub.2.2.2 hab)
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rw [← heq.1, ← heq.2]; exact hcd
  · intro w hw
    have := hH'adj w hw
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := mem_image.mp this
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rw [← heq.1, ← heq.2]; exact hcd
  · intro v hv
    obtain ⟨w, hw, hvw⟩ := hH'nbr v hv
    exact ⟨w, hw, mem_image.mpr ⟨(w, v), hvw, rfl⟩⟩
  · rw [← hswap_tw G θ, hswap_tw H' (θ - 1)]; exact hH'tw

/-- Lemma 5.9 (`lem:SmallSetEdges`): In a `θ`-maximal graph (`θ > 1`), if `μ(A) ≤ η μ(V)` and
`μ(B) ≤ η μ(W)`, then `μ(E(A, B)) ≤ η^(2 - 2/θ) * μ(E)`. -/
lemma IsMaximal.smallSet_edges {θ η : ℝ} (hθ : 1 < θ) (hη0 : 0 < η) (_hη1 : η ≤ 1)
    {G : WBGraph α} (hG : G.NonTrivial) (hmax : G.IsMaximal θ)
    {A B : Finset α} (hAsub : A ⊆ G.V) (hBsub : B ⊆ G.W)
    (hA : vWeight G.μ A ≤ η * vWeight G.μ G.V) (hB : vWeight G.μ B ≤ η * vWeight G.μ G.W) :
    eWeight G.μ (G.inducedEdges A B) ≤ η ^ (2 - 2 / θ) * eWeight G.μ G.E := by
  set G' := G.induce A B
  by_cases hG' : G'.NonTrivial
  · have hmax' : G'.thetaWeight θ ≤ G.thetaWeight θ :=
      hmax G' (induce_isSubgraph hAsub hBsub)
    rw [thetaWeight_eq_div θ hG', thetaWeight_eq_div θ hG] at hmax'
    have hV_pos := hG.vWeight_V_pos
    have hW_pos := hG.vWeight_W_pos
    have hE_pos := hG.eWeight_pos
    have hV'_pos := hG'.vWeight_V_pos
    have hW'_pos := hG'.vWeight_W_pos
    have hE'_pos := hG'.eWeight_pos
    simp only [G', induce] at hmax' hV'_pos hW'_pos hE'_pos
    have hVA : vWeight G.μ A ^ (θ - 1) ≤ (η * vWeight G.μ G.V) ^ (θ - 1) :=
      Real.rpow_le_rpow hV'_pos.le hA (by linarith)
    have hWB : vWeight G.μ B ^ (θ - 1) ≤ (η * vWeight G.μ G.W) ^ (θ - 1) :=
      Real.rpow_le_rpow hW'_pos.le hB (by linarith)
    rw [Real.mul_rpow hη0.le hV_pos.le] at hVA
    rw [Real.mul_rpow hη0.le hW_pos.le] at hWB
    have hE_pow : eWeight G.μ (G.inducedEdges A B) ^ θ ≤
        η ^ (2 * (θ - 1)) * eWeight G.μ G.E ^ θ := by
      have hden1 : 0 < vWeight G.μ A ^ (θ - 1) * vWeight G.μ B ^ (θ - 1) :=
        mul_pos (rpow_pos_of_pos hV'_pos _) (rpow_pos_of_pos hW'_pos _)
      have hden2 : 0 < vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1) :=
        mul_pos (rpow_pos_of_pos hV_pos _) (rpow_pos_of_pos hW_pos _)
      rw [div_le_div_iff₀ hden1 hden2] at hmax'
      have hprod : vWeight G.μ A ^ (θ - 1) * vWeight G.μ B ^ (θ - 1) ≤
          η ^ (2 * (θ - 1)) * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) := by
        have h1 := mul_le_mul hVA hWB (rpow_nonneg hW'_pos.le _) (by positivity)
        calc vWeight G.μ A ^ (θ - 1) * vWeight G.μ B ^ (θ - 1)
            ≤ η ^ (θ - 1) * vWeight G.μ G.V ^ (θ - 1) * (η ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) := h1
          _ = (η ^ (θ - 1) * η ^ (θ - 1)) * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) := by ring
          _ = η ^ (2 * (θ - 1)) * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) := by
              rw [← Real.rpow_add hη0]; ring_nf
      have h2 : eWeight G.μ (G.inducedEdges A B) ^ θ * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) ≤
          eWeight G.μ G.E ^ θ * (η ^ (2 * (θ - 1)) * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1))) :=
        hmax'.trans (mul_le_mul_of_nonneg_left hprod (rpow_nonneg hE_pos.le _))
      have h3 : eWeight G.μ (G.inducedEdges A B) ^ θ * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) ≤
          (η ^ (2 * (θ - 1)) * eWeight G.μ G.E ^ θ) * (vWeight G.μ G.V ^ (θ - 1) * vWeight G.μ G.W ^ (θ - 1)) := by
        linarith
      exact le_of_mul_le_mul_right h3 hden2
    have htake := Real.rpow_le_rpow (rpow_nonneg hE'_pos.le _) hE_pow (show 0 ≤ 1 / θ by positivity)
    rw [← Real.rpow_mul hE'_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one,
        Real.mul_rpow (rpow_nonneg hη0.le _) (rpow_nonneg hE_pos.le _),
        ← Real.rpow_mul hη0.le, ← Real.rpow_mul hE_pos.le,
        mul_one_div_cancel (by linarith), Real.rpow_one] at htake
    convert htake using 2
    field_simp
  · have hemp : G.inducedEdges A B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG'
    rw [hemp, eWeight, sum_empty]
    exact mul_nonneg (rpow_nonneg hη0.le _) (eWeight_nonneg G.μ_pos G.E)

end WBGraph

end Erdos143
