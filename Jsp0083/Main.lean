import Jsp0083.ExpanderPaths

/-!
# JSP-000083 (Erdős Problem #65): Main Theorems
(Liu–Montgomery 2023, Corollary 1.2; FormalConjectures `Erdos65`)

Proves unconditionally (zero `sorry`, zero custom axioms):
- `Jsp0083.erdos_65_liu_montgomery`: exact match to `FormalConjectures/ErdosProblems/65.lean`'s
  `erdos_65.variants.liu_montgomery`:
  `∀ ε > 0, ∀ᶠ k in atTop, ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),`
  `0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * n →`
  `(∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a) ≥ (1 / 2 - ε) * Real.log k`.
- `Jsp0083.erdos_65_parts_i`: exact match to `FormalConjectures/ErdosProblems/65.lean`'s
  `erdos_65.parts.i`:
  `∃ c > 0, ∀ᶠ k in atTop, ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),`
  `0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * n →`
  `(∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a) ≥ c * Real.log k`.
-/

open Finset Function Filter

namespace Jsp0083

section GraphTransport

/-- Transport a finite graph `G` on `V` (with `e : V ≃ Fin n`) onto `ℕ` supported on `Finset.range n`. -/
def transportToNat {V : Type*} {n : ℕ} (e : V ≃ Fin n) (G : SimpleGraph V) : SimpleGraph ℕ where
  Adj i j := ∃ (hi : i < n) (hj : j < n), G.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
  symm := ⟨fun _ _ ⟨hi, hj, h⟩ => ⟨hj, hi, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => G.ne_of_adj h rfl⟩

lemma edgesIn_transportToNat {V : Type*} [Fintype V] {n : ℕ}
    (e : V ≃ Fin n) (G : SimpleGraph V) :
    edgesIn (transportToNat e G) (Finset.range n) = G.edgeSet.ncard := by
  classical
  have hdeg : ∀ i (hi : i < n),
      degIn (transportToNat e G) (Finset.range n) i = G.degree (e.symm ⟨i, hi⟩) := by
    intro i hi
    dsimp [degIn, nbrIn, SimpleGraph.degree, SimpleGraph.neighborFinset]
    refine Finset.card_bij (fun j _ => e.symm ⟨j, by
      have hj := (Finset.mem_filter.mp ‹_›).1
      exact Finset.mem_range.mp hj⟩) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨_, hjlt, hadj⟩
      simpa [SimpleGraph.mem_neighborSet] using hadj
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := e.symm.injective heq
      exact congrArg Fin.val h1
    · intro v hv
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
      refine ⟨(e v).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e v).isLt, hi, (e v).isLt, ?_⟩, ?_⟩
      · simpa using hv
      · simp
  have hsum : ∑ i ∈ Finset.range n, degIn (transportToNat e G) (Finset.range n) i =
      ∑ v : V, G.degree v := by
    rw [← Finset.sum_attach (Finset.range n)]
    refine Finset.sum_bij (fun i _ => e.symm ⟨i.1, Finset.mem_range.mp i.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ heq
      exact Subtype.ext (congrArg Fin.val (e.symm.injective heq))
    · intro v _
      refine ⟨⟨(e v).val, Finset.mem_range.mpr (e v).isLt⟩, Finset.mem_attach _ _, ?_⟩
      simp
    · intro i _
      exact hdeg i.1 (Finset.mem_range.mp i.2)
  have h2a := twice_edgesIn (transportToNat e G) (Finset.range n)
  have h2b := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

lemma cycleLengths_transportToNat_subset {V : Type*} {n : ℕ}
    (e : V ≃ Fin n) (G : SimpleGraph V) :
    cycleLengths (transportToNat e G) ⊆ cycleLengths G := by
  rintro m ⟨a, w, hw, rfl⟩
  -- Every vertex on a cycle of length ≥ 3 has an incident edge, hence lies in `< n`!
  have hlt : ∀ u ∈ w.support, u < n := by
    intro u hu
    have hpos : 0 < w.length := by have := hw.three_le_length; omega
    cases hw_eq : w with
    | nil => simp [hw_eq] at hpos
    | @cons x y z hadj p =>
      rw [hw_eq] at hu
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hup
      · exact hadj.choose
      · cases p with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hup
          rw [hup]; exact hadj.choose_spec.choose
        | @cons y' w' z' hadj' q =>
          -- Walk p goes from y to z; every vertex in a nonempty walk has an incident edge in transportToNat!
          have hall : ∀ {s t : ℕ} (q' : (transportToNat e G).Walk s t),
              0 < q'.length → ∀ v ∈ q'.support, v < n := by
            intro s t q'
            induction q' with
            | nil => intro h; simp at h
            | @cons s₁ s₂ s₃ ha₁ q₂ ih =>
              intro _ v hv
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
              rcases hv with rfl | hv2
              · exact ha₁.choose
              · cases q₂ with
                | nil =>
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv2
                  rw [hv2]; exact ha₁.choose_spec.choose
                | cons ha₂ q₃ =>
                  exact ih (by simp) v hv2
          exact hall (SimpleGraph.Walk.cons hadj' q) (by simp) u hup
  have ha_lt : a < n := hlt a (SimpleGraph.Walk.start_mem_support w)
  -- Map the walk w to G via f : ℕ → V sending i < n to e.symm ⟨i, hi⟩!
  let f : ℕ → V := fun i => if hi : i < n then e.symm ⟨i, hi⟩ else e.symm ⟨a, ha_lt⟩
  have hf_adj : ∀ {u v : ℕ}, (transportToNat e G).Adj u v → G.Adj (f u) (f v) := by
    intro u v ⟨hu, hv, hadj⟩
    simp only [f, hu, hv, ↓reduceDIte]
    exact hadj
  let hom : transportToNat e G →g G := ⟨f, hf_adj⟩
  have hf_inj : ∀ u ∈ w.support, ∀ v ∈ w.support, f u = f v → u = v := by
    intro u hu v hv heq
    have hult := hlt u hu
    have hvlt := hlt v hv
    simp only [f, hult, hvlt, ↓reduceDIte] at heq
    exact congrArg Fin.val (e.symm.injective heq)
  let wG : G.Walk (f a) (f a) := w.map hom
  refine ⟨f a, wG, ?_, by simp [wG]⟩
  rw [SimpleGraph.Walk.isCycle_def]
  have hnd_tail : wG.support.tail.Nodup := by
    have h1 : wG.support.tail = w.support.tail.map f := by
      simp [wG, hom, SimpleGraph.Walk.support_map]
    rw [h1]
    exact hw.support_nodup.map_on fun u hu v hv heq =>
      hf_inj u (List.mem_of_mem_tail hu) v (List.mem_of_mem_tail hv) heq
  refine ⟨?_, ?_, hnd_tail⟩
  · -- IsTrail: wG.edges.Nodup since hom maps edges injectively on w.support!
    rw [SimpleGraph.Walk.isTrail_def]
    have hedges : wG.edges = w.edges.map (Sym2.map f) := SimpleGraph.Walk.edges_map hom w
    rw [hedges]
    have hmem_edge : ∀ {s t : ℕ} (q : (transportToNat e G).Walk s t) {u v : ℕ},
        s(u, v) ∈ q.edges → u ∈ q.support ∧ v ∈ q.support := by
      intro s t q
      induction q with
      | nil => intro u v h; simp at h
      | @cons s₁ s₂ s₃ ha q' ih =>
        intro u v h
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at h
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
        · exact ⟨Or.inl rfl, Or.inr (SimpleGraph.Walk.start_mem_support q')⟩
        · exact ⟨Or.inr (SimpleGraph.Walk.start_mem_support q'), Or.inl rfl⟩
        · exact ⟨Or.inr (ih h').1, Or.inr (ih h').2⟩
    refine hw.isTrail.edges_nodup.map_on fun e₁ he₁ e₂ he₂ heq => ?_
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have ⟨hu₁, hv₁⟩ := hmem_edge w he₁
    have ⟨hu₂, hv₂⟩ := hmem_edge w he₂
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hf_inj u₁ hu₁ u₂ hu₂ h1, hf_inj v₁ hv₁ v₂ hv₂ h2]
    · rw [hf_inj u₁ hu₁ v₂ hv₂ h1, hf_inj v₁ hv₁ u₂ hu₂ h2, Sym2.eq_swap]
  · intro hnil
    have : wG.length = 0 := by rw [hnil]; rfl
    simp only [wG, SimpleGraph.Walk.length_map] at this
    have := hw.three_le_length; omega

end GraphTransport

section Erdos65Main

/-- **Erdős Problem #65 — Liu–Montgomery Asymptotic Bound** (`erdos_65.variants.liu_montgomery`,
Liu–Montgomery 2023 Corollary 1.2):
For every `ε > 0`, for all sufficiently large `k`, every `n`-vertex simple graph `G` with
`n > 0` and `k * n` edges satisfies
`∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a ≥ (1 / 2 - ε) * Real.log k`. -/
theorem erdos_65_liu_montgomery :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℝ in Filter.atTop,
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < n →
        Fintype.card V = n →
        (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a) ≥ (1 / 2 - ε) * Real.log k := by
  intro ε hε
  classical
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le4 : ε' ≤ 1 / 4 := min_le_right _ _
  -- Instantiate Liu–Montgomery Theorem 2.7 ONCE on the fixed vertex type `ℕ`!
  obtain ⟨d_lm, hd_lm_100, hlm⟩ :=
    liu_montgomery_expander_paths (V := ℕ) (1 / 10 : ℝ) (by norm_num) (by norm_num)
  have hev_d : ∀ᶠ x : ℝ in atTop,
      max d_lm 1000 ≤ x ∧
      Real.log 24 ≤ 2 * ε' * Real.log (4 * x) ∧
      2 * (Real.log x) ^ 19 ≤ x ^ ε' ∧
      10 ≤ Real.log x ∧
      (Real.log x) ^ 7 / 2 + 4 ≤ (Real.log x) ^ 7 ∧
      2 * (Real.log x) ^ 7 ≤ x / (2 * (Real.log x) ^ 12) ∧
      Real.log 4 ≤ ε' * Real.log (4 * x) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.log 24 ≤ 2 * ε' * Real.log (4 * x) := by
      have hmul_top : Tendsto (fun x : ℝ => 4 * x) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
      filter_upwards [hmul_top.eventually (eventually_log_ge (Real.log 24 / (2 * ε')))] with x hl
      have := (div_le_iff₀ (by positivity : 0 < 2 * ε')).mp hl
      linarith only [this]
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ 19 ≤ x ^ ε' :=
      eventually_mul_log_pow_le_rpow 19 hε'_pos 2
    have h3 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 7 / 2 + 4 ≤ (Real.log x) ^ 7 := by
      filter_upwards [eventually_log_ge 10] with x hl
      have h7 : (10 : ℝ) ≤ (Real.log x) ^ 7 := by
        calc (10 : ℝ) ≤ Real.log x := hl
          _ = (Real.log x) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log x) ^ 7 := pow_le_pow_right₀ (by linarith only [hl]) (by omega)
      linarith only [h7]
    have h4 : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ 7 ≤ x / (2 * (Real.log x) ^ 12) := by
      filter_upwards [eventually_mul_log_pow_le_rpow 19 (a := 1) zero_lt_one 4, eventually_log_ge 2] with x hx hl
      rw [Real.rpow_one] at hx
      rw [le_div_iff₀ (by positivity)]
      have heq : 2 * (Real.log x) ^ 7 * (2 * (Real.log x) ^ 12) = 4 * (Real.log x) ^ 19 := by ring
      linarith only [hx, heq]
    have h5 : ∀ᶠ x : ℝ in atTop, Real.log 4 ≤ ε' * Real.log (4 * x) := by
      have hmul_top : Tendsto (fun x : ℝ => 4 * x) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
      filter_upwards [hmul_top.eventually (eventually_log_ge (Real.log 4 / ε'))] with x hl
      have := (div_le_iff₀ hε'_pos).mp hl
      linarith only [this]
    filter_upwards [eventually_ge_atTop (max d_lm 1000), h1, h2, eventually_log_ge 10, h3, h4, h5] with
      x a b c d' e f g
    exact ⟨a, b, c, d', e, f, g⟩
  rw [eventually_atTop] at hev_d
  obtain ⟨d₀, hd₀_prop⟩ := hev_d
  rw [eventually_atTop]
  refine ⟨max (4 * d₀) 4000, fun k hk n V _ G hn hcard hedges => ?_⟩
  rw [finsum_cycleLengths_eq_harmonicCycleSum]
  set d : ℝ := k / 4
  have hd_ge_d₀ : d₀ ≤ d := by
    have : 4 * d₀ ≤ k := (le_max_left _ _).trans hk
    dsimp [d]; linarith only [this]
  have hk_ge4000 : (4000 : ℝ) ≤ k := (le_max_right _ _).trans hk
  have hd_ge1000 : (1000 : ℝ) ≤ d := by dsimp [d]; linarith only [hk_ge4000]
  have hd_pos : 0 < d := by linarith only [hd_ge1000]
  have hk_pos : 0 < k := by linarith only [hk_ge4000]
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith only [hk_ge4000])
  obtain ⟨hd_max, hd_log24, _, _, _, _, hd_log4⟩ := hd₀_prop d hd_ge_d₀
  have hd_dlm : d_lm ≤ d := (le_max_left d_lm 1000).trans hd_max
  -- Transport G to G_nat : SimpleGraph ℕ on Finset.range n!
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G_nat : SimpleGraph ℕ := transportToNat e G
  have hS_ne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have havg_nat : 8 * d ≤ avgDegIn G_nat (Finset.range n) := by
    rw [avgDegIn_eq_two_edges_div G_nat (Finset.range n) hS_ne, edgesIn_transportToNat e G,
      Finset.card_range, hedges]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have heq : 2 * (k * (n : ℝ)) / (n : ℝ) = 2 * k := by field_simp [hn_pos.ne']
    rw [heq]; dsimp [d]; linarith
  -- Extract bipartite (1/1220, (1/10)*d)-expander H = cutGraph G_nat col on T ⊆ Finset.range n!
  obtain ⟨col, T, _, hT_ne, hexp_H, _, hmindeg_H⟩ :=
    exists_bipartite_expander_subgraph G_nat (Finset.range n) (ε₁ := 1 / 1220) (ε₂ := 1 / 10) (d := d)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd_pos havg_nat
  let H : SimpleGraph ℕ := cutGraph G_nat col
  have hcyc_sub : cycleLengths H ⊆ cycleLengths G :=
    (cycleLengths_mono (cutGraph_le G_nat col)).trans (cycleLengths_transportToNat_subset e G)
  have hT_ge_d : d ≤ (T.card : ℝ) := by
    obtain ⟨v, hv⟩ := hT_ne
    have h1 : degIn H T v ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
    exact (hmindeg_H v hv).trans (by exact_mod_cast h1)
  -- Split on whether H[T] contains TK_{⌊d/2⌋}^{(2)}!
  by_cases hsub : HasKSubdivision H T (Nat.floor (d / 2))
  · -- Case A: H[T] contains TK_{⌊d/2⌋}^{(2)} → all even cycles 6, 8, ..., 2 * ⌊d/2⌋!
    have hfl_ge3 : 3 ≤ Nat.floor (d / 2) := Nat.le_floor (by linarith only [hd_ge1000])
    have heven := tk2_even_cycles H T hsub
    have hbound := harmonicCycleSum_ge_of_even_or_pred G (a := 3) (b := Nat.floor (d / 2))
      (by omega) hfl_ge3 (fun l hl => Or.inl (hcyc_sub (heven l hl)))
    have hratio : k / 24 ≤ ((Nat.floor (d / 2) : ℝ) + 1) / 3 := by
      have hlt : d / 2 < (Nat.floor (d / 2) : ℝ) + 1 := Nat.lt_floor_add_one (d / 2)
      dsimp [d] at hlt; linarith only [hlt]
    have hlog_ge : Real.log (k / 24) ≤ Real.log (((Nat.floor (d / 2) : ℝ) + 1) / 3) :=
      Real.log_le_log (by positivity) hratio
    rw [Real.log_div hk_pos.ne' (by norm_num)] at hlog_ge
    have h4d : 4 * d = k := by dsimp [d]; ring
    rw [h4d] at hd_log24
    have hε_le : (1 / 2 - ε) * Real.log k ≤ (1 / 2 - ε') * Real.log k :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'_le]) hlogk_pos.le
    linarith only [hbound, hlog_ge, hd_log24, hε_le]
  · -- Case B: H[T] is TK_{⌊d/2⌋}^{(2)}-free → apply Liu–Montgomery Theorem 2.7 to any edge x -- y in H[T]!
    obtain ⟨x, hxT⟩ := hT_ne
    have hdeg_pos : 0 < (nbrIn H T x).card := by
      have h1 : (1 : ℝ) ≤ (degIn H T x : ℝ) := by linarith only [hmindeg_H x hxT, hd_ge1000]
      exact_mod_cast h1
    obtain ⟨y, hy_nbr⟩ := Finset.card_pos.mp hdeg_pos
    have hyT : y ∈ T := (mem_nbrIn.mp hy_nbr).1
    have hadj_xy : H.Adj x y := (mem_nbrIn.mp hy_nbr).2
    have hxy_ne : x ≠ y := hadj_xy.ne
    have hcol_xy : col x ≠ col y := hadj_xy.2
    set N : ℝ := (T.card : ℝ)
    have hN_ge_d₀ : d₀ ≤ N := hd_ge_d₀.trans hT_ge_d
    obtain ⟨_, _, hN_eps, hN_log10, hN_a, hN_ab, _⟩ := hd₀_prop N hN_ge_d₀
    have hN_pos : 0 < N := lt_of_lt_of_le hd_pos hT_ge_d
    have hlogN_pos : 0 < Real.log N := by linarith only [hN_log10]
    set a : ℕ := Nat.ceil ((Real.log N) ^ 7 / 2) + 2
    set b : ℕ := Nat.floor (N / (2 * (Real.log N) ^ 12))
    have ha_ge2 : 2 ≤ a := by dsimp [a]; omega
    have ha_le : (a : ℝ) ≤ (Real.log N) ^ 7 := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log N) ^ 7 / 2)
      dsimp [a]; push_cast; linarith only [hlt, hN_a]
    have hb_gt : N / (2 * (Real.log N) ^ 12) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hab : a ≤ b := by
      have h1 : (a : ℝ) ≤ (b : ℝ) := by
        have hfl : N / (2 * (Real.log N) ^ 12) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
        have h7 : (2 : ℝ) ≤ (Real.log N) ^ 7 := by
          calc (2 : ℝ) ≤ Real.log N := by linarith only [hN_log10]
            _ = (Real.log N) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log N) ^ 7 := pow_le_pow_right₀ (by linarith only [hN_log10]) (by omega)
        linarith only [ha_le, hN_ab, hfl, h7]
      exact_mod_cast h1
    have hcov : ∀ l ∈ Finset.Icc a b, 2 * l ∈ cycleLengths G ∨ 2 * l - 1 ∈ cycleLengths G := by
      intro l hl
      left
      rw [Finset.mem_Icc] at hl
      set ℓ : ℕ := 2 * l - 1
      have hℓ_lo : (Real.log N) ^ 7 ≤ (ℓ : ℝ) := by
        have h1 : (Real.log N) ^ 7 / 2 ≤ (Nat.ceil ((Real.log N) ^ 7 / 2) : ℝ) := Nat.le_ceil _
        have h2 : 2 * a - 1 ≤ ℓ := by dsimp [ℓ]; omega
        have h2r : 2 * (a : ℝ) - 1 ≤ (ℓ : ℝ) := by
          have : 2 * a ≤ ℓ + 1 := by omega
          have : 2 * (a : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast this
          linarith only [this]
        have ha_eq : (a : ℝ) = (Nat.ceil ((Real.log N) ^ 7 / 2) : ℝ) + 2 := by dsimp [a]; push_cast; ring
        linarith only [h1, h2r, ha_eq]
      have hℓ_hi : (ℓ : ℝ) ≤ N / (Real.log N) ^ 12 := by
        have hfl : (b : ℝ) ≤ N / (2 * (Real.log N) ^ 12) := Nat.floor_le (by positivity)
        have h1 : (ℓ : ℝ) ≤ 2 * (b : ℝ) := by
          have : ℓ ≤ 2 * b := by dsimp [ℓ]; omega
          exact_mod_cast this
        have h2 : 2 * (N / (2 * (Real.log N) ^ 12)) = N / (Real.log N) ^ 12 := by ring
        linarith only [h1, hfl, h2]
      have hℓ_odd : ¬ Even ℓ := by
        rintro ⟨t, ht⟩; dsimp [ℓ] at ht; omega
      have hpar : (col x = col y) ↔ Even ℓ := ⟨fun h => absurd h hcol_xy, fun h => absurd h hℓ_odd⟩
      obtain ⟨p, hpp, hplen, _⟩ :=
        hlm H T col d x y ℓ hd_dlm hT_ge_d (fun _ _ _ _ hadj => hadj.2) hexp_H hmindeg_H hsub
          hxT hyT hxy_ne hℓ_lo hℓ_hi hpar
      have hcyc := cycle_of_adj_and_path H hadj_xy p hpp (by dsimp [ℓ] at hplen; omega)
      have heq : p.length + 1 = 2 * l := by dsimp [ℓ] at hplen; omega
      rw [heq] at hcyc
      exact hcyc_sub hcyc
    have hbound := harmonicCycleSum_ge_of_even_or_pred G ha_ge2 hab hcov
    have hratio : N ^ (1 - ε') ≤ ((b : ℝ) + 1) / (a : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : N / (2 * (Real.log N) ^ 19) ≤ ((b : ℝ) + 1) / (a : ℝ) := by
        have h1a : N / (2 * (Real.log N) ^ 12) / (Real.log N) ^ 7 ≤ ((b : ℝ) + 1) / (a : ℝ) :=
          div_le_div₀ (by positivity) hb_gt.le ha_pos ha_le
        have heq : N / (2 * (Real.log N) ^ 12) / (Real.log N) ^ 7 = N / (2 * (Real.log N) ^ 19) := by
          rw [div_div]; ring
        linarith only [h1a, heq]
      have h2 : N ^ (1 - ε') ≤ N / (2 * (Real.log N) ^ 19) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hN_eps (Real.rpow_nonneg hN_pos.le (1 - ε'))
        rw [← Real.rpow_add hN_pos, show (1 - ε') + ε' = 1 by ring, Real.rpow_one] at hmul
        exact hmul
      exact h2.trans h1
    have hlog_ge : (1 - ε') * Real.log N ≤ Real.log (((b : ℝ) + 1) / (a : ℝ)) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hratio
      rwa [Real.log_rpow hN_pos] at h
    have hlogd_le_logN : Real.log d ≤ Real.log N := Real.log_le_log hd_pos hT_ge_d
    have hlogd_eq : Real.log d = Real.log k - Real.log 4 := by
      dsimp [d]; rw [Real.log_div hk_pos.ne' (by norm_num)]
    have h4d : 4 * d = k := by dsimp [d]; ring
    rw [h4d] at hd_log4
    have h1 : (1 - ε') * Real.log d ≤ (1 - ε') * Real.log N :=
      mul_le_mul_of_nonneg_left hlogd_le_logN (by linarith only [hε'_le4])
    have h2 : (1 - 2 * ε') * Real.log k ≤ (1 - ε') * Real.log d := by
      rw [hlogd_eq]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith only [hd_log4, hε'_pos, hε'_le4, hlog4_nn, hlogk_pos]
    have hε_le : (1 / 2 - ε) * Real.log k ≤ (1 / 2 - ε') * Real.log k :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'_le]) hlogk_pos.le
    linarith only [hbound, hlog_ge, h1, h2, hε_le]

/-- **Erdős Problem #65 — Part (i)** (`erdos_65.parts.i`):
There exists `c > 0` such that for all sufficiently large `k`, every `n`-vertex simple graph `G`
with `n > 0` and `k * n` edges satisfies
`∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a ≥ c * Real.log k`. -/
theorem erdos_65_parts_i :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℝ in Filter.atTop,
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < n →
        Fintype.card V = n →
        (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ cycleLengths G, (1 : ℝ) / a) ≥ c * Real.log k := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [erdos_65_liu_montgomery (1 / 4) (by norm_num)] with k hk n V _ G hn hcard hedges
  have h := hk n V G hn hcard hedges
  have heq : (1 / 2 - (1 / 4 : ℝ)) = 1 / 4 := by norm_num
  rwa [heq] at h

end Erdos65Main

end Jsp0083
