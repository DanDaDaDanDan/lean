# Erdős Problem #338: the bound in terms of the order, and a criterion for equality

This note gives the mathematical proofs behind `UniformBound.lean` and `Bounded.lean`. For `A ⊆ ℕ`, let `S_h(A)` and `R_h(A)` be the sets of sums of at most `h` elements of `A`, with repetition allowed and with distinct elements respectively. `A` has order at most `h` if `S_h(A)` contains all large integers, and restricted order at most `t` if `R_t(A)` does. `A` is *locally complete* if the sums of distinct elements of `A` cover every residue class to every modulus.

Known results used, all proved in this library:

- **(HHP)** Hegyvári–Hennecart–Plagne: if `A` has order at most `h`, then `R_h(A)` has lower density at least `c(h) > 0`. The proof gives a constant depending only on `h`.
- **(CYZ, Theorem 2)** Chen–Yang–Zhao, arXiv:2611.33191: a basis has a finite restricted order if and only if it is locally complete.
- **(CYZ, Lemma 4)** If `R_h(A)` has lower density at least `α > 0`, then for each `b` there are `K`, `g`, `N₀` and `a` such that every `n ≥ N₀` with `n ≡ a (mod g)` lies in `R_K(A \ F)` for every `F` with `|F| ≤ b`. In the proof, `K` depends only on `h`, `b` and `α`, although `g` and `N₀` depend on `A`.

## Theorem 1 (second question)

*There is `f : ℕ → ℕ` such that every basis of order at most `h` which has a finite restricted order has restricted order at most `f(h)`.*

### Step 1: a dense set modulo `q` fills a subgroup

*For `δ > 0` there is `M = M(δ)` such that if `G` is a finite abelian group, `0 ∈ X ⊆ G` and `|X| ≥ δ|G|`, then some subgroup `K ⊇ X` satisfies `K ⊆ MX`.*

Choose `N` with `(3/2)^N δ > 1`. The sizes `|2^k X|` cannot grow by a factor of at least `3/2` for every `k < N`, so some `Y = 2^k X` has `|2Y| < (3/2)|Y|`. Then `Y` lies in a coset of a subgroup `K` with `|K| < (3/2)|Y|`, and since `0 ∈ Y`, `Y ⊆ K`. For `x ∈ K`, the sets `Y` and `x - Y` lie in `K` and `2|Y| > |K|`, so they meet and `x ∈ 2Y`. Take `M = 2^N`.

### Step 2: uniform local completeness

*For all `r` and `δ > 0` there is `H = H(r, δ)` such that, if `A` is locally complete and `R_r(A)` covers at least `δq` residues modulo `q`, then `R_H(A)` covers all residues modulo `q`.*

Induct on `r`. A pigeonhole on partial sums shows that a locally complete `A` reaches each class modulo `g` with fewer than `g` distinct elements. For `r = 0` only one residue is covered, so `q ≤ 1/δ` and `H = ⌈1/δ⌉` works.

For `r + 1`, let `X` and `e` be the sets of residues modulo `q` of `R_{r+1}(A)` and `R_r(A)`. Fix `Q`, and let `D` be the set of residues `z` such that, for every set `E` of at most `Q` integers, `z` is a sum of at most `2(r+1)` distinct elements of `A \ E`. For each `x ∈ X` fix a representation `F_x` with at most `r + 1` elements. Count the pairs `(x, y) ∈ X²`.

- If `F_x` and `F_y` share an element `a`, then `y ∈ a + e`. There are at most `(r+1)|X||e|` such pairs.
- If `x + y ∈ D`, there are at most `|X||D|` pairs.
- Otherwise `F_x ∪ F_y` represents `z = x + y ∉ D`. Some `E_z` with `|E_z| ≤ Q` meets every such representation, so `x` or `y` lies in `a + e` for some `a ∈ E_z`. There are at most `2qQ|e|` such pairs.

Hence `|X|² ≤ (r+1)|X||e| + |X||D| + 2qQ|e|`. Put `δ₁ = δ² / (2(r + 1 + 2Q))`. Either `|e| ≥ δ₁q`, and the induction hypothesis applies, or `|D| ≥ (δ²/2)q`.

In the second case let `M = M(δ²/2)` from Step 1, `g₀ = ⌈2/δ²⌉` and `Q = g₀ + 2(r+1)M`. These depend only on `r` and `δ`. Since `0 ∈ D`, there is a subgroup `K ⊇ D` of `ℤ/q` with `K ⊆ MD`, and its index `g` is at most `g₀`. Given a residue `w`, choose `E ⊆ A` with `|E| ≤ g` and `ΣE ≡ w (mod g)`. Then `w - ΣE` is a multiple of `g`, so it lies in `K` and is a sum of `M` elements of `D`. Choose their representations one after another, each avoiding `E` and the elements already used. At most `Q` integers are ever avoided. So `w` is a sum of at most `g₀ + 2(r+1)M` distinct elements of `A`.

### Step 3: conclusion

Let `A` have order at most `h ≥ 1` and a finite restricted order. It is locally complete by (CYZ, Theorem 2). By (HHP), `R_h(A)` covers at least `c(h)q` residues modulo each `q`, so Step 2 gives `H = H(h)` such that `R_H(A)` covers every residue to every modulus. Apply (CYZ, Lemma 4) with `α = c(h)` and `b = H`; now `K` depends only on `h`. For large `n`, choose `E ⊆ A` with `|E| ≤ H` and `ΣE ≡ n - a (mod g)`. Then `n - ΣE ∈ R_K(A \ E)`, so `n ∈ R_{K+H}(A)`. Take `f(h) = K + H`. ∎

The hypothesis that a restricted order exists is needed: for `h ≥ 3`, Bateman's basis `{1} ∪ {x > 0 : h | x}` has order `h` and no restricted order.

## Theorem 2 (third question)

*Let `A` have order exactly `h ≥ 2`. Its restricted order is `h` if and only if all but finitely many integers of the form `a + a + s`, with `a ∈ A` and `s ∈ S_{h-2}(A)`, lie in `R_h(A)`.*

The restricted order is never less than the order, so equality means that `R_h(A)` contains all large integers. That gives one direction. Conversely, a large `n` is a sum of at most `h` elements of `A`. If they are distinct, `n ∈ R_h(A)`. If some `a` is repeated, then `n = a + a + s` with `s ∈ S_{h-2}(A)`, and the hypothesis applies. ∎

For `h = 2` the condition is that for all but finitely many `a ∈ A`, either `2a ∈ A` or `a` is the midpoint of two distinct elements of `A`. A basis of order `1` always has restricted order `1`.

**Scope.** Erdős and Graham ask for "necessary and sufficient conditions" without fixing their form. Theorem 2 is an equivalence that reduces the question to sums with a repeated term. It is not a condition on residues or density.

**Prior work.** Rahim Iqbal announced an earlier Lean proof of Theorem 1 and of the case `h = 2` of Theorem 2 (December 2026). That source code was not consulted, and no priority over it is claimed. The proofs in this note were developed with AI assistance (Claude).
