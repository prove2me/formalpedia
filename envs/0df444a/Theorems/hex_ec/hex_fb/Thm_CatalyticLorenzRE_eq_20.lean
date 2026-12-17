-- Prove2me | Theorems.hex_ec.hex_fb.Thm_CatalyticLorenzRE_eq_20
-- name    : CatalyticLorenzRE.eq_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:45.440956+00:00
-- url     : https://prove2.me/theorems/ecfba990-98db-5b8f-9af6-cab5eabcc43f
-- title:
--   Eq. (20) — 𝔻(A) = 𝔾[h_A] with 𝔾 pointwise monotone and uniformly continuous on sectors
-- statement:
--   **Eq. (20).** Let $\mathbb D_{\rm cl}$ satisfy the hypotheses of Theorem 4 (monotone under classical relative majorization, Lorenz continuous) and let $\mathbb D$ be a QLD extension of it. There is a functional $\mathbb G$ on admissible curves, pointwise monotone ($h\ge k$ on $[0,\infty)$ implies $\mathbb G[h]\ge\mathbb G[k]$) and uniformly continuous in $\|\cdot\|_\infty$ on each fixed upper-threshold sector, with $\mathbb D(A)=\mathbb G[h_A]$ for every pair $A$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: 𝔾 defined on admissible curves h : [0,∞) → [0,1] → `G : (ℝ → ℝ) → ℝ`, its properties stated only for admissible inputs (`IsRegularCurveFun`); reason: only values on admissible curves enter; two admissible functions equal on [0,∞) have equal 𝔾 by pointwise monotonicity
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eq. (20), p. 4

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eq. (20)** (arXiv:2607.01712v4, Eq. (20), p. 4). For a classical divergence `𝔻_cl` as in
Theorem 4 and a QLD extension `𝔻`, there is a functional `𝔾` on admissible curves, pointwise
monotone and uniformly continuous on each fixed upper-threshold sector, with `𝔻(A) = 𝔾[h_A]` for
every pair `A`. -/
theorem eq_20 (Dcl : CPair → ℝ) (hmono : ClassRelMajMono Dcl) (hcont : LorenzCont Dcl)
    (D : Pair → ℝ) (hD : IsQLD D) (hext : Extends D Dcl) :
    ∃ G : (ℝ → ℝ) → ℝ, IsRegularCurveFun G ∧ Represents D G := by sorry

end CatalyticLorenzRE
