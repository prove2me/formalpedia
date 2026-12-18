-- Prove2me | Theorems.hex_fa.hex_45.Thm_FrictionAuction_lemma_7_3
-- name    : FrictionAuction.lemma_7_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:35:01.083493+00:00
-- url     : https://prove2.me/theorems/fa459eb2-4ece-54fb-9317-a62a123b9f02
-- title:
--   Lemma 7.3 — χ_{X*} is the unique minimal minimizer of the unperturbed dual L₀
-- statement:
--   Let $p\in\mathbb R^M_+$ and $X^*$ the minimal maximally over-demanded set at $p$. Then $z^0:=\chi_{X^*}$ is the unique minimal optimal solution of $\min_{z\in\mathbb R^M_+}L_0(z)$, where $L_0(z)=\sum_{i\in N}\max_{x_i\in P(\check\rho_i)}\sum_{j\in M}(1-z_j)x_{ij}+\sum_{j\in M}s_jz_j$ (23): $L_0(\chi_{X^*})\le L_0(z)$ for all $z\in\mathbb R^M_+$, and $\chi_{X^*}\le z$ for every optimal $z\in\mathbb R^M_+$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Lemma 7.3, p. 27

import Mathlib
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2
import Definitions.hex_b4.hex_8c.Def_FrictionAuction_Lyapunov

namespace FrictionAuction

/-- **Lemma 7.3** (Oki and Sato, arXiv:2604.10563v3, Lemma 7.3, p. 27). Let `p ∈ ℝ^M_+` and `X*`
the minimal maximally over-demanded set at `p`. Then `z⁰ := χ_{X*}` is the unique minimal optimal
solution of `min_{z ∈ ℝ^M_+} L₀(z)`, where
`L₀(z) = ∑_i max_{x_i ∈ P(ρ̌_i)} ∑_j (1 − z_j) x_ij + ∑_j s_j z_j` (23).

**Formalization Note.** "Unique minimal optimal solution": `χ_{X*}` is feasible, optimal, and
`≤` every optimal solution. `P(ρ̌_i) = P(ρ̌_i(·; p))` is the integral polymatroid of
Definition 2.3. -/
theorem lemma_7_3 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs) :
    (∀ z : M → ℝ, (∀ j, 0 ≤ z j) → l0Obj mk p (chiR Xs) ≤ l0Obj mk p z) ∧
      ∀ z : M → ℝ, (∀ j, 0 ≤ z j) → (∀ z' : M → ℝ, (∀ j, 0 ≤ z' j) → l0Obj mk p z ≤ l0Obj mk p z') →
        chiR Xs ≤ z := by sorry

end FrictionAuction
