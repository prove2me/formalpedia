-- Prove2me | Theorems.hex_f1.hex_7d.Thm_OptCorrEqEFG_P3_support_reduce
-- name    : OptCorrEqEFG.P3.support_reduce
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:01:59.152037+00:00
-- url     : https://prove2.me/theorems/f17d50b9-1b2d-59ee-894d-17498d92db98
-- title:
--   Carathéodory support reduction for correlation plans
-- statement:
--   **Support reduction (Carathéodory).** Let $S$ be a finite set of pure strategy profiles, $C$ a finite index set, and $A:C\times S\to\mathbb R$ a family of $|C|$ linear functionals on distributions over $S$, $\mu\mapsto \sum_{\sigma\in S}\mu(\sigma)A(c,\sigma)$. For every probability distribution $\mu$ on $S$ there is a probability distribution $\mu'$ on $S$ with
--
--   $$
--   |\operatorname{supp}\mu'|\le |C|+1 \qquad\text{and}\qquad \sum_{\sigma\in S}\mu'(\sigma)A(c,\sigma)=\sum_{\sigma\in S}\mu(\sigma)A(c,\sigma)\quad\text{for all } c\in C.
--   $$
--
--   This is the step of the NP-membership proofs of Cheval et al. where an arbitrary correlation plan is replaced by one of polynomial support having the same values of the polynomially many quantities (realization probabilities, objective) that the threshold and incentive constraints depend on: the image of the simplex $\Delta(S)$ under the linear map $\mu\mapsto(\sum_\sigma\mu(\sigma)A(c,\sigma))_{c}$ is the convex hull of the images of the vertices, and Carathéodory's theorem in $\mathbb R^{C}$ gives a convex combination of at most $|C|+1$ of them.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 4.1, p. 15 ("We use Carathéodory's theorem to argue that there is always a small-size optimality candidate set"), also p. 16 (NFCCE, EFCCE, AFCE, AFCCE)

import Mathlib

set_option autoImplicit false

theorem OptCorrEqEFG.P3.support_reduce {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] (A : C → S → ℝ)
    (μ : S → ℝ) (h0 : ∀ σ, 0 ≤ μ σ) (h1 : ∑ σ, μ σ = 1) :
    ∃ μ' : S → ℝ, (∀ σ, 0 ≤ μ' σ) ∧ ∑ σ, μ' σ = 1 ∧
      (Finset.univ.filter fun σ => μ' σ ≠ 0).card ≤ Fintype.card C + 1 ∧
      ∀ c, ∑ σ, μ' σ * A c σ = ∑ σ, μ σ * A c σ := by sorry
