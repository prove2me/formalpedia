-- Prove2me | Theorems.hex_eb.hex_42.Thm_LaborFisherCE_theorem_1
-- name    : LaborFisherCE.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:35.250796+00:00
-- url     : https://prove2.me/theorems/eb42051d-0f04-5899-b121-a7908c409556
-- title:
--   Theorem 1 — every KKT point of (Primal EG) is a competitive equilibrium for C¹ concave/convex 1-homogeneous (dis)utilities (corrected: ∂x_iℓ)
-- statement:
--   Let a labor market with general utilities $u_i$ and disutilities $d_j$ satisfy the standing assumptions, and assume:
--   1. every $u_i$ is continuously differentiable, concave and 1-homogeneous;
--   2. every $d_j$ is continuously differentiable, convex and 1-homogeneous;
--   3. for every task $\ell$ there is a user $i$ with $\partial u_i(z)/\partial z_\ell>0$ at every $z\ge0$.
--
--   Then for every KKT point $(\bar u,\bar d,\bar x,\bar y)$ of (Primal EG) with multipliers $(\bar\beta,\bar\alpha,\bar p)$ (conditions 1–7 of p. 29), $(\bar p,\bar x,\bar y)$ is a competitive equilibrium.
--
--   Differences from the source:
--   - correction: ∂u_i(x_i)/∂x_ij > 0 in hypothesis 3 → ∂u_i(z)/∂z_ℓ > 0, for each task ℓ; reason: typo: the hypothesis is quantified 'for each ℓ ∈ [k]' and j is a worker index. Excluded cases: none
--   - reading: hypothesis 3 'there exists at least one i ∈ [n] such that … > 0 for any x_i ≥ 0, for each ℓ ∈ [k]' (scope of 'for each ℓ' ambiguous) → ∀ ℓ, ∃ i, ∀ z ≥ 0, ∂u_i(z)/∂z_ℓ > 0; reason: the proof uses, for each task ℓ, one user i with p̄_ℓ ≥ β̄_i ∂u_i/∂x_iℓ > 0 (PDF 29), the same shape as Assumption 3 ('for any ℓ ∈ [k], there is at least one i ∈ [n]', PDF 23); the reading ∃ i ∀ ℓ implies this hypothesis, so the Lean statement specializes to either reading
--   - reading: u_i, d_j continuously differentiable; concave/convex, 1-homogeneous (functions of the bundle x_i ∈ ℝ^k_+) → ContDiff ℝ 1 on ℝ^k; ConcaveOn/ConvexOn ℝ^k_+; f(tz) = t f(z) for z ∈ ℝ^k_+, t > 0; reason: the KKT conditions use partial derivatives at bundles on the boundary of ℝ^k_+, so differentiability there is required; a C¹ function on ℝ^k_+ (continuous derivative up to the boundary) extends to a C¹ function on ℝ^k with the same values and derivatives on ℝ^k_+ (Whitney extension for closed convex sets), so the class of (dis)utilities is unchanged
--   - encoding: ∂u_i(x̄_i)/∂x_iℓ → partialAt (M.u i) (x i) ℓ = fderiv ℝ (M.u i) (x i) (Pi.single ℓ 1); reason: the partial derivative of a differentiable function
--   - reading: every KKT point 'corresponds to' a CE → (p̄, x̄, ȳ) is a competitive equilibrium; reason: what the proof establishes (PDF 29)
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 1, p. 10

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_f2.hex_a9.Def_LaborFisherCE_PrimalEG

/-!
# Theorem 1 — every KKT point of (Primal EG) is a competitive equilibrium

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 1, p. 10 (restated and
proved in Appendix C.1, pp. 28–29).

**Formalization Note.**
* General (dis)utility functions `u_i, d_j : ℝ^k → ℝ` (`Market`). "Continuously
  differentiable" is `ContDiff ℝ 1` on `ℝ^k`: the KKT conditions use the partial derivatives at
  bundles `x̄_i ≥ 0`, including boundary ones, so the functions are differentiable at every
  point of the closed orthant; a function `C¹` on an open neighbourhood of `ℝ^k_+` agrees with a
  `C¹` function on `ℝ^k` near `ℝ^k_+` (smooth cut-off), with the same values and derivatives
  there. Concavity, convexity and 1-homogeneity are required on `ℝ^k_+`, the agents' domain.
  Linear (dis)utilities satisfy all of these.
* Hypothesis 3 prints `∂u_i(x_i)/∂x_ij`; the index is `ℓ` ("for each `ℓ ∈ [k]`"): for each task
  `ℓ` some user has `∂u_i(z)/∂z_ℓ > 0` at every `z ≥ 0`.
* "Corresponds to a competitive equilibrium": the proof shows that `(p̄, x̄, ȳ)` is a competitive
  equilibrium, which is the conclusion. The theorem is one-directional, as printed.
* Hypotheses also include the standing assumptions (`B_i, E_j > 0`, `Σ B = Σ E`; pp. 8–9).
-/

namespace LaborFisherCE

/-- **Theorem 1** (arXiv:2606.15060v1, p. 10): if every `u_i` is continuously differentiable,
concave and 1-homogeneous, every `d_j` continuously differentiable, convex and 1-homogeneous, and
for every task `ℓ` some user `i` has `∂u_i(z)/∂z_ℓ > 0` at every `z ≥ 0`, then for every KKT point
`(ū, d̄, x̄, ȳ)` of (Primal EG) with multipliers `(β̄, ᾱ, p̄)`, `(p̄, x̄, ȳ)` is a competitive
equilibrium. -/
theorem theorem_1 {n m k : ℕ} (M : Market n m k) (hM : M.Standing)
    (hu : ∀ i, ContDiff ℝ 1 (M.u i) ∧ ConcaveOn ℝ (orthant k) (M.u i) ∧ IsOneHomogeneous (M.u i))
    (hd : ∀ j, ContDiff ℝ 1 (M.d j) ∧ ConvexOn ℝ (orthant k) (M.d j) ∧ IsOneHomogeneous (M.d j))
    (h3 : ∀ ℓ, ∃ i, ∀ z ∈ orthant k, 0 < partialAt (M.u i) z ℓ)
    (ub : Fin n → ℝ) (db : Fin m → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ)
    (β : Fin n → ℝ) (α : Fin m → ℝ) (p : Fin k → ℝ)
    (hKKT : M.PrimalEGKKT ub db x y β α p) :
    M.IsCE p x y := by sorry

end LaborFisherCE
