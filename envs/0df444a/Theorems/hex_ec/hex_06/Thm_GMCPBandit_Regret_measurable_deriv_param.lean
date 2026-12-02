-- Prove2me | Theorems.hex_ec.hex_06.Thm_GMCPBandit_Regret_measurable_deriv_param
-- name    : GMCPBandit.Regret.measurable_deriv_param
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:03:27.374161+00:00
-- url     : https://prove2.me/theorems/ec06dfd3-5d2d-5f0f-a66a-3f2cbd7c2f3e
-- title:
--   Measurability of $(a,\eta)\mapsto\partial_\eta\Phi(a,\eta)$ for a jointly measurable family of differentiable functions
-- statement:
--   Let $(\alpha,\mathcal F)$ be a measurable space and $\Phi:\alpha\times\mathbb R\to\mathbb R$ a jointly measurable function such that for every $a\in\alpha$ the map $\eta\mapsto\Phi(a,\eta)$ is differentiable on $\mathbb R$. Then the partial derivative
--   $$(a,\eta)\longmapsto\frac{\partial\Phi}{\partial\eta}(a,\eta)$$
--   is a measurable function on $\alpha\times\mathbb R$.
--
--   Unlike the standard measurability results for parametric derivatives, no continuity in the parameter $a$ is assumed. This is the situation of the GLM density $g(r\mid\eta)$ of the paper, which is only jointly measurable in $(r,\eta)$ but smooth in $\eta$. The lemma makes $f'(r\mid\eta)$, $f''(r\mid\eta)$, … measurable, so that expectations such as $\mathbb E[f'(R\mid x^\top\beta)]$ and the expected Hessian of A.4 are well defined.
--
--   **Formalization Note** `deriv` is the derivative in $\eta$; the result is stated for functions $\alpha\to\mathbb R\to\mathbb R$ via `Function.uncurry`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. 9 (A.4–A.5) and ec10 (EC.63): expectations of f', f'' require measurability of the derivatives of η ↦ f(r|η); standard difference-quotient argument

import Mathlib

open MeasureTheory Filter Topology

namespace GMCPBandit.Regret

/-- If `Φ : α → ℝ → ℝ` is jointly measurable and every `Φ a` is differentiable, then
`(a, η) ↦ (Φ a)'(η)` is measurable (no continuity in `a` is needed). -/
theorem measurable_deriv_param {α : Type*} [MeasurableSpace α] (Φ : α → ℝ → ℝ)
    (hΦ : Measurable (Function.uncurry Φ)) (hd : ∀ a, Differentiable ℝ (Φ a)) :
    Measurable (fun p : α × ℝ => deriv (Φ p.1) p.2) := by sorry

end GMCPBandit.Regret
