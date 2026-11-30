-- Prove2me | Theorems.hex_e1.hex_e3.Thm_FoundationsML_ModelSelection_subgradient_monotone
-- name    : FoundationsML.ModelSelection.subgradient_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:41.488019+00:00
-- url     : https://prove2.me/theorems/e1e33afa-67f5-5eb1-a74e-9df1ebfd1dfb
-- title:
--   Subgradients are monotone: $u_1<u_2,\ v_i\in\partial\Phi(u_i)\Rightarrow v_1\le v_2$
-- statement:
--   Subgradients are monotone (proof of Proposition 4.6).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ and let $u_1<u_2$ be real numbers. Suppose $v_1$ is a subgradient of $\Phi$ at $u_1$ and $v_2$ is a subgradient of $\Phi$ at $u_2$, that is,
--   $$\Phi(w)\ge\Phi(u_1)+v_1(w-u_1)\quad\text{and}\quad\Phi(w)\ge\Phi(u_2)+v_2(w-u_2)\qquad\text{for all }w\in\mathbb R.$$
--   Then
--   $$v_1\le v_2.$$
--
--   This property is established in the proof of Proposition 4.6 and is used there to compare the subgradients $v_1\in\partial\Phi(-u^*)$ and $v_2\in\partial\Phi(u^*)$ in the optimality condition (4.11), showing that the $\Phi$-Bayes solution $h^*_\Phi(x)$ has the same sign as the Bayes scoring function $h^*(x)$.
--
--   **Formalization Note.** Subgradients are expressed directly by the defining inequalities; no convexity assumption is needed for this implication.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Proposition 4.6, p. 76 ("We first show that for any u1,u2 in R with u1 < u2, and any two choices of the subgradients ... we have v1 <= v2")

import Mathlib

namespace FoundationsML.ModelSelection

/-- Monotonicity of subgradients, the auxiliary property in the proof of Proposition 4.6
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 76):
if `u₁ < u₂`, `v₁ ∈ ∂Φ(u₁)` and `v₂ ∈ ∂Φ(u₂)`, then `v₁ ≤ v₂`. -/
theorem subgradient_monotone (Φ : ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) (hu : u₁ < u₂)
    (hv₁ : ∀ w, Φ u₁ + v₁ * (w - u₁) ≤ Φ w) (hv₂ : ∀ w, Φ u₂ + v₂ * (w - u₂) ≤ Φ w) :
    v₁ ≤ v₂ := by sorry

end FoundationsML.ModelSelection
