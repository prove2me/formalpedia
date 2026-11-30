-- Prove2me | Theorems.hex_e6.hex_9c.Thm_FoundationsML_ModelSelection_squared_hinge_loss_surrogate_condition
-- name    : FoundationsML.ModelSelection.squared_hinge_loss_surrogate_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:31:01.991894+00:00
-- url     : https://prove2.me/theorems/e69cb28d-4bdc-4e6e-86e5-ee9838e867c2
-- title:
--   Squared hinge loss satisfies Theorem 4.7's condition with $s=2$, $c=1/2$ (Exercise 4.3)
-- statement:
--   The squared hinge loss satisfies the hypothesis of Theorem 4.7 with $s=2$ and $c=\tfrac12$ (Exercise 4.3, pointwise part).
--
--   Let $\Phi(u)=\max(0,1+u)^2$. Fix a point $x$ with conditional label probability $\eta(x)\in[0,1]$, let $h^*(x)=\eta(x)-\tfrac12$, and let $u\in\mathbb R$ minimize the pointwise squared hinge loss
--   $$L_\Phi(x,v)=\eta(x)\max(0,1-v)^2+(1-\eta(x))\max(0,1+v)^2$$
--   over $v\in\mathbb R$. Then
--   $$|h^*(x)|^2\le\Big(\frac12\Big)^2\Big[L_\Phi(x,0)-L_\Phi(x,u)\Big].$$
--
--   Together with Theorem 4.7, this gives the excess-error bound of Exercise 4.3, $R(h)-R^*\le[L_\Phi(h)-L^*_\Phi]^{1/2}$.
--
--   **Formalization Note.** The exponents are real powers (`rpow`), matching the hypothesis `hbound` of Theorem 4.7 with $s=2$, $c=\tfrac12$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.9, Exercise 4.3, p. 78 (squared hinge loss, s = 2, c = 1/2)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- Exercise 4.3 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 78), pointwise part: the squared hinge loss `Φ(u) = max(0, 1 + u)^2` satisfies the
assumption of Theorem 4.7 with `s = 2` and `c = 1/2` for every minimizer of the pointwise Φ-loss. -/
theorem squared_hinge_loss_surrogate_condition {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u ≤
      PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℝ) *
      (PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x 0 -
        PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u) := by sorry

end FoundationsML.ModelSelection
