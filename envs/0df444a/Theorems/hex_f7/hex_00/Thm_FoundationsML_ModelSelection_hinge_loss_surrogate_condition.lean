-- Prove2me | Theorems.hex_f7.hex_00.Thm_FoundationsML_ModelSelection_hinge_loss_surrogate_condition
-- name    : FoundationsML.ModelSelection.hinge_loss_surrogate_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:13:26.009437+00:00
-- url     : https://prove2.me/theorems/f700c602-8944-4d0b-bd40-f5d3c902912e
-- title:
--   Hinge loss satisfies Theorem 4.7's condition with $s=1$, $c=1/2$
-- statement:
--   The hinge loss satisfies the hypothesis of Theorem 4.7 with $s=1$ and $c=\tfrac12$.
--
--   Let $\Phi(u)=\max(0,1+u)$. Fix a point $x$ with conditional label probability $\eta(x)\in[0,1]$, let $h^*(x)=\eta(x)-\tfrac12$, and let $u\in\mathbb R$ minimize the pointwise hinge loss
--   $$L_\Phi(x,v)=\eta(x)\max(0,1-v)+(1-\eta(x))\max(0,1+v)$$
--   over $v\in\mathbb R$. Then
--   $$|h^*(x)|^1\le\Big(\frac12\Big)^1\Big[L_\Phi(x,0)-L_\Phi(x,u)\Big].$$
--
--   This is the first item of the list after Theorem 4.7 ("Hinge loss, where $\Phi(u)=\max(0,1+u)$, with $s=1$ and $c=\tfrac12$"). With Theorem 4.7, it gives $R(h)-R^*\le L_\Phi(h)-L^*_\Phi$ for the hinge loss used by support vector machines.
--
--   **Formalization Note.** The exponents are real powers (`rpow`), matching the hypothesis `hbound` of `convex_surrogate_bound_v2` with $s=1$, $c=\tfrac12$. A real minimizer always exists for the hinge loss (for instance $v=\operatorname{sign}(h^*(x))$).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, list after the proof of Theorem 4.7 (hinge loss, s = 1, c = 1/2), p. 77

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- The hinge loss `Φ(u) = max(0, 1 + u)` satisfies the assumption of Theorem 4.7 with `s = 1`
and `c = 1/2` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 77): `|h*(x)| ≤ (1/2) (L_Φ(x,0) − L_Φ(x,h*_Φ(x)))` for every minimizer `h*_Φ(x)`. -/
theorem hinge_loss_surrogate_condition {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => max 0 (1 + t)) x u ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x v) :
    |BayesScore η x| ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) *
      (PhiLossPointwise η (fun t => max 0 (1 + t)) x 0 -
        PhiLossPointwise η (fun t => max 0 (1 + t)) x u) := by sorry

end FoundationsML.ModelSelection
