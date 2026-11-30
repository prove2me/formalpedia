-- Prove2me | Theorems.hex_dd.hex_cf.Thm_FoundationsML_ModelSelection_phi_loss_pointwise_monotone_of_eta_zero_one
-- name    : FoundationsML.ModelSelection.phi_loss_pointwise_monotone_of_eta_zero_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:14:34.66513+00:00
-- url     : https://prove2.me/theorems/ddcf709a-4df1-5527-b0f3-30e056a7fd98
-- title:
--   $\eta(x)=0$: $L_\Phi(x,\cdot)=\Phi$ non-decreasing; $\eta(x)=1$: $L_\Phi(x,\cdot)$ non-increasing
-- statement:
--   The degenerate cases $\eta(x)\in\{0,1\}$ of the $\Phi$-Bayes solution (Section 4.7, p. 75).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be non-decreasing and consider the pointwise $\Phi$-loss $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$ at a point $x$.
--
--   1. If $\eta(x)=0$, then $L_\Phi(x,u)=\Phi(u)$ for all $u$, and $u\mapsto L_\Phi(x,u)$ is non-decreasing.
--   2. If $\eta(x)=1$, then $L_\Phi(x,u)=\Phi(-u)$ for all $u$, and $u\mapsto L_\Phi(x,u)$ is non-increasing.
--
--   This justifies the choices made in the book when defining the $\Phi$-Bayes solution $h^*_\Phi(x)=\operatorname{argmin}_{u\in[-\infty,+\infty]}L_\Phi(x,u)$: "When $\eta(x)=0$, $h^*_\Phi(x)$ is a minimizer of $u\mapsto\Phi(u)$ and since $\Phi$ is non-decreasing, we can choose $h^*_\Phi(x)=-\infty$ in that case. Similarly, when $\eta(x)=1$, we can choose $h^*_\Phi(x)=+\infty$." In the proof of Proposition 4.6 these choices give $h^*_\Phi(x)$ the same sign as $h^*(x)=\eta(x)-\frac12=\mp\frac12$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 75, definition of h*_Phi ('When eta(x) = 0 ... we can choose h*_Phi(x) = -infinity ... when eta(x) = 1, we can choose h*_Phi(x) = +infinity')

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- The cases `η(x) ∈ {0, 1}` in the definition of the Φ-Bayes solution (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 75): for
non-decreasing `Φ`, if `η(x) = 0` then `L_Φ(x,u) = Φ(u)` is non-decreasing in `u` (so one may
choose `h*_Φ(x) = −∞`), and if `η(x) = 1` then `L_Φ(x,u) = Φ(−u)` is non-increasing in `u`
(so one may choose `h*_Φ(x) = +∞`). -/
theorem phi_loss_pointwise_monotone_of_eta_zero_one {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦmono : Monotone Φ) (x : X) :
    (η x = 0 → Monotone (fun u => PhiLossPointwise η Φ x u) ∧
        ∀ u, PhiLossPointwise η Φ x u = Φ u) ∧
      (η x = 1 → Antitone (fun u => PhiLossPointwise η Φ x u) ∧
        ∀ u, PhiLossPointwise η Φ x u = Φ (-u)) := by sorry

end FoundationsML.ModelSelection
