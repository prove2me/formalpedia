-- Prove2me | Theorems.hex_ea.hex_bc.Thm_FoundationsML_ModelSelection_hinge_phi_loss_pointwise_min
-- name    : FoundationsML.ModelSelection.hinge_phi_loss_pointwise_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:09:39.425379+00:00
-- url     : https://prove2.me/theorems/eabc3256-fc4e-5848-b3c3-e80ce2012da3
-- title:
--   Hinge loss: $\min_uL_\Phi(x,u)=2\min(\eta,1-\eta)$, attained at $u=\pm1$
-- statement:
--   The minimal pointwise hinge loss is twice the pointwise Bayes error (Section 4.7).
--
--   Let $\Phi(u)=\max(0,1+u)$ be the hinge loss and $\eta\in[0,1]$ (the value $\eta(x)$ of the conditional label probability at a point $x$). Then:
--
--   1. for every $u\in\mathbb R$, $$L_\Phi(x,u)=\eta\max(0,1-u)+(1-\eta)\max(0,1+u)\ \ge\ 2\min(\eta,1-\eta);$$
--   2. the bound is attained at some $u\in\{+1,-1\}$; namely $u=-1$ if $\eta\le1-\eta$, and $u=+1$ otherwise.
--
--   Thus the hinge $\Phi$-Bayes solution is $h^*_\Phi(x)=\pm1$, with the sign of $h^*(x)=\eta(x)-\frac12$ (as Proposition 4.6 predicts), and $L_\Phi(x,h^*_\Phi(x))=2\min(\eta(x),1-\eta(x))$. Integrating, $\mathcal L^*_\Phi=2\,\mathbb E[\min(\eta,1-\eta)]=2R^*$ (see `bayes_score_optimal`), so $\mathcal L^*_\Phi\ne R^*$ unless $R^*=0$. This complements `hinge_phi_bayes_loss_ne_bayes_error` on the claim "$\mathcal L^*_\Phi=R^*$" in Proposition 4.6. It is also the computation behind the hinge-loss case $s=1$, $c=\frac12$ of Theorem 4.7, $|h^*(x)|\le\frac12[L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))]$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Proposition 4.6 (p. 75) and the hinge-loss example after Theorem 4.7 (p. 77)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The Φ-Bayes solution of the hinge loss (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.7, pp. 75-77): for `Φ(u) = max(0, 1 + u)` and
`η ∈ [0,1]`, `min_u L_Φ(x,u) = 2 min(η, 1 − η)`, attained at `u = sign(η − 1/2) ∈ {±1}`.
Consequently `L*_Φ = 2 R*` for the hinge loss. -/
theorem hinge_phi_loss_pointwise_min (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∀ u : ℝ, 2 * min η (1 - η) ≤ η * max 0 (1 + -u) + (1 - η) * max 0 (1 + u)) ∧
      ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
        η * max 0 (1 + -u) + (1 - η) * max 0 (1 + u) = 2 * min η (1 - η) := by sorry

end FoundationsML.ModelSelection
