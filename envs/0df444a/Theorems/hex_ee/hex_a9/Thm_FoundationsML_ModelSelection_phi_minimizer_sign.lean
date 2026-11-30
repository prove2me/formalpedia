-- Prove2me | Theorems.hex_ee.hex_a9.Thm_FoundationsML_ModelSelection_phi_minimizer_sign
-- name    : FoundationsML.ModelSelection.phi_minimizer_sign
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:35:58.213053+00:00
-- url     : https://prove2.me/theorems/eea98ce5-5f41-4b24-960c-e7b7fc95426d
-- title:
--   Sign of the $\Phi$-loss minimizer matches the Bayes score (Proposition 4.6)
-- statement:
--   The minimizer of a convex surrogate loss induces the Bayes classifier (Proposition 4.6, pointwise form).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and differentiable at $0$ with $\Phi'(0)>0$. Fix a point $x$ with conditional label probability $\eta(x)\in[0,1]$, let $h^*(x)=\eta(x)-\tfrac12$ be the Bayes score, and let $u\in\mathbb R$ minimize the pointwise $\Phi$-loss
--   $$L_\Phi(x,v)=\eta(x)\,\Phi(-v)+(1-\eta(x))\,\Phi(v)$$
--   over $v\in\mathbb R$. Then
--
--   1. if $h^*(x)>0$, then $u>0$;
--   2. if $h^*(x)<0$, then $u<0$;
--   3. if $u=0$, then $h^*(x)=0$.
--
--   Consequently $u$ and $h^*(x)$ induce the same label at every point with $h^*(x)\ne0$. With the book's choice $h^*_\Phi(x)=0$ when $\eta(x)=\tfrac12$, this gives the equivalences $h^*_\Phi(x)>0\iff h^*(x)>0$ and $h^*_\Phi(x)=0\iff h^*(x)=0$ of Proposition 4.6. That choice is needed: for the hinge loss $\Phi(v)=\max(0,1+v)$ and $\eta(x)=\tfrac12$, every $u\in[-1,1]$ is a minimizer.
--
--   **Formalization Note.** The minimizer is real-valued, so the book's extended choices $h^*_\Phi(x)=\pm\infty$ at $\eta(x)\in\{0,1\}$ are not covered. When a real minimizer exists at such points, it has the correct sign by items 1 and 2. Monotonicity of $\Phi$, assumed in the book, is not needed. $\Phi'(0)=d>0$ is expressed as `HasDerivAt Φ d 0` with `0 < d`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Proposition 4.6 and its proof, pp. 75-76 (pointwise, real-valued minimizer)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- Proposition 4.6 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 75), pointwise, for a real-valued minimizer `u` of the Φ-loss `v ↦ L_Φ(x, v)`: if `Φ` is
convex and differentiable at `0` with `Φ'(0) > 0`, then `u` has the sign of the Bayes score
`h*(x) = η(x) − 1/2` whenever `h*(x) ≠ 0`, and `u = 0` forces `h*(x) = 0`. -/
theorem phi_minimizer_sign {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (d : ℝ) (hΦdiff : HasDerivAt Φ d 0) (hd : 0 < d) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1)
    (u : ℝ) (hmin : ∀ v, PhiLossPointwise η Φ x u ≤ PhiLossPointwise η Φ x v) :
    (0 < BayesScore η x → 0 < u) ∧ (BayesScore η x < 0 → u < 0) ∧
      (u = 0 → BayesScore η x = 0) := by sorry

end FoundationsML.ModelSelection
