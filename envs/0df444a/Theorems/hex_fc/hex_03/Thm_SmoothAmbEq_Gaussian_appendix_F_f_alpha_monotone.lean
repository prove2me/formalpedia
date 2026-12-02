-- Prove2me | Theorems.hex_fc.hex_03.Thm_SmoothAmbEq_Gaussian_appendix_F_f_alpha_monotone
-- name    : SmoothAmbEq.Gaussian.appendix_F_f_alpha_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:27:01.046715+00:00
-- url     : https://prove2.me/theorems/fc03c4f7-4264-527c-a9a3-ffa4d05bfda1
-- title:
--   $\alpha\mapsto e^{-x}(1+(1-\alpha)x)^{\alpha/(1-\alpha)}$ is continuous and strictly increasing on $(-\infty,0]$
-- statement:
--   For $\alpha\le 0$ let
--   $$f_\alpha(x)=e^{-x}\big(1+(1-\alpha)x\big)^{\frac{\alpha}{1-\alpha}},\qquad x\in(0,\infty),$$
--   as in the proof of Proposition 5.4.
--
--   **Claim.** For every fixed $x\in(0,\infty)$, the map $\alpha\mapsto f_\alpha(x)$ is continuous and strictly increasing on $(-\infty,0]$.
--
--   Since $T_\alpha=(T+\sigma_0^{-2}\sigma^2)\int_0^\infty f_\alpha(x)\,dx$, this is the pointwise input that makes $T_\alpha$ continuous and strictly increasing in $\alpha$ on $(-\infty,0]$. That monotonicity yields the unique root $\alpha^*$ of equation (5.17) and the dichotomy $T_\alpha>T$ for $\alpha\in(\alpha^*,0)$, $T_\alpha<T$ for $\alpha<\alpha^*$.
--
--   **Formalization Note** The power is the real power `Real.rpow`; for $\alpha\le0$ and $x>0$ its base $1+(1-\alpha)x$ is at least $1$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4), case α < 0: 'For every x ∈ (0,∞), {f_α(x)} is continuous and strictly increasing w.r.t. α on (−∞,0]'

import Mathlib

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), case `α < 0`: for every `x > 0`,
`f_α(x) = e^{-x}(1 + (1 - α)x)^{α/(1-α)}` is continuous and strictly increasing in `α` on `(-∞, 0]`. -/
theorem appendix_F_f_alpha_monotone (x : ℝ) (hx : 0 < x) :
    StrictMonoOn (fun α : ℝ => Real.exp (-x) * (1 + (1 - α) * x) ^ (α / (1 - α))) (Iic 0) ∧
    ContinuousOn (fun α : ℝ => Real.exp (-x) * (1 + (1 - α) * x) ^ (α / (1 - α))) (Iic 0) := by
  sorry

end SmoothAmbEq.Gaussian
