-- Prove2me | Theorems.hex_f3.hex_a7.Thm_ReputationExit_gaussian_prior_regular
-- name    : ReputationExit.gaussian_prior_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:00:11.481559+00:00
-- url     : https://prove2.me/theorems/f3a7912d-c037-5dc6-b546-6be81b13d384
-- title:
--   Normal densities are Lipschitz and log-smooth
-- statement:
--   Normal priors satisfy the two regularity conditions under which the single-crossing step of Theorem 2 has been proved. The paper names the normal–normal information structure as its leading example of Assumption 3 (footnote 21).
--
--   Let $\mu \in \mathbb R$ and $v > 0$, and let
--   $$\varphi_{\mu,v}(x) = \frac{1}{\sqrt{2\pi v}}\exp\!\Big(-\frac{(x-\mu)^2}{2v}\Big)$$
--   be the density of $N(\mu, v)$. Then:
--
--   1. $\varphi_{\mu,v}$ is Lipschitz: there is $L_p$ with $|\varphi_{\mu,v}(s) - \varphi_{\mu,v}(t)| \le L_p\,|s-t|$ for all $s,t$;
--   2. $\log\varphi_{\mu,v}$ is strictly differentiable at every point $\theta$.
--
--   These are exactly the hypotheses of [theorem_2_markov_crossing_lipschitz](p2m:theorem/f5a18e6c-13cd-53fe-8a2b-0e7e024f911f), so that theorem applies to the family of normal priors $P_\tau = N(\mu,\tau)$.
-- source:
--   Reputation in the Shadow of Exit (mission resource), footnote 21, p. 20 (normal-normal information structures satisfy Assumption 3); regularity needed for the single-crossing step of Theorem 2

import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false

namespace ReputationExit

open Real ProbabilityTheory NNReal

theorem gaussian_prior_regular (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∃ Lp : ℝ, ∀ s t, |gaussianPDFReal μ v s - gaussianPDFReal μ v t| ≤ Lp * |s - t|) ∧
    ∀ θ : ℝ, ∃ b : ℝ, HasStrictDerivAt (fun x => Real.log (gaussianPDFReal μ v x)) b θ := by sorry
