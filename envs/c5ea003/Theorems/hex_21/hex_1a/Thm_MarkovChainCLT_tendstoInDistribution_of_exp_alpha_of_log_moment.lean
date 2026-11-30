-- Prove2me | Theorems.hex_21.hex_1a.Thm_MarkovChainCLT_tendstoInDistribution_of_exp_alpha_of_log_moment
-- name    : MarkovChainCLT.tendstoInDistribution_of_exp_alpha_of_log_moment
-- status  : Proved
-- author  : @evgeth
-- created : 2026-09-04T23:43:27.095125+00:00
-- url     : https://prove2.me/theorems/211a82b0-820b-4112-8eec-4bb96e011212
-- title:
--   Distributional limit for an exponentially strongly mixing sequence with a $Y^2\log^+|Y|$ moment
-- statement:
--   Let $Y=(Y_n)_{n\ge 0}$ be a measurable, centered, strictly stationary real-valued sequence on a probability space $(\Omega,\mathcal F,P)$ with exponentially decaying strong mixing coefficients, $\alpha(n)\le c\,a^n$ for some $0\le a<1$, and with $E[Y_0^2\log^+|Y_0|]<\infty$. Assume also that the positive-lag autocovariance series $\sum_{k\ge 1}E[Y_0Y_k]$ is absolutely convergent, and define
--
--   $$
--   \sigma^2=E[Y_0^2]+2\sum_{k\ge 1}E[Y_0Y_k].
--   $$
--
--   If $\sigma^2>0$, then the normalized partial sums obey
--
--   $$
--   \frac{1}{\sqrt n}\sum_{i=0}^{n-1}Y_i\xrightarrow{d}N(0,\sigma^2).
--   $$
--
--   This isolates the blocking and distributional-limit component of the Doukhan–Massart–Rio central limit theorem (Jones, Theorem 6), after covariance convergence has been established separately.
--
--   **Formalization Note** Convergence is weak convergence of the laws under the common probability measure $P$; the Gaussian variance is represented by the nonnegative-real coercion of $\sigma^2$, which equals $\sigma^2$ under the positivity hypothesis.
-- source:
--   G. L. Jones, "On the Markov Chain Central Limit Theorem", Probability Surveys 1 (2004) 299-320, https://arxiv.org/abs/math/0409112, Theorem 6 (arXiv v2 p. 11); original: P. Doukhan, P. Massart and E. Rio, The functional central limit theorem for strongly mixing processes, Ann. Inst. H. Poincaré Probab. Statist. 30 (1994) 63-82 (special case)

import Definitions.hex_11.hex_fa.Def_MixingCoefficients
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

/-- The blocking/limit component of the Doukhan–Massart–Rio CLT, after covariance
summability has been isolated. -/
theorem MarkovChainCLT.tendstoInDistribution_of_exp_alpha_of_log_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hY : ∀ n, Measurable (Y n)) (hstat : IsStrictlyStationary P Y)
    (hcent : ∫ ω, Y 0 ω ∂P = 0)
    (c a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hα : ∀ n, alphaMixingCoef P Y n ≤ c * a ^ n)
    (hmom : Integrable (fun ω => (Y 0 ω) ^ 2 * Real.posLog |Y 0 ω|) P)
    (hsum : Summable (fun k : ℕ => ∫ ω, Y 0 ω * Y (k + 1) ω ∂P))
    (hvar : 0 < seqAsymptoticVariance P Y) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (seqAsymptoticVariance P Y).toNNReal) := by sorry
