-- Prove2me | Theorems.hex_79.hex_77.Thm_MarkovChainCLT_tendstoInDistribution_of_bounded_of_summable_alpha
-- name    : MarkovChainCLT.tendstoInDistribution_of_bounded_of_summable_alpha
-- status  : Proved
-- author  : @evgeth
-- created : 2026-09-04T23:22:10.29906+00:00
-- url     : https://prove2.me/theorems/7977befb-1218-4082-98a0-b9cd9c22eecb
-- title:
--   Distributional limit for a bounded strongly mixing stationary sequence
-- statement:
--   Let $Y=(Y_n)_{n\ge 0}$ be a measurable, centered, strictly stationary real-valued sequence on a probability space $(\Omega,\mathcal F,P)$, uniformly bounded by a constant $B$ almost surely at every time, with summable strong mixing coefficients $\sum_{n\ge 0}\alpha(n)<\infty$. Assume also that the positive-lag autocovariance series $\sum_{k\ge 1}E[Y_0Y_k]$ is absolutely convergent, and define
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
--   This isolates the blocking and distributional-limit component of the bounded case of the Ibragimov–Linnik central limit theorem (Jones, Theorem 5, condition 1), after covariance convergence has been established separately.
--
--   **Formalization Note** Convergence is weak convergence of the laws under the common probability measure $P$; the Gaussian variance is represented by the nonnegative-real coercion of $\sigma^2$, which equals $\sigma^2$ under the positivity hypothesis.
-- source:
--   G. L. Jones, "On the Markov Chain Central Limit Theorem", Probability Surveys 1 (2004) 299-320, https://arxiv.org/abs/math/0409112, Theorem 5, condition 1 (arXiv v2 p. 9); originals: I. A. Ibragimov, Theory Probab. Appl. 7 (1962); I. A. Ibragimov and Yu. V. Linnik, Independent and Stationary Sequences of Random Variables (1971), Ch. 18

import Definitions.hex_11.hex_fa.Def_MixingCoefficients
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

/-- The blocking/limit component of the Ibragimov–Linnik bounded-case CLT, after
covariance summability has been isolated. -/
theorem MarkovChainCLT.tendstoInDistribution_of_bounded_of_summable_alpha
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hY : ∀ n, Measurable (Y n)) (hstat : IsStrictlyStationary P Y)
    (hcent : ∫ ω, Y 0 ω ∂P = 0)
    (B : ℝ) (hB : ∀ n, ∀ᵐ ω ∂P, |Y n ω| < B)
    (hα : Summable (fun n => alphaMixingCoef P Y n))
    (hsum : Summable (fun k : ℕ => ∫ ω, Y 0 ω * Y (k + 1) ω ∂P))
    (hvar : 0 < seqAsymptoticVariance P Y) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)
      atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (seqAsymptoticVariance P Y).toNNReal) := by sorry
