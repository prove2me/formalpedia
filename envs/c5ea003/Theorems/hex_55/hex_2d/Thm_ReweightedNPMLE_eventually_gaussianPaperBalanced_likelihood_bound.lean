-- Prove2me | Theorems.hex_55.hex_2d.Thm_ReweightedNPMLE_eventually_gaussianPaperBalanced_likelihood_bound
-- name    : ReweightedNPMLE.eventually_gaussianPaperBalanced_likelihood_bound
-- status  : Proved
-- author  : @Hansheng Jiang
-- created : 2026-11-26T03:46:30.60626+00:00
-- url     : https://prove2.me/theorems/552db677-3e0a-50c5-b194-4bec8442dc39
-- title:
--   The balanced-regime likelihood loss has an explicit inverse-logarithmic bound
-- statement:
--   Put \(a_n=\log n/\log\log n\),
--   \(r_{d,n}=a_n^d\), and \(\bar r_{d,n}=r_{d,n}+\log n\). For \(C>0\), write \(L_C(n)=\lceil Ca_n\rceil_+\) and
--   \(R_{d,C,n}=1+\binom{L_C(n)+d}{d}\). Fix \(d\ge0,C>0,b\ge0\), and put
--   \(q_n=(b+2)\log n\), \(\alpha_{d,n}=\bar r_{d,n}\log n\).
--   For all sufficiently large integers \(n\),
--   \[
--   \frac{10^7(R_{d,C,n}+q_n)}{\alpha_{d,n}}
--   \le\frac{10^7\bigl(1+(4C+1)^d+(b+4)\bigr)}{\log n}.
--   \]
-- source:
--   https://github.com/hanshengjiang/reweighted-npmle-lean/blob/5af8d16822c5a8a3f032b13eb95daea40f307484/ReweightedNPMLE/GaussianPaperScales.lean#L355-L372

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact
import Definitions.hex_c0.hex_02.Def_ReweightedNPMLE_CompactConvexHull
import Definitions.hex_fb.hex_38.Def_ReweightedNPMLE_DirichletIndependence
import Definitions.hex_04.hex_a6.Def_ReweightedNPMLE_EuclideanLocationNet
import Definitions.hex_31.hex_61.Def_ReweightedNPMLE_ExtremeSupport
import Definitions.hex_1d.hex_98.Def_ReweightedNPMLE_FiniteOptimizerFiber
import Definitions.hex_9f.hex_9b.Def_ReweightedNPMLE_FittedContact
import Definitions.hex_61.hex_70.Def_ReweightedNPMLE_FittedEnvelope
import Definitions.hex_19.hex_a7.Def_ReweightedNPMLE_FittedGeometry
import Definitions.hex_06.hex_aa.Def_ReweightedNPMLE_FittedHessian
import Definitions.hex_48.hex_65.Def_ReweightedNPMLE_FittedLocalization
import Definitions.hex_a6.hex_4b.Def_ReweightedNPMLE_FittedRegularity
import Definitions.hex_c0.hex_d7.Def_ReweightedNPMLE_FullEffectiveDimension
import Definitions.hex_da.hex_19.Def_ReweightedNPMLE_GammaEffectiveEvent
import Definitions.hex_7d.hex_b2.Def_ReweightedNPMLE_Gaussian
import Definitions.hex_5e.hex_36.Def_ReweightedNPMLE_GaussianFiniteNet
import Definitions.hex_ca.hex_61.Def_ReweightedNPMLE_GaussianMixtureHellinger
import Definitions.hex_21.hex_df.Def_ReweightedNPMLE_GaussianMixtureMeasure
import Definitions.hex_38.hex_30.Def_ReweightedNPMLE_GaussianNearMLE
import Definitions.hex_ea.hex_af.Def_ReweightedNPMLE_GaussianNearMLERate
import Definitions.hex_f4.hex_e4.Def_ReweightedNPMLE_GaussianPaperScales
import Definitions.hex_63.hex_7c.Def_ReweightedNPMLE_GaussianRadius
import Definitions.hex_52.hex_84.Def_ReweightedNPMLE_GaussianStructural
import Definitions.hex_1a.hex_ec.Def_ReweightedNPMLE_GaussianWidth
import Definitions.hex_32.hex_db.Def_ReweightedNPMLE_Hellinger
import Definitions.hex_4c.hex_54.Def_ReweightedNPMLE_MeasureExtremeSupport
import Definitions.hex_d9.hex_14.Def_ReweightedNPMLE_MeasureFiberPerturbation
import Definitions.hex_04.hex_69.Def_ReweightedNPMLE_PolynomialMoments
import Definitions.hex_a2.hex_c8.Def_ReweightedNPMLE_ProbabilityFiberGeometry
import Definitions.hex_a5.hex_f9.Def_ReweightedNPMLE_ProbabilityOptimizerFiber
import Definitions.hex_8c.hex_56.Def_ReweightedNPMLE_SimplexGrid
import Definitions.hex_00.hex_6c.Def_ReweightedNPMLE_SupportSensitivity
import Definitions.hex_96.hex_fb.Def_ReweightedNPMLE_Weights

/-!
# Eventual scales for Gaussian exact regularization

The paper's logarithmic effective dimension, balanced Gamma shape, Taylor
rank, and remainder conditions are consequences, rather than assumptions.
Only eventual statements are used: the definitions at small sample sizes
are irrelevant.
-/

open Set Filter MeasureTheory
open scoped Topology BigOperators

open ReweightedNPMLE

theorem ReweightedNPMLE.eventually_gaussianPaperBalanced_likelihood_bound (d : ℕ) {C b : ℝ}
    (hC : 0 < C) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop,
      10000000 * ((gaussianPaperStructuralRank d C n : ℝ) +
        gaussianPaperStructuralTail b n) / gaussianPaperBalancedShape d n ≤
      (10000000 * (1 + (4 * C + 1) ^ d + (b + 4))) / Real.log n := by sorry
