-- Prove2me | Theorems.hex_8f.hex_11.Thm_ReweightedNPMLE_gaussian_exact_regularization_joint_balanced_explicit
-- name    : ReweightedNPMLE.gaussian_exact_regularization_joint_balanced_explicit
-- status  : Proved
-- author  : @Hansheng Jiang
-- created : 2026-11-26T03:51:15.233397+00:00
-- url     : https://prove2.me/theorems/8f11ed7a-b327-515d-af52-17911c94bc8e
-- title:
--   Joint exact regularization with separate explicit constants
-- statement:
--   Let $d\ge1$, $S,b\ge0$, and let nonempty compact $K\subset\mathbb R^d$ lie in the radius-$S$ ball. Put $\ell_n=\log n/\log\log n$, $\bar r_n=\ell_n^d+\log n$, $\alpha_n=\bar r_n\log n$, $B=10^7(1+161^d+b+4)$, $T_n=S+\sqrt{2d(b+4)\log n}$, and $a_n=2\sqrt{b+4}/\sqrt{\bar r_n}$. Put $A_d=17(d+1)(1025^d+1)$, $D_{d,b}=22+4(A_d+b+4)$, and $\rho_{d,n}=(\log n)^{d+1}/[n(\log\log n)^d]$. For all sufficiently large $n$, uniformly over $G_*\in\mathcal P(K)$, iid observations from $f_{G_*}$ and independent $\operatorname{Gamma}(\alpha_n,\alpha_n)$ weights admit a Borel good event with $$\Pr(\mathrm{bad})\le(4d+5)n^{-(b+2)}.$$ On that event, all weights are positive and within $a_n$ of one, and the weighted likelihood over all $\mathcal P(K)$ has a unique optimizer $\widehat G$ with finite support size at most $B\bar r_n$. For every ordinary optimizer $G_0$, the total ordinary likelihood loss $\sum_i\log f_{G_0}(x_i)-\sum_i\log f_{\widehat G}(x_i)$ lies in $[0,B/\log n]$ and $\sum_i[\log(f_{\widehat G}(x_i)/f_{G_0}(x_i))]^2\le B/\log n$. Moreover $\int(\sqrt{f_{\widehat G}}-\sqrt{f_{G_*}})^2\le D_{d,b}\rho_{d,n}$.
-- source:
--   https://github.com/hanshengjiang/reweighted-npmle-lean/blob/5af8d16822c5a8a3f032b13eb95daea40f307484/ReweightedNPMLE/GaussianJointTheorems.lean#L62-L140

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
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
import Mathlib.Analysis.InnerProductSpace.LinearMap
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
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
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
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Definitions.hex_c0.hex_02.Def_ReweightedNPMLE_CompactConvexHull
import Definitions.hex_d5.hex_ab.Def_ReweightedNPMLE_CompactOptimizerEvents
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
import Definitions.hex_3e.hex_2a.Def_ReweightedNPMLE_GaussianExactRegularization
import Definitions.hex_5e.hex_36.Def_ReweightedNPMLE_GaussianFiniteNet
import Definitions.hex_1b.hex_1b.Def_ReweightedNPMLE_GaussianGenericity
import Definitions.hex_ab.hex_16.Def_ReweightedNPMLE_GaussianIncidence
import Definitions.hex_cf.hex_be.Def_ReweightedNPMLE_GaussianJointEvents
import Definitions.hex_c5.hex_47.Def_ReweightedNPMLE_GaussianJointTheorems
import Definitions.hex_ca.hex_61.Def_ReweightedNPMLE_GaussianMixtureHellinger
import Definitions.hex_21.hex_df.Def_ReweightedNPMLE_GaussianMixtureMeasure
import Definitions.hex_38.hex_30.Def_ReweightedNPMLE_GaussianNearMLE
import Definitions.hex_ea.hex_af.Def_ReweightedNPMLE_GaussianNearMLERate
import Definitions.hex_f4.hex_e4.Def_ReweightedNPMLE_GaussianPaperScales
import Definitions.hex_63.hex_7c.Def_ReweightedNPMLE_GaussianRadius
import Definitions.hex_b1.hex_75.Def_ReweightedNPMLE_GaussianSampling
import Definitions.hex_52.hex_84.Def_ReweightedNPMLE_GaussianStructural
import Definitions.hex_1a.hex_ec.Def_ReweightedNPMLE_GaussianWidth
import Definitions.hex_32.hex_db.Def_ReweightedNPMLE_Hellinger
import Definitions.hex_66.hex_58.Def_ReweightedNPMLE_IncidenceJacobian
import Definitions.hex_4c.hex_54.Def_ReweightedNPMLE_MeasureExtremeSupport
import Definitions.hex_d9.hex_14.Def_ReweightedNPMLE_MeasureFiberPerturbation
import Definitions.hex_04.hex_69.Def_ReweightedNPMLE_PolynomialMoments
import Definitions.hex_a2.hex_c8.Def_ReweightedNPMLE_ProbabilityFiberGeometry
import Definitions.hex_a5.hex_f9.Def_ReweightedNPMLE_ProbabilityOptimizerFiber
import Definitions.hex_8c.hex_56.Def_ReweightedNPMLE_SimplexGrid
import Definitions.hex_ad.hex_04.Def_ReweightedNPMLE_SmallSupportProbability
import Definitions.hex_00.hex_6c.Def_ReweightedNPMLE_SupportSensitivity
import Definitions.hex_96.hex_fb.Def_ReweightedNPMLE_Weights

/-!
# Exact regularization on one joint probability event

The experiment is the independent product of the actual iid Gaussian-mixture
sample law and the Gamma weight law. A measurable hull of the uniform near-MLE
risk exception suffices: no measurable choice of an optimizing mixing law is
assumed.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

open ReweightedNPMLE

theorem ReweightedNPMLE.gaussian_exact_regularization_joint_balanced_explicit
    {d : ℕ} (hd : 0 < d) (K : Set (Point d))
    (hKcompact : IsCompact K) (hKnonempty : K.Nonempty)
    {S b : ℝ} (hS : 0 ≤ S) (hb : 0 ≤ b) (hKbound : ∀ u ∈ K, ‖u‖ ≤ S) :
    ∀ᶠ n : ℕ in atTop, ∀ Gstar : ProbabilityMeasure K,
      ∃ G : Set (GaussianDataWeight d n), MeasurableSet G ∧
        (gaussianDataWeightMeasure Gstar n (gaussianPaperBalancedShape d n)).real Gᶜ ≤
          (4 * (d : ℝ) + 5) * (n : ℝ) ^ (-(b + 2)) ∧
        ∀ p ∈ G,
          (∀ i, |p.2 i - 1| ≤ (2 * Real.sqrt (b + 4)) /
            Real.sqrt (gaussianPaperAugmentedDimension d n)) ∧ p.2 ∈ positiveVectors n ∧
          ∃ μ : ProbabilityMeasure K,
            gaussianProbabilityOptimizerSet (fun a : K ↦ (a : Point d)) p = {μ} ∧
            (μ : Measure K).support.Finite ∧ ((μ : Measure K).support.ncard : ℝ) ≤
              gaussianPaperSupportConstant d 40 b * gaussianPaperAugmentedDimension d n ∧
            (∀ μ₀ ∈ gaussianProbabilityOptimizerSet (fun a : K ↦ (a : Point d)) (p.1, 1),
              0 ≤ gaussianOrdinaryLikelihoodGap (fun a : K ↦ (a : Point d)) (p, (μ, μ₀)) ∧
              gaussianOrdinaryLikelihoodGap (fun a : K ↦ (a : Point d)) (p, (μ, μ₀)) ≤
                gaussianPaperSupportConstant d 40 b / Real.log n ∧
              gaussianSquaredLogRatioGap (fun a : K ↦ (a : Point d)) (p, (μ, μ₀)) ≤
                gaussianPaperSupportConstant d 40 b / Real.log n) ∧
            hellingerSq volume (compactGaussianMixtureDensity μ)
              (compactGaussianMixtureDensity Gstar) ≤
                gaussianPaperRateConstant d b * gaussianPaperLogScale n ^ d * Real.log n / n := by sorry
