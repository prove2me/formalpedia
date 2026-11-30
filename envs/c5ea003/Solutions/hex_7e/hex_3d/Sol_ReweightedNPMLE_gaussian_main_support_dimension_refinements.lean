-- Prove2me | solution 1 for ReweightedNPMLE.gaussian_main_support_dimension_refinements
-- status  : ACCEPTED   (prove)
-- author  : @Hansheng Jiang
-- created : 2026-11-26T04:24:04.699306+00:00
-- url     : https://prove2.me/submissions/5c3e9f75-ac39-4968-bd25-dce74ed1de6c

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
import Definitions.hex_56.hex_17.Def_ReweightedNPMLE_GaussianMainTheorem
import Definitions.hex_ca.hex_61.Def_ReweightedNPMLE_GaussianMixtureHellinger
import Definitions.hex_21.hex_df.Def_ReweightedNPMLE_GaussianMixtureMeasure
import Definitions.hex_38.hex_30.Def_ReweightedNPMLE_GaussianNearMLE
import Definitions.hex_ea.hex_af.Def_ReweightedNPMLE_GaussianNearMLERate
import Definitions.hex_f4.hex_e4.Def_ReweightedNPMLE_GaussianPaperScales
import Definitions.hex_63.hex_7c.Def_ReweightedNPMLE_GaussianRadius
import Definitions.hex_b1.hex_75.Def_ReweightedNPMLE_GaussianSampling
import Definitions.hex_52.hex_84.Def_ReweightedNPMLE_GaussianStructural
import Definitions.hex_c4.hex_c2.Def_ReweightedNPMLE_GaussianSupportRefinements
import Definitions.hex_41.hex_b5.Def_ReweightedNPMLE_GaussianTinyJoint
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
import Theorems.hex_ab.hex_9f.Thm_ReweightedNPMLE_eventually_gaussianPaperAugmentedDimension_le_twice_effective
import Theorems.hex_2e.hex_02.Thm_ReweightedNPMLE_eventually_gaussianPaperLogScale_nonneg_le_log
import Theorems.hex_96.hex_9e.Thm_ReweightedNPMLE_gaussian_exact_regularization_main

-- Inline helpers preserved from ReweightedNPMLE.GaussianPaperScales.
section
/-!
# Eventual scales for Gaussian exact regularization

The paper's logarithmic effective dimension, balanced Gamma shape, Taylor
rank, and remainder conditions are consequences, rather than assumptions.
Only eventual statements are used: the definitions at small sample sizes
are irrelevant.
-/

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ReweightedNPMLE





















































theorem eventually_gaussianPaperAugmentedDimension_one_le_twice_log :
    ∀ᶠ n : ℕ in atTop, gaussianPaperAugmentedDimension 1 n ≤ 2 * Real.log n := by
  filter_upwards [eventually_gaussianPaperLogScale_nonneg_le_log] with n hs
  dsimp [gaussianPaperAugmentedDimension, gaussianPaperEffectiveDimension]
  rw [pow_one]
  linarith [hs.2]



end ReweightedNPMLE
end

-- Inline helpers preserved from ReweightedNPMLE.GaussianSupportRefinements.
section
/-! # Dimension refinements in the main theorem

The actual unique mixing-law support has order `log n` in dimension one
and order `(log n / log log n)^d` in every dimension at least two.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace ReweightedNPMLE



theorem eventually_gaussianPaperAugmentedDimension_le_twice_supportOrder
    {d : ℕ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      gaussianPaperAugmentedDimension d n ≤ 2 * gaussianPaperSupportOrder d n := by
  by_cases hd1 : d = 1
  · subst d
    simpa only [gaussianPaperSupportOrder, if_pos rfl] using
      eventually_gaussianPaperAugmentedDimension_one_le_twice_log
  · simpa only [gaussianPaperSupportOrder, if_neg hd1] using
      eventually_gaussianPaperAugmentedDimension_le_twice_effective (show 2 ≤ d by omega)



end ReweightedNPMLE
end

/-! # Dimension refinements in the main theorem

The actual unique mixing-law support has order `log n` in dimension one
and order `(log n / log log n)^d` in every dimension at least two.
-/

open Set Filter MeasureTheory
open scoped Topology

open ReweightedNPMLE
open ReweightedNPMLE in
theorem solution
    {d : ℕ} (hd : 0 < d) (K : Set (Point d))
    (hKcompact : IsCompact K) (hKnonempty : K.Nonempty)
    {S b : ℝ} (hS : 0 ≤ S) (hb : 0 < b) (hKbound : ∀ u ∈ K, ‖u‖ ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ Gstar : ProbabilityMeasure K,
      ∃ G : Set (GaussianDataWeight d n), MeasurableSet G ∧
        (gaussianDataWeightMeasure Gstar n (gaussianPaperBalancedShape d n)).real Gᶜ ≤
          C * (n : ℝ) ^ (-b) ∧
        ∀ p ∈ G, ∃ μ : ProbabilityMeasure K,
          gaussianProbabilityOptimizerSet (fun a : K ↦ (a : Point d)) p = {μ} ∧
          (μ : Measure K).support.Finite ∧
          ((μ : Measure K).support.ncard : ℝ) ≤ C * gaussianPaperSupportOrder d n := by
  obtain ⟨C₀, hC₀, hmain⟩ := gaussian_exact_regularization_main hd K hKcompact hKnonempty hS hb hKbound
  refine ⟨2 * C₀, by positivity, ?_⟩
  filter_upwards [hmain, eventually_gaussianPaperAugmentedDimension_le_twice_supportOrder hd]
    with n hn horder
  intro Gstar
  obtain ⟨G, hG, hfail, hgood⟩ := hn Gstar
  refine ⟨G, hG, hfail.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ 2 * C₀)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro p hp
    obtain ⟨_, _, μ, hμ, hfin, hcard, _, _⟩ := hgood p hp
    refine ⟨μ, hμ, hfin, hcard.trans ?_⟩
    convert mul_le_mul_of_nonneg_left horder hC₀.le using 1 <;> ring
