-- Prove2me | Theorems.hex_f4.hex_4d.Thm_OAI_Analysis_PDE_Concentration_packet_combined_energy_local_weak_bound
-- name    : OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T13:25:32.838829+00:00
-- url     : https://prove2.me/theorems/f44d14b0-0aa9-5a19-9306-18eabbbda8e3
-- title:
--   OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound: intermediate lemma from OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound` of [lean/OAI/Analysis/PDE/Concentration/Packet/LocalPropagation.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Concentration/Packet/LocalPropagation.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Analysis.PDE.Concentration`, with `open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet`, `open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore`, `open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder`):
--
--   ```lean
--   theorem packet_combined_energy_local_weak_bound {d m k : ℕ} {ι : Type*} [Fintype ι]
--       (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
--       (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
--       (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
--       (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
--       (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
--         (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
--       {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
--       (hu : PacketLocalSmooth d a u)
--       (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
--       (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
--         (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
--           (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
--       (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
--         OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
--           (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ) =
--             lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
--       {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
--       (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧
--           ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 →
--         u x = 0 ∧
--           ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
--             physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
--           ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G)
--       {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
--       (hηpos : ∀ z, 0 ≤ η z)
--       (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
--       (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam
--         (physicalLatticeEnergyCell R a) (physicalLatticeCurrent R h a κ cR cI v)
--           (fun y => lam * physicalBackground d y) u z) ≤
--         |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
--           ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Analysis.PDE.Dirichlet.quaternionGradient` (definitions bundle `OAIQ538LSB006` of this split); `OAI.LinearAlgebra.Moore.complexify`, `OAI.LinearAlgebra.Moore.mooreDet`, `OAI.Analysis.Calculus.Current.SpatialSpace`, `OAI.Analysis.Calculus.Quaternion.threeSlots`, `OAI.Analysis.PDE.Concentration.physicalBackground`, `OAI.Analysis.PDE.Concentration.physicalCellLatticeMap`, `OAI.Analysis.PDE.Concentration.physicalLatticeCurrent`, `OAI.Analysis.PDE.Dirichlet.CoordinateSpace`, `OAI.Analysis.PDE.Dirichlet.quaternionHessian` and `OAI.Analysis.PDE.Green.energyComplexTime` (definitions bundle `OAIQ538LSB012` of this split); `OAI.Analysis.PDE.Concentration.PacketLocalSmooth`, `OAI.Analysis.PDE.Concentration.packetSpatialFrequency`, `OAI.Analysis.PDE.Concentration.physicalCellPeriod`, `OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell`, `OAI.Analysis.PDE.Green.fullPhysicalProjection`, `OAI.Analysis.PDE.Green.physicalCutoffConstant`, `OAI.Analysis.PDE.Green.physicalFullDefining`, `OAI.Analysis.PDE.Green.physicalPropagationDomain` and `OAI.Analysis.PDE.Green.setFiberCombinedEnergy` (definitions bundle `OAIQ538LSB014` of this split).
--
--   **Used by.** The proof of `OAI.Analysis.PDE.Concentration.packet_restricted_bound_from_solution` of this split imports it.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/PDE/Concentration/Packet/LocalPropagation.lean (declaration OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound)

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006

section

attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem packet_combined_energy_local_weak_bound {d m k : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hu : PacketLocalSmooth d a u)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam
      (physicalLatticeEnergyCell R a) (physicalLatticeCurrent R h a κ cR cI v)
        (fun y => lam * physicalBackground d y) u z) ≤
      |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  sorry

end OAI.Analysis.PDE.Concentration
end
end
