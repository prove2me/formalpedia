-- Prove2me | Theorems.hex_e6.hex_6b.Thm_OAI_Computability_NearSquareRoot_FixedLayer_walshSource_sparse_q684
-- name    : OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T04:59:19.06648+00:00
-- url     : https://prove2.me/theorems/e66b4514-95ad-575e-bb14-62fcb00a7aac
-- title:
--   OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse` of [lean/OAI/Computability/NearSquareRoot/FixedLayerWalshSource.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/FixedLayerWalshSource.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.FixedLayer`, with `open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking`, `open FixedLayerTickets ShortFourier.BatchWord`, `open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode`, `open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch`, `open EffectiveBoundedTask CommonRegisters GeneratorSyntax`):
--
--   ```lean
--   theorem walshSource_sparse_q684 {J : Type} (j : P) (row : J → WalshRowInput n hv dir j)
--       {ρ B c H Q : ℝ} {L S : ℕ → ℝ} {q K : ℕ}
--       (hr : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hS : ∀ w,0 ≤ S w)
--       (hH : 0 ≤ H) (hQ : 0 ≤ Q)
--       (raw : let a := (dimensions (r j)).1
--         let hw : 0 < (dimensions (r j)).2 := (sel j).wide.trans' (by decide)
--         Runs (piece j)
--           (fun v : PhysicalWalshNode.Admitted hw (sel j).plan => pieceTimeBound (a+1) (sel j).plan.calls ρ B L S v.val.shape)
--           (fun v => pieceSpaceBound (a+1) c S v.val.shape)
--           (rawInput hw (sel j).plan) (rawOutput hw (sel j).plan))
--       (route : PositionRunsAt (router j) ρ K)
--       (large : ∀ i,walshTemplateCut K (r j) ≤ addressBits (n j (row i).val.instanceIndex))
--       (overhead : ∀ i,let k := addressBits (n j (row i).val.instanceIndex)
--         0 ≤ L (componentBits k) ∧ L (componentBits k) ≤ H*(1+Real.log (2+k)))
--       (setup : ∀ i,let k := addressBits (n j (row i).val.instanceIndex)
--         S (componentBits k) ≤ Q*(k+1:ℝ)^q) :
--       Runs (walshSource r router piece j)
--         (fun i => Pieces.sparseTime ρ (addressBits (n j (row i).val.instanceIndex)))
--         (fun i => Pieces.sparseSpace (addressBits (n j (row i).val.instanceIndex)))
--         (fun i => walshRawArgument n hv dir j (row i)) (fun i => walshRawReply r sel n hv dir j (row i))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.KernelPass.Plan.calls` and `OAI.Computability.NearSquareRoot.SynchronizedLayers.Kind` (definitions bundle `OAIQ684N001` of this split); `OAI.Computability.NearSquareRoot.DigitPacking.addressBits` and `OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.Raw` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.sparseSpace` and `OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.sparseTime` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs` and `OAI.Computability.NearSquareRoot.FixedCandidate.Directory` (definitions bundle `OAIQ684N008` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalshNode.withinWidth` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.FixedLayer.walshTemplateCut`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.Admitted`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.Invocation`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.pieceSpaceBound`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.pieceTimeBound`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.rawInput`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.rawOutput` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.dimensions` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.NearSquareRoot.FixedLayer.HasKind`, `OAI.Computability.NearSquareRoot.FixedLayer.RowInput`, `OAI.Computability.NearSquareRoot.FixedLayer.WalshRowInput` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.Selected` (definitions bundle `OAIQ684N020` of this split); `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.PositionRunsAt` (definitions bundle `OAIQ684N023` of this split); `OAI.Computability.NearSquareRoot.FixedLayer.walshRawArgument` and `OAI.Computability.NearSquareRoot.FixedLayer.walshRawReply` (definitions bundle `OAIQ684N026` of this split); `OAI.Computability.NearSquareRoot.FixedLayer.walshSource` (definitions bundle `OAIQ684N028` of this split); `OAI.Computability.IntegerMultiplication.Code.Cmd` (the published bundle `Def_OAIQ684E000`); `OAI.Computability.NearSquareRoot.FixedPoint.componentBits` (the published bundle `Def_OAIQ684E002`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/FixedLayerWalshSource.lean (declaration OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_b6.hex_78.Def_OAIQ684N028

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open FixedLayerTickets ShortFourier.BatchWord
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

variable {P : Type} {I : P → Type}
  (r : P → Raw) {num den : P → ℕ} (sel : ∀ j, Selected (num j) (den j) (r j))
  (router piece : P → Cmd) (n : ∀ j,I j → ℕ) (hv : ∀ j i,Directory (n j i))
  (dir : ∀ j,I j → Bool)

theorem walshSource_sparse_q684 {J : Type} (j : P) (row : J → WalshRowInput n hv dir j)
    {ρ B c H Q : ℝ} {L S : ℕ → ℝ} {q K : ℕ}
    (hr : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hS : ∀ w,0 ≤ S w)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    (raw : let a := (dimensions (r j)).1
      let hw : 0 < (dimensions (r j)).2 := (sel j).wide.trans' (by decide)
      Runs (piece j)
        (fun v : PhysicalWalshNode.Admitted hw (sel j).plan => pieceTimeBound (a+1) (sel j).plan.calls ρ B L S v.val.shape)
        (fun v => pieceSpaceBound (a+1) c S v.val.shape)
        (rawInput hw (sel j).plan) (rawOutput hw (sel j).plan))
    (route : PositionRunsAt (router j) ρ K)
    (large : ∀ i,walshTemplateCut K (r j) ≤ addressBits (n j (row i).val.instanceIndex))
    (overhead : ∀ i,let k := addressBits (n j (row i).val.instanceIndex)
      0 ≤ L (componentBits k) ∧ L (componentBits k) ≤ H*(1+Real.log (2+k)))
    (setup : ∀ i,let k := addressBits (n j (row i).val.instanceIndex)
      S (componentBits k) ≤ Q*(k+1:ℝ)^q) :
    Runs (walshSource r router piece j)
      (fun i => Pieces.sparseTime ρ (addressBits (n j (row i).val.instanceIndex)))
      (fun i => Pieces.sparseSpace (addressBits (n j (row i).val.instanceIndex)))
      (fun i => walshRawArgument n hv dir j (row i)) (fun i => walshRawReply r sel n hv dir j (row i)) := by
  sorry

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end
