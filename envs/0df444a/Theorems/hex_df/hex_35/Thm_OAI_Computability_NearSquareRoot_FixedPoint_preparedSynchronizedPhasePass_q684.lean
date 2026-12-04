-- Prove2me | Theorems.hex_df.hex_35.Thm_OAI_Computability_NearSquareRoot_FixedPoint_preparedSynchronizedPhasePass_q684
-- name    : OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T04:34:00.076657+00:00
-- url     : https://prove2.me/theorems/df35ad52-581b-5f23-9601-2837333f6b2b
-- title:
--   OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass` of [lean/OAI/Computability/NearSquareRoot/PrecisionGridPreparedPass.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/PrecisionGridPreparedPass.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.FixedPoint`, with `open IntegerMultiplication Code Strip Staff PhaseStream PhaseTable BoxFin SynchronizedBlocks ShortFourier`):
--
--   ```lean
--   theorem preparedSynchronizedPhasePass_q684 {I : Type} (s : Regime I) (k l : I → ℕ)
--       (b : I → List (ℕ × ℕ)) (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i)) (hd : ∀ i, 4 ≤ (b i).length)
--       (phase : ∀ i j, BlockAddress (BoxAxis (b i)) j → ℂ) (unit : ∀ i j a, ‖phase i j a‖ = 1)
--       (K : Realizes s k) (D : Realizes s (fun i => (b i).length/4))
--       (N : Realizes (signal _ D) (fun i : Across (fun t => (b t).length/4) => blockRadix (b i.1) i.2))
--       (prepared : Prepared (signal _ N) (fun t => 70 * guardedK (k t.1.1) + 3)
--         (fun t => phaseAtBlockRank (hb t.1.1) (phase t.1.1) t.1.2 t.2))
--       (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
--       (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ)^(13*k i)) :
--       ∃ (setup : I → ℕ) (out : (i : I) → Fin (2^k i) → Record (k i))
--         (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (phase i) z‖ = 1),
--         Dom s.scale setup ∧
--         Space.BoundedTask (fun i => setup i + (2^k i+1)*GridTask.recordCost (k i))
--           (fun i => setup i + (2^k i+1)*(k i+1))
--           (fun i => .fork (s.header i) (send (List.ofFn fun z => Dusk.mark (x i z))))
--           (fun i => .fork (s.header i) (send (List.ofFn fun z => Dusk.mark (out i z)))) ∧
--         ∀ i, ‖recordArray (out i) -
--           phaseLayerIsometry (blockCoefficient (hb i) (hd i) (phase i)) (hu i) (recordArray (x i))‖ ≤
--             1 / (2 : ℝ)^(50*k i)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Dusk.Pair` and `OAI.Computability.IntegerMultiplication.Dusk.mark` (definitions bundle `OAIQ684N000` of this split); `OAI.Computability.IntegerMultiplication.Staff.Across`, `OAI.Computability.IntegerMultiplication.Staff.Local`, `OAI.Computability.NearSquareRoot.BoxFin.blockRadix`, `OAI.Computability.NearSquareRoot.BoxShape.Valid`, `OAI.Computability.NearSquareRoot.GridTask.recordCost`, `OAI.Computability.NearSquareRoot.ShortFourier.BoxAxis` and `OAI.Computability.NearSquareRoot.SynchronizedBlocks.BlockAddress` (definitions bundle `OAIQ684N001` of this split); `OAI.Computability.NearSquareRoot.Space.BoundedTask` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.phaseLayerIsometry` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.IntegerMultiplication.Staff.signal` (definitions bundle `OAIQ684N006` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.Record` and `OAI.Computability.NearSquareRoot.PhaseTable.Prepared` (definitions bundle `OAIQ684N007` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.blockCoefficient` and `OAI.Computability.NearSquareRoot.FixedPoint.phaseAtBlockRank` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.FixedPoint.recordArray` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.IntegerMultiplication.Bits.Word`, `OAI.Computability.IntegerMultiplication.Code.Dom`, `OAI.Computability.IntegerMultiplication.Code.instCodecBool`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd`, `OAI.Computability.IntegerMultiplication.Code.Codec` and `OAI.Computability.IntegerMultiplication.Code.Tree` (the published bundle `Def_OAIQ684E000`); `OAI.Computability.NearSquareRoot.FixedPoint.componentBits` and `OAI.Computability.NearSquareRoot.FixedPoint.guardedK` (the published bundle `Def_OAIQ684E002`); `OAI.Computability.IntegerMultiplication.Staff.Realizes` and `OAI.Computability.IntegerMultiplication.Strip.Regime` (the published bundle `Def_OAIQ684E003`).
--
--   **Used by.** The proofs of `OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684` and `OAI_Computability_NearSquareRoot_FixedPoint_phaseTicketPass_q684` of this split import it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/PrecisionGridPreparedPass.lean (declaration OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_24.hex_6b.Def_OAIQ684N004
import Definitions.hex_ed.hex_c2.Def_OAIQ684N014

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Strip Staff PhaseStream PhaseTable BoxFin SynchronizedBlocks ShortFourier

theorem preparedSynchronizedPhasePass_q684 {I : Type} (s : Regime I) (k l : I → ℕ)
    (b : I → List (ℕ × ℕ)) (hb : ∀ i, BoxShape.Valid (k i) (l i) (b i)) (hd : ∀ i, 4 ≤ (b i).length)
    (phase : ∀ i j, BlockAddress (BoxAxis (b i)) j → ℂ) (unit : ∀ i j a, ‖phase i j a‖ = 1)
    (K : Realizes s k) (D : Realizes s (fun i => (b i).length/4))
    (N : Realizes (signal _ D) (fun i : Across (fun t => (b t).length/4) => blockRadix (b i.1) i.2))
    (prepared : Prepared (signal _ N) (fun t => 70 * guardedK (k t.1.1) + 3)
      (fun t => phaseAtBlockRank (hb t.1.1) (phase t.1.1) t.1.2 t.2))
    (x : (i : I) → Fin (2^k i) → Record (k i)) (hk : ∀ i, 1 ≤ k i)
    (hx : ∀ i, ‖recordArray (x i)‖ ≤ (2 : ℝ)^(13*k i)) :
    ∃ (setup : I → ℕ) (out : (i : I) → Fin (2^k i) → Record (k i))
      (hu : ∀ i z, ‖blockCoefficient (hb i) (hd i) (phase i) z‖ = 1),
      Dom s.scale setup ∧
      Space.BoundedTask (fun i => setup i + (2^k i+1)*GridTask.recordCost (k i))
        (fun i => setup i + (2^k i+1)*(k i+1))
        (fun i => .fork (s.header i) (send (List.ofFn fun z => Dusk.mark (x i z))))
        (fun i => .fork (s.header i) (send (List.ofFn fun z => Dusk.mark (out i z)))) ∧
      ∀ i, ‖recordArray (out i) -
        phaseLayerIsometry (blockCoefficient (hb i) (hd i) (phase i)) (hu i) (recordArray (x i))‖ ≤
          1 / (2 : ℝ)^(50*k i) := by
  sorry

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end
