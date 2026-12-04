-- Prove2me | Theorems.hex_fc.hex_5f.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlotCalendar_physical_group
-- name    : OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:47:36.852159+00:00
-- url     : https://prove2.me/theorems/fc5fefac-b2e0-5794-af54-4da47ce97ec9
-- title:
--   OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group` of [lean/OAI/Computability/VPVNP/CompressorShrinkSlotPhysicalGroup.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkSlotPhysicalGroup.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar`, with `open BurstRAM BlockPlanner Compression DescriptorSpace PhaseRecipe Schedule ShrinkBlockInputs`, `open ShrinkSlots SlotLevel`, `open scoped Fin.CommRing`):
--
--   ```lean
--   theorem physical_group (T : IncidenceDirectory w) (sel : SelectedScore.Selection B X)
--       (abs : Word w) (I : ShrinkABSliceRecipe.Inputs) (ref m : Memory w) (fuel : ℕ) (r : ShrinkOutput.TablesRun w)
--       (live : t < blocks) (sitesFit : X.positions ≤ positions) (room : endAddress L < 2^w)
--       (rows : m (pt).rows.val = (directoryRows L : Word w))
--       (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
--       (header : ShrinkHeaderReads.Header i X T (head 0) L first m) (oldRows : ℕ)
--       (currentHeads : PortRefresh.TraversalHeaders.HeadBank L old oldRows m)
--       (nextHeads : PortRefresh.TraversalHeaders.HeadBank L next (actualCount s) m)
--       (resident : ShrinkOutput.Resident B i X sel term step abs T (head 0) (head 2) m)
--       (run : ShrinkOutput.CompleteTables B i X (S.shrink i) sel term step abs (head 0)
--         I pub st ref (head 1) (head 2) (head 3) fuel m r)
--       (cap : ℕ) (clock : SourceOnline.scanCap A 49 ≤ cap) :
--       let Y := X.shrinkNext B.shrink (S.shrink i) sel
--       let raw := r.remainder.postWidths
--       let native := r.remainder.slots
--       let copies := CopyIncidence.reports Y (directory s h w) dst CopyIncidence.allColumns
--         (after raw (eventLog native.all))
--       ∃ ps : List (SourceOnline.Packet A w),
--         SourceOnline.Group A L base cap ((A).initial.length+t*(A).block.length+(W).before.length)
--           (directoryRows L) raw ps ∧
--         ps.map (fun p => p.stage.phase) = (W).indices ∧
--         ps.flatMap SourceWalk.Packet.reports = native.all++copies ∧
--         (dst).Represents Y (SourceOnline.post raw ps) ∧
--         ∀ x, (x < head 3 ∨ finish s h ≤ x) →
--           (x < incidenceStart L next ∨ incidenceStart L next+6*actualCount s ≤ x) →
--           SourceOnline.post raw ps x = raw x
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.VPVNP.BurstRAM.Memory`, `OAI.Computability.VPVNP.BurstRAM.Word`, `OAI.Computability.VPVNP.Compression.BlockSchedule`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.packingLaneBits`, `OAI.Computability.VPVNP.Compression.shrinkComparison`, `OAI.Computability.VPVNP.Compression.shrinkLoss`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Visit` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.VPVNP.CompressorRecords.CopyIncidence.allColumns`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.heads` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.actualCount` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.VPVNP.BurstRAM.Report`, `OAI.Computability.VPVNP.BurstRAM.after`, `OAI.Computability.VPVNP.BurstRAM.eventLog`, `OAI.Computability.VPVNP.Compression.State.positions`, `OAI.Computability.VPVNP.Compression.State.shrinkNext`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.directoryRows`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.endAddress`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.incidenceStart`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelStart`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelWords`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.catalog` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.size` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.Inputs`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.finish` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.levelShape` (definitions bundle `OAIQ684E004` of this split); `OAI.Computability.VPVNP.CompressorRecords.IncidenceDirectory`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.packedIncidence`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.tableBase`, `OAI.Computability.VPVNP.CompressorRecords.IncidenceDirectory.Represents`, `OAI.Computability.VPVNP.CompressorRecords.SelectedScore.Selection`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.termHead`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Window`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Window.indices` and `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalHeaders.HeadBank` (definitions bundle `OAIQ684E006` of this split); `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Packet`, `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Visit` and `OAI.Computability.VPVNP.CompressorRecords.SourceWalk.Packet` (definitions bundle `OAIQ684E007` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.Passes`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.Construction` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.Construction.all` (definitions bundle `OAIQ684E008` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockGroups.parts`, `OAI.Computability.VPVNP.CompressorRecords.CopyIncidence.reports`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderReads.Header`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.directory`, `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Group` and `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.post` (definitions bundle `OAIQ684E011` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.TablesRun` (definitions bundle `OAIQ684E012` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.layout`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.script`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.arity`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBlockInputs.a`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBlockInputs.b`, `OAI.Computability.VPVNP.CompressorRecords.Workspace.ports`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.Ports.data` and `OAI.Computability.VPVNP.CompressorRecords.Schedule.Ports` (definitions bundle `OAIQ684E029` of this split); `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.roleBase` and `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.scanCap` (definitions bundle `OAIQ684E031` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockGroups.shrink` (definitions bundle `OAIQ684E034` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.CompleteTables` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.Resident` (definitions bundle `OAIQ684E036` of this split).
--
--   **Used by.** The proof of `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.output` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkSlotPhysicalGroup.lean (declaration OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group)

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_4a.hex_0e.Def_OAIQ684E036

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner Compression DescriptorSpace PhaseRecipe Schedule ShrinkBlockInputs
open ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog A)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock A*t
local notation "old" => first+i.val
local notation "next" => first+(i.val+1)
local notation "st" => (levelStart L first : Word w)
local notation "head" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (head 0)
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "s" => levelShape (b := b i) X
local notation "h" => ShrinkOutput.heads s role (head 3)
local notation "dst" => packedIncidence L w next (actualCount s)
local notation "W" => BlockGroups.shrink B i 8

set_option maxHeartbeats 1500000 in
theorem physical_group (T : IncidenceDirectory w) (sel : SelectedScore.Selection B X)
    (abs : Word w) (I : ShrinkABSliceRecipe.Inputs) (ref m : Memory w) (fuel : ℕ) (r : ShrinkOutput.TablesRun w)
    (live : t < blocks) (sitesFit : X.positions ≤ positions) (room : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (header : ShrinkHeaderReads.Header i X T (head 0) L first m) (oldRows : ℕ)
    (currentHeads : PortRefresh.TraversalHeaders.HeadBank L old oldRows m)
    (nextHeads : PortRefresh.TraversalHeaders.HeadBank L next (actualCount s) m)
    (resident : ShrinkOutput.Resident B i X sel term step abs T (head 0) (head 2) m)
    (run : ShrinkOutput.CompleteTables B i X (S.shrink i) sel term step abs (head 0)
      I pub st ref (head 1) (head 2) (head 3) fuel m r)
    (cap : ℕ) (clock : SourceOnline.scanCap A 49 ≤ cap) :
    let Y := X.shrinkNext B.shrink (S.shrink i) sel
    let raw := r.remainder.postWidths
    let native := r.remainder.slots
    let copies := CopyIncidence.reports Y (directory s h w) dst CopyIncidence.allColumns
      (after raw (eventLog native.all))
    ∃ ps : List (SourceOnline.Packet A w),
      SourceOnline.Group A L base cap ((A).initial.length+t*(A).block.length+(W).before.length)
        (directoryRows L) raw ps ∧
      ps.map (fun p => p.stage.phase) = (W).indices ∧
      ps.flatMap SourceWalk.Packet.reports = native.all++copies ∧
      (dst).Represents Y (SourceOnline.post raw ps) ∧
      ∀ x, (x < head 3 ∨ finish s h ≤ x) →
        (x < incidenceStart L next ∨ incidenceStart L next+6*actualCount s ≤ x) →
        SourceOnline.post raw ps x = raw x := by
  sorry

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end
