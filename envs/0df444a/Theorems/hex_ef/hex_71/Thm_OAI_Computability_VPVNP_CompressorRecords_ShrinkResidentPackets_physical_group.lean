-- Prove2me | Theorems.hex_ef.hex_71.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkResidentPackets_physical_group
-- name    : OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:42:03.174346+00:00
-- url     : https://prove2.me/theorems/ef71fc80-481f-54a5-871e-5513649ba6d9
-- title:
--   OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group` of [lean/OAI/Computability/VPVNP/CompressorResidentPhysicalGroup.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorResidentPhysicalGroup.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets`, with `open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline DescriptorSpace`, `open ShrinkResidentRun ShrinkResidentLayout`, `open scoped Classical Fin.CommRing`):
--
--   ```lean
--   theorem physical_group (m : Memory w) (inc : IncidenceDirectory w) (side : Bool)
--       (fields : ShrinkHeaderReads.Header i X inc start L blockFirst m)
--       (head : m (tableHead L stepLevel (5 : Fin 6)) = (first : Word w))
--       (chosen : m (scoreAddr (w := w) X start) = (side.toNat : Word w))
--       (dir : ShrinkResidentDirectory.Absolute X (absoluteWord X start) m)
--       (roles : DemandRAM.RoleColumns X side (SelectedArena.roleBase X term (10 : Word w)) m)
--       (size : X.positions ≤ positions) (fits : endAddress L < 2^w)
--       (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
--       (ht : t < blocks) (cap : ℕ) (hc : clock B ≤ cap) :
--       ∃ ps : List (SourceOnline.Packet A w),
--         Group A L base cap ((A).initial.length+t*(A).block.length+(BlockIndex.earlier B i).length+36)
--           (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase) = (W).indices ∧
--         (∀ j : Fin 6, post m ps (oldHead+(30+j.val)) = (ShrinkResidentsPlan.headValues (layout X first) j : Word w)) ∧
--         (∀ x, ¬ Mutable (D side) x → post m ps x = m x) ∧
--         (∀ maps : Bool, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps) (ShrinkHistoryRows.packedOrder X)
--           (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) (post m ps)) ∧
--         RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) = (layout X first).charge ∧
--         ps.length=12 ∧ ps.flatMap (fun p => p.stage.choices) = List.replicate (layout X first).calls []
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.VPVNP.BurstRAM.Memory`, `OAI.Computability.VPVNP.BurstRAM.Word`, `OAI.Computability.VPVNP.Compression.Arc`, `OAI.Computability.VPVNP.Compression.BitWord`, `OAI.Computability.VPVNP.Compression.BlockSchedule`, `OAI.Computability.VPVNP.Compression.Site`, `OAI.Computability.VPVNP.Compression.State`, `OAI.Computability.VPVNP.Compression.packingLaneBits`, `OAI.Computability.VPVNP.Compression.packingTagBits`, `OAI.Computability.VPVNP.Compression.sourcePosition`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates`, `OAI.Computability.VPVNP.Compression.PackingData.Motif`, `OAI.Computability.VPVNP.Compression.PackingData.actual`, `OAI.Computability.VPVNP.Compression.PackingData.instDecidableThick`, `OAI.Computability.VPVNP.Compression.PackingData.thick`, `OAI.Computability.VPVNP.Compression.State.packingData` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Visit` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.VPVNP.RAMBuckets.cost`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.arity`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentsPlan.headValues`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentLayout.Layout.calls` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentLayout.Layout.charge` (definitions bundle `OAIQ684E002` of this split); `OAI.Computability.VPVNP.BurstRAM.Report`, `OAI.Computability.VPVNP.BurstRAM.Report.probes`, `OAI.Computability.VPVNP.Compression.State.positions`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.directoryRows`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.endAddress`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelStart`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.levelWords`, `OAI.Computability.VPVNP.CompressorRecords.Shrink.J`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.catalog` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.size` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.VPVNP.CompressorRecords.IncidenceDirectory`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.tableBase`, `OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.tableHead`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHistoryRows.Directory`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHistoryRows.packedOrder`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.termHead`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.oldOrder`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.place` and `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Window.indices` (definitions bundle `OAIQ684E006` of this split); `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Packet`, `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Visit` and `OAI.Computability.VPVNP.CompressorRecords.SourceWalk.Packet` (definitions bundle `OAIQ684E007` of this split); `OAI.Computability.VPVNP.CompressorRecords.DemandRAM.RoleColumns`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderReads.Header`, `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.Group` and `OAI.Computability.VPVNP.CompressorRecords.SourceOnline.post` (definitions bundle `OAIQ684E011` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory.Absolute`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.Mutable`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.absoluteWord`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.plan` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.Plan.visits` (definitions bundle `OAIQ684E012` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.clock` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.scoreAddr` (definitions bundle `OAIQ684E016` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.layout`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.script`, `OAI.Computability.VPVNP.CompressorRecords.Schedule.arity`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBlockInputs.a`, `OAI.Computability.VPVNP.CompressorRecords.Workspace.ports` and `OAI.Computability.VPVNP.CompressorRecords.Schedule.Ports` (definitions bundle `OAIQ684E029` of this split); `OAI.Computability.VPVNP.CompressorRecords.BlockIndex.earlier`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.roleBase`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentLayout.layout` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentRun.outputBank` (definitions bundle `OAIQ684E031` of this split); `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.roleWord`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.values` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.window` (definitions bundle `OAIQ684E035` of this split).
--
--   **Used by.** The proof of `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.residents` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorResidentPhysicalGroup.lean (declaration OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group)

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
import Definitions.hex_02.hex_79.Def_OAIQ684E015
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "W" => window B i
local notation "pt" => Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog A)) base
local notation "pub" => Schedule.Ports.data pt
local notation "blockFirst" => BlockPlanner.Script.levelsPerBlock A*t
local notation "st" => (levelStart L blockFirst : Word w)
local notation "stepLevel" => blockFirst+i.val
local notation "oldHead" => levelStart L stepLevel
local notation "first" => tableBase L stepLevel (5 : Fin 6)
local notation "start" => tableBase L stepLevel (0 : Fin 6)
local notation "P" => plan B i
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "D" => values P X first oldHead (absoluteWord (w := w) X start) (roleWord (w := w) X start)

theorem physical_group (m : Memory w) (inc : IncidenceDirectory w) (side : Bool)
    (fields : ShrinkHeaderReads.Header i X inc start L blockFirst m)
    (head : m (tableHead L stepLevel (5 : Fin 6)) = (first : Word w))
    (chosen : m (scoreAddr (w := w) X start) = (side.toNat : Word w))
    (dir : ShrinkResidentDirectory.Absolute X (absoluteWord X start) m)
    (roles : DemandRAM.RoleColumns X side (SelectedArena.roleBase X term (10 : Word w)) m)
    (size : X.positions ≤ positions) (fits : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (ht : t < blocks) (cap : ℕ) (hc : clock B ≤ cap) :
    ∃ ps : List (SourceOnline.Packet A w),
      Group A L base cap ((A).initial.length+t*(A).block.length+(BlockIndex.earlier B i).length+36)
        (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase) = (W).indices ∧
      (∀ j : Fin 6, post m ps (oldHead+(30+j.val)) = (ShrinkResidentsPlan.headValues (layout X first) j : Word w)) ∧
      (∀ x, ¬ Mutable (D side) x → post m ps x = m x) ∧
      (∀ maps : Bool, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps) (ShrinkHistoryRows.packedOrder X)
        (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) (post m ps)) ∧
      RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) = (layout X first).charge ∧
      ps.length=12 ∧ ps.flatMap (fun p => p.stage.choices) = List.replicate (layout X first).calls [] := by
  sorry

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end
