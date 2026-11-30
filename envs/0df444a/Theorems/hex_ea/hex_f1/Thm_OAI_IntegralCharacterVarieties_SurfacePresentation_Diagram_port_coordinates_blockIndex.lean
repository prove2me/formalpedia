-- Prove2me | Theorems.hex_ea.hex_f1.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_port_coordinates_blockIndex
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.port_coordinates_blockIndex
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:21:07.904284+00:00
-- url     : https://prove2.me/theorems/eaf16489-9b86-5a6e-97dc-a9005aa66f78
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.port_coordinates_blockIndex: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.port_coordinates_blockIndex` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression`):
--
--   ```lean
--   lemma port_coordinates_blockIndex {m : ℕ} (d : Fin m → ℕ)
--       (p : LocalPort V D.ports.kind) (s : S) (b : Bool)
--       (hp : D.ports.attach p=(s,b))
--       (c : Fin m ≃ Fin (arity s))
--       (hc : ∀ i,d i=D.childDim s (c i))
--       (e : ((i : Fin m) × Fin (d i)) ≃ (D.vertexRanks p.1).Columns p.2)
--       (hi : ∀ i,((D.ports.kind p.1).childEnumeration p.2 (e i).1).val=(c i.1).val)
--       (hj : ∀ i,(e i).2.val=i.2.val) :
--       (e.trans (D.portColumnIndex p)).trans
--         (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))=
--         (Equiv.sigmaCongr c (fun i=>finCongr (hc i))).trans
--           (blockIndex (D.childDim s)).symm
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.MatrixExpression.blockIndex`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.LocalPort`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.childDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.portColumnIndex`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.seamDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.vertexRanks`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.arity`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.childEnumeration`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Child`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Columns` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumns_block` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirrorSeamColumns_coordinates` of this split import it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.port_coordinates_blockIndex)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity)
    {α β : Type*} [Fintype α] [Fintype β]

lemma port_coordinates_blockIndex {m : ℕ} (d : Fin m → ℕ)
    (p : LocalPort V D.ports.kind) (s : S) (b : Bool)
    (hp : D.ports.attach p=(s,b))
    (c : Fin m ≃ Fin (arity s))
    (hc : ∀ i,d i=D.childDim s (c i))
    (e : ((i : Fin m) × Fin (d i)) ≃ (D.vertexRanks p.1).Columns p.2)
    (hi : ∀ i,((D.ports.kind p.1).childEnumeration p.2 (e i).1).val=(c i.1).val)
    (hj : ∀ i,(e i).2.val=i.2.val) :
    (e.trans (D.portColumnIndex p)).trans
      (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))=
      (Equiv.sigmaCongr c (fun i=>finCongr (hc i))).trans
        (blockIndex (D.childDim s)).symm := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
