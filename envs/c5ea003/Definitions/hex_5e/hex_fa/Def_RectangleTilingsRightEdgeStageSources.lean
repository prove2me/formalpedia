-- Prove2me | Definitions.hex_5e.hex_fa.Def_RectangleTilingsRightEdgeStageSources
-- name    : RectangleTilingsRightEdgeStageSources
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:17:38.427372+00:00
-- url     : https://prove2.me/theorems/5efa05dd-483b-538a-b00e-90cf5478c412
-- title:
--   RectangleTilingsRightEdgeStageSources

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_d5.hex_28.Def_RectangleTilingsPrefixArrayStages
import Definitions.hex_04.hex_52.Def_RectangleTilingsOutgoingSliceWaiting
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry

/-! Right-edge seeds are derived from real positive local stage
certificates.  Neither projected positivity nor a waiting stage is a
constructor hypothesis.  The streamless branch retains original birth
atoms and previously stored stationary array columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem ArrayBoundary.PhaseMatched.footprintSupport_eq
    {P : Finset (Box 4)} {movie : Fin 4} {scale M : ℕ} {A B : ArrayBoundary P movie scale}
    (h : A.PhaseMatched M B) : A.footprintSupport = B.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  rw [h.1]
  apply Finset.biUnion_congr rfl
  intro p _
  rfl

inductive RightEdgeStageSource {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (M : ℕ+) (base : Finset (Site 3)) (world : Finset (Site 4))
    (output : ArrayBoundary P movie scale) (edge : ℤ) : Prop where
  | constant (held : ArrayBoundary P movie scale) (lo : ℤ) (height : ℕ)
      (positive : 0 < height) (endpoint : lo + (height : ℤ) = edge)
      (stage : PositiveArrayStage base held held
        (world ∩ extrudedRegion movie lo height base) lo height)
      (phase : held.PhaseMatched M output)
  | strict (input held : ArrayBoundary P movie scale) (lo : ℤ) (height : ℕ)
      (positive : 0 < height) (endpoint : lo + (height : ℤ) = edge)
      (stage : PositiveArrayStage base input held
        (world ∩ extrudedRegion movie lo height base) lo height)
      (input_height : ∀ p ∈ input.carriers, input.height p < height)
      (output_height : ∀ p ∈ held.carriers, held.height p < height)
      (phase : held.PhaseMatched M output)
  | streamless_birth (stored born : ArrayBoundary P movie scale) (lo : ℤ) (height : ℕ)
      (positive : 0 < height) (endpoint : lo + (height : ℤ) = edge)
      (stage : PositiveArrayStage base (ArrayBoundary.empty P movie scale) born
        ((world ∩ extrudedRegion movie lo height base) ∪
          extrudedRegion movie lo height stored.footprintSupport) lo height)
      (birth_height : ∀ p ∈ born.carriers, born.height p < height)
      (stored_inside : stored.footprintSupport ⊆ base)
      (stored_clear : Disjoint (world ∩ extrudedRegion movie lo height base)
        (extrudedRegion movie lo height stored.footprintSupport))
      (output_support : output.footprintSupport = stored.footprintSupport ∪ born.footprintSupport)

namespace RightEdgeStageSource



end RightEdgeStageSource

end ContinuousRectangleTilings.ProjectedArray


