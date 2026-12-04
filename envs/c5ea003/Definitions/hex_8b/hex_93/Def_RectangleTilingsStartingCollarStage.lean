-- Prove2me | Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
-- name    : RectangleTilingsStartingCollarStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:00.507992+00:00
-- url     : https://prove2.me/theorems/8b93acd9-3294-505f-8629-57cb219cfc5c
-- title:
--   RectangleTilingsStartingCollarStage

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A starting collar as a literal event cohort with its own two open exports. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

def directBase (C : StartingColumnCollar) : Finset (Site 3) :=
  ((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells

def directCore (C : StartingColumnCollar) : Finset (Site 3) :=
  (C.extension 0).finsetCells ∪ (C.extension 1).finsetCells

def directInput (C : StartingColumnCollar) : Finset (Site 3) := C.directBase \ C.directCore

def remainingG (C : StartingColumnCollar) : Finset (Site 3) :=
  (C.far 0).finsetCells ∪ (C.far 1).finsetCells

theorem directCore_subset (C : StartingColumnCollar) : C.directCore ⊆ C.directBase :=
  (Finset.union_subset_union (C.extension_subset_face 0) (C.extension_subset_face 1)).trans Finset.subset_union_left

/-- The lower physical cohort still sees precisely the two remaining G
slabs and the original literal part under the collar prisms. -/
theorem directInput_union_remainingG (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    C.directInput ∪ C.remainingG = C.original.gTerminal := by
  have hy := Int.ofNat_le.mpr hY
  have hz := Int.ofNat_le.mpr hZ
  ext x
  simp [directInput, directBase, directCore, remainingG, face, extension, corner, far, original,
    OpenCornerArenas.gTerminal, openCornerArenas, mem_openCornerRect, Nat.cast_add]
  omega

theorem directBase_disjoint_remainingG (C : StartingColumnCollar) :
    Disjoint C.directBase C.remainingG := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp [directBase, remainingG, face, corner, far, mem_openCornerRect, Nat.cast_add] at hx hy
  omega





end ContinuousRectangleTilings.StartingColumnCollar


