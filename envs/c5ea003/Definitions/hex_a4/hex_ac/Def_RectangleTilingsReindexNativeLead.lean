-- Prove2me | Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
-- name    : RectangleTilingsReindexNativeLead
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:44:55.742882+00:00
-- url     : https://prove2.me/theorems/a4ac656c-0af6-57d0-99af-63e09f3fb82f
-- title:
--   RectangleTilingsReindexNativeLead

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid

/-! Coordinate transport of the literal native lead and its endpoint attachments. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem reindexedAxis_ne (e : Fin 3 ≃ Fin 3) {i j : Fin 3} (h : j ≠ e.symm i) : e j ≠ i :=
  fun he => h (e.injective (he.trans (e.apply_symm_apply i).symm))

theorem StraightCorridorShell.reindex {outer core : HalfOpenLatticeBox 3} {i : Fin 3} {g : ℤ}
    (A : StraightCorridorShell outer core i g) (e : Fin 3 ≃ Fin 3) :
    StraightCorridorShell (outer.reindex e) (core.reindex e) (e.symm i) g := by
  constructor
  · simpa [HalfOpenLatticeBox.reindex] using A.lower_end
  · simpa [HalfOpenLatticeBox.reindex] using A.upper_end
  · simpa [HalfOpenLatticeBox.reindex] using A.length
  · intro j hj c
    have h := A.transverse (e j) (reindexedAxis_ne e hj) c
    cases c with
    | none => exact h
    | some b => cases b <;> exact h

theorem CorridorRoomProfile.reindex {outer core room roomCore : HalfOpenLatticeBox 3} {i : Fin 3}
    {side : Bool} (A : CorridorRoomProfile outer core room roomCore i side) (e : Fin 3 ≃ Fin 3) :
    CorridorRoomProfile (outer.reindex e) (core.reindex e) (room.reindex e) (roomCore.reindex e) (e.symm i) side := by
  constructor
  · cases side <;> simpa [HalfOpenLatticeBox.reindex] using A.end_face
  · intro j hj
    exact A.transverse (e j) (reindexedAxis_ne e hj)



end ContinuousRectangleTilings


