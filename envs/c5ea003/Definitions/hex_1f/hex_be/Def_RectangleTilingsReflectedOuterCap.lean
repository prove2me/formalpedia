-- Prove2me | Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
-- name    : RectangleTilingsReflectedOuterCap
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:33:12.426289+00:00
-- url     : https://prove2.me/theorems/1fbe1b8d-6188-5964-b2f6-1a7be4bb34f5
-- title:
--   RectangleTilingsReflectedOuterCap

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift

/-! Compile an arbitrary-height top cap with its exports facing inward. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

theorem reflectRegion_movie_extruded (i : Fin 4) (c start : ℤ) (height : ℕ) (base : Finset (Site 3)) :
    reflectRegion i c (extrudedRegion i start height base) =
      extrudedRegion i (c - (start + (height : ℤ))) height base := by
  ext u
  rw [mem_reflectRegion, mem_extrudedRegion, mem_extrudedRegion]
  have hBase : i.removeNth (reflectSite i c u) = i.removeNth u := by
    funext j
    change Function.update u i (c - 1 - u i) (i.succAbove j) = u (i.succAbove j)
    exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
  rw [hBase]
  simp only [reflectSite, Function.update_self]
  constructor
  · rintro ⟨hl, hh, hb⟩
    exact ⟨by omega, by omega, hb⟩
  · rintro ⟨hl, hh, hb⟩
    exact ⟨by omega, by omega, hb⟩

theorem reflectRegion_biUnion_boxes {d : ℕ} {ι : Type*} (i : Fin d) (c : ℤ)
    (I : Finset ι) (B : ι → HalfOpenLatticeBox d) :
    reflectRegion i c (I.biUnion (fun j => (B j).finsetCells)) =
      I.biUnion (fun j => ((B j).reflect i c).finsetCells) := by
  ext u
  simp only [mem_reflectRegion, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hu⟩
    refine ⟨j, hj, ?_⟩
    rw [← reflectRegion_box, mem_reflectRegion]
    exact hu
  · rintro ⟨j, hj, hu⟩
    rw [← reflectRegion_box] at hu
    exact ⟨j, hj, (mem_reflectRegion _ _ _ _).mp hu⟩

open ProjectedArray



end ContinuousRectangleTilings


