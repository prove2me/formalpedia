-- Prove2me | Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
-- name    : RectangleTilingsWideNativeLeadTube
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:02.223912+00:00
-- url     : https://prove2.me/theorems/85dad8f2-6e0f-5393-a52b-99e087574af2
-- title:
--   RectangleTilingsWideNativeLeadTube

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeWideLeadEnds (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool) : ℤ × ℤ :=
  if reflected then ((placedGridRoom T coarse).upper 2, R.lower 2)
  else (R.upper 2, (placedGridRoom T coarse).lower 2)

/-- A straight lead from the literal wide native face to its separately
placed regular room. A positive lead length permits the two nodes to
remain separately removed in the late endpoint chart. -/
def nativeWideLeadTube (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3)
    (reflected core : Bool) : HalfOpenLatticeBox 3 :=
  (if core then placedGridCore T coarse else placedGridRoom T coarse).axisSlab 2
    (nativeWideLeadEnds R T coarse reflected).1 (nativeWideLeadEnds R T coarse reflected).2

theorem nativeWideLead_shell (R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (reflected : Bool)
    (hLength : (T : ℤ) ≤ (nativeWideLeadEnds R T coarse reflected).2 -
      (nativeWideLeadEnds R T coarse reflected).1) :
    StraightCorridorShell (nativeWideLeadTube R T coarse reflected false) (nativeWideLeadTube R T coarse reflected true)
      2 (T : ℤ) := by
  refine ⟨rfl, rfl, hLength, ?_⟩
  intro j hj c
  have h := room_margins T coarse j c
  cases c with
  | none =>
    simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, annularGridInterval] using h
  | some b =>
    cases b <;>
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, annularGridInterval] using h













end ContinuousRectangleTilings


