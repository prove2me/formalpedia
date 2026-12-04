-- Prove2me | Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
-- name    : RectangleTilingsNativeCoreDelivery
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:37:28.835679+00:00
-- url     : https://prove2.me/theorems/8ec5ce3a-827c-5e7c-ba15-abcd60270e99
-- title:
--   RectangleTilingsNativeCoreDelivery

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal upright core deliveries attached to the selected far rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeDeliveryEnd (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) : ℤ × ℤ :=
  if reflected then (A.lower 2, (placedGridRoom T p).lower 2)
  else ((placedGridRoom T p).upper 2, A.upper 2)

def nativeDeliveryColumn (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) :
    HalfOpenLatticeBox 3 :=
  (placedGridCore T p).axisSlab 2 (nativeDeliveryEnd A T p reflected).1 (nativeDeliveryEnd A T p reflected).2

def nativeDeliveryCollar (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) :
    HalfOpenLatticeBox 3 :=
  (placedGridRoom T p).axisSlab 2 (nativeDeliveryEnd A T p reflected).1 (nativeDeliveryEnd A T p reflected).2

theorem nativeDeliveryColumn_tangent_width (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3)
    (reflected : Bool) (j : Fin 3) (hj : j ≠ 2) :
    (nativeDeliveryColumn A T p reflected).upper j - (nativeDeliveryColumn A T p reflected).lower j = T := by
  simp [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
  omega

theorem nativeDeliveryColumn_joins_farRoom
    (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool) :
    FatRectangularFaceAdjacent (T : ℤ) (placedGridRoom T p) (nativeDeliveryColumn A T p reflected) := by
  refine ⟨2, ?_, ?_⟩
  · cases reflected <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    simp only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridCore, placedGridRoom]
    rw [min_eq_right (by omega), max_eq_right (by omega)]
    omega

















end ContinuousRectangleTilings


