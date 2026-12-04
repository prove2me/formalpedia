-- Prove2me | Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
-- name    : RectangleTilingsActualMachineRoomBankScalars
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:21:17.11327+00:00
-- url     : https://prove2.me/theorems/93e8dfad-9c28-57e8-90b0-ad531034bd00
-- title:
--   RectangleTilingsActualMachineRoomBankScalars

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ActualOutsideRoomFloors where
  endpointSide : ℕ
  machineSide : ℕ
  roomMargin : ℕ
  laneSide : ℕ
  laneGap : ℕ
  laneMargin : ℕ
  outerMargin : ℕ
  reserveGap : ℕ
  ambient : ℕ
  clearance : ℕ
  bankSlack : ℕ

namespace ActualOutsideRoomFloors

def endpointNeed (F : ActualOutsideRoomFloors) (M : ℕ+) (scale arrayGap : ℕ) : ℕ :=
  max F.endpointSide (scale * (M : ℕ) + 2 * arrayGap)

def machineNeed (F : ActualOutsideRoomFloors) (M : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (scale arrayGap arrayRoom trackCount : ℕ) : ℕ :=
  max F.machineSide (max E.exteriorMinimum
    (max arrayRoom (max L.roomFloor (footprintPackingWidth (M : ℕ) scale arrayGap trackCount))))

def roomMarginNeed (F : ActualOutsideRoomFloors) (arrayGap : ℕ) : ℕ :=
  max F.roomMargin arrayGap

end ActualOutsideRoomFloors

structure ActualMachineGridBankScalars where
  exteriorMesh : ℕ
  reach : ℕ
  bound : ℕ
  grow : ℕ
  slack : ℕ
  bankSide : ℕ
  bankGap : ℕ
  bankMargin : ℕ
  reserveGap : ℕ
  outerMargin : ℕ
  ambient : ℕ
  clearance : ℕ

namespace ActualMachineGridBankScalars

def choose (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    ActualMachineGridBankScalars :=
  let machineBound := ((M : ℕ) + 1) * width + depth
  let exteriorMesh := (M : ℕ) * (E.exteriorMinimum + 2 * exteriorFat + exteriorClearance + (M : ℕ) + 1)
  let bound := max machineBound E.rawBound
  let reach := max (bound + E.exteriorMinimum) exteriorFat
  let grow := max (4 * exteriorMesh) (reach + 2 * exteriorMesh)
  let reserveGap := max F.reserveGap (max centerGuard
    (max L.sourceGap.toNat (max (2 * grow + 1) (4 * exteriorMesh + grow + 1))))
  let bankGap := max F.laneGap reserveGap
  let bankMargin := max F.laneMargin (max E.clearance (max centerGuard (4 * exteriorMesh)))
  let outerMargin := max F.outerMargin (max E.phasePad (max centerGuard
    (max L.guard.toNat (max E.clearance (4 * exteriorMesh)))))
  let slack := max F.bankSlack F.laneGap
  let bankSide := (bankMesh : ℕ) * (max F.laneSide (E.rawBound + (M : ℕ) + 2 * slack) + 1)
  let ambient := F.ambient + centerAmbient + (machineBound + 2 * centerGuard) +
    (2 * reach + 4 * exteriorMesh + exteriorFat) + (oldBound + 8 * exteriorMesh + 1) +
    (bound + 2 * grow + 1) + L.width.toNat + L.height.toNat + (E.fine : ℕ) + 2 * (E.phasePad + (M : ℕ))
  let clearance := max F.clearance (max centerGuard (max exteriorClearance (max (8 * exteriorMesh + 1) L.guard.toNat)))
  ⟨exteriorMesh, reach, bound, grow, slack, bankSide, bankGap, bankMargin, reserveGap, outerMargin, ambient, clearance⟩











end ActualMachineGridBankScalars



end ContinuousRectangleTilings


