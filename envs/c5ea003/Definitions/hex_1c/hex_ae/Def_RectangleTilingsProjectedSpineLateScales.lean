-- Prove2me | Definitions.hex_1c.hex_ae.Def_RectangleTilingsProjectedSpineLateScales
-- name    : RectangleTilingsProjectedSpineLateScales
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:53:33.566848+00:00
-- url     : https://prove2.me/theorems/1cae03ba-3cb8-5dee-a523-823548f23339
-- title:
--   RectangleTilingsProjectedSpineLateScales

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_1a.hex_91.Def_RectangleTilingsProjectedCapBandScales
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsPrivateSpinePlacement
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement

/-! The common late collector scale and guard inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes

structure ProjectedSpineLateScales (mesh : ℕ+) (frameBound rodBound N K depth earlyGap nativeBound : ℕ) where
  collarHeight : ℕ
  gap : ℕ
  margin : ℕ
  length : ℕ
  lateral : ℕ
  normal : ℕ
  guard : ℕ
  lead : ℕ
  heightAtLeast : (mesh : ℕ) ≤ collarHeight
  heightFloor : depth ≤ collarHeight
  heightAligned : (mesh : ℕ) ∣ collarHeight
  gapAtLeast : (mesh : ℕ) ≤ gap
  gapFloor : earlyGap ≤ gap
  marginAtLeast : (mesh : ℕ) ≤ margin
  marginAligned : (mesh : ℕ) ∣ margin
  lengthAtLeast : (mesh : ℕ) ≤ length
  lengthAligned : (mesh : ℕ) ∣ length
  guardPositive : 0 < guard
  leadFloor : guard + depth ≤ lead
  leadAligned : (mesh : ℕ) ∣ lead
  seed :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    radius N K mesh w mesh gap margin + gap + ((collarHeight + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ)
  pair :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * radius N K mesh w mesh gap margin + gap + 2 * ((collarHeight + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ)
  column :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * (lookupWidth N (N + K) mesh w mesh gap : ℤ) + mesh + 2 * margin ≤ (lateral : ℤ)
  escape :
    2 * reach N mesh mesh mesh gap + mesh ≤ (lateral : ℤ)
  spine :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * PrivateSpinePlacement.searchRadius N K mesh w mesh gap + mesh + 2 * margin ≤ (lateral : ℤ)
  endRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ (lateral : ℤ)
  radiusRoom :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    (w : ℤ) + 2 * radius N K mesh w mesh gap margin < (lateral : ℤ)
  backbone :
    let w := frameBound + 4 * (mesh : ℕ) + rodBound
    2 * reach (N + 1) 1 (PrivateWrapper.selectedHullBound N K mesh w mesh gap margin) 1 0 + 1 ≤ (lateral : ℤ)
  movieRoom : (PrivateCommonInterval.budget N K mesh length (collarHeight + rodBound) gap : ℤ) +
    mesh + 2 * margin ≤ (normal : ℤ)
  nativeRoom : ((nativeBound + 2 * collarHeight : ℕ) : ℤ) ≤ (normal : ℤ)



end ContinuousRectangleTilings


