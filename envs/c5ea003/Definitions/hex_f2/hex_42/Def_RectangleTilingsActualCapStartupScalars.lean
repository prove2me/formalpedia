-- Prove2me | Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
-- name    : RectangleTilingsActualCapStartupScalars
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:37:09.172177+00:00
-- url     : https://prove2.me/theorems/f242e0af-62bc-5a40-977f-24a7b91933b6
-- title:
--   RectangleTilingsActualCapStartupScalars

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ActualCapStartupScalars (M : ℕ+) where
  transverse : ℕ
  minimumPort : ℕ
  minimumPhysical : ℕ
  rodMinimum : ℕ
  aperture : ℕ
  rawBound : ℕ
  minWidth : ℕ
  phasePad : ℕ
  clearance : ℕ
  separation : ℕ
  slotNeed : ℕ
  slot : ℕ
  capPad : ℕ
  capGuard : ℕ
  radius : ℤ
  scaleMinimum : ℕ
  emitterTop : ℕ
  nativeTop : ℕ
  lookaheadTop : ℕ
  attachedTop : ℕ
  standaloneTop : ℕ

namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)

def topFloor : ℕ :=
  max E.emitterTop (max E.nativeTop (max E.lookaheadTop (max E.attachedTop E.standaloneTop)))



def recodingHeight (capPorts eventPorts : ℕ) : ℕ := (capPorts + eventPorts + 1) * E.slot



end ActualCapStartupScalars

structure ActualCapLateScalars (M : ℕ+) where
  nativeGuard : ℕ
  sourceGap : ℕ
  positiveRoom : ℕ
  arrayGap : ℕ
  space : ℕ
  eventPadding : ℕ
  roomFloor : ℕ

namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)

def eventMargin (coarse : ℕ) : ℕ := 6 * coarse + 1 + 2 * L.eventPadding

def roomSideFloor (E : ActualCapStartupScalars M) (coarse : ℕ) : ℕ :=
  max L.roomFloor (max (max E.attachedTop (max E.capPad coarse)) (2 * L.space))

def ambientFloor (E : ActualCapStartupScalars M) (coarse : ℕ) : ℕ :=
  max L.positiveRoom (max (4 * E.capPad + (M : ℕ))
    (max (max E.attachedTop (max E.standaloneTop (max E.capPad coarse))) (2 * L.space)))

def ambientFloorWithFar (E : ActualCapStartupScalars M) (coarse far physicalBound capWidth runWidth : ℕ) : ℕ :=
  max (L.ambientFloor E coarse)
    (max (2 * far + 2 * max E.capPad far + (M : ℕ))
      (2 * far + physicalBound + 2 * (capWidth + 4 * coarse + runWidth)))







end ActualCapLateScalars













end ContinuousRectangleTilings


