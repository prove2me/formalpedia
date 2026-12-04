-- Prove2me | Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
-- name    : RectangleTilingsActualMachineStartupScalars
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:18:58.916619+00:00
-- url     : https://prove2.me/theorems/89ab0daf-c302-5888-9fb5-c39bed9544d0
-- title:
--   RectangleTilingsActualMachineStartupScalars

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
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_81.hex_60.Def_RectangleTilingsActualBankedCenterCatalogue
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_fc.hex_e9.Def_RectangleTilingsActualMachineStartupContracts

/-! Choose the actual machine aperture and births before the source counts,
then make the track, collar, and projected exterior choices after those counts. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

structure ActualMachineEarlyScalars where
  aperture : ℕ
  minimumPort : ℕ
  minimumPhysical : ℕ
  exteriorMinimum : ℕ
  rodMinimum : ℕ
  terminalWidth : ℕ
  rawBound : ℕ
  phasePad : ℕ
  originalGuard : ℕ
  stageHeight : ℕ
  scaleMinimum : ℕ
  clearance : ℕ
  separation : ℕ
  transverse : ℕ
  slotNeed : ℕ
  slot : ℕ
  fine : ℕ+
  collarNeeds : Fin 3 → ℕ

namespace ActualMachineEarlyScalars

def fullMovieLength (E : ActualMachineEarlyScalars) (middle : ℕ) : ℕ :=
  E.stageHeight + middle + E.stageHeight

def machineExportCount (M : ℕ+) (exportBound : ℕ) : ℕ := ((M : ℕ) + 1) * exportBound





end ActualMachineEarlyScalars

structure ActualMachineCollarScalars where
  roomGap : ℕ
  roomFloor : ℕ
  guard : ℤ
  width : ℤ
  height : ℤ
  sourceGap : ℤ







end ContinuousRectangleTilings


