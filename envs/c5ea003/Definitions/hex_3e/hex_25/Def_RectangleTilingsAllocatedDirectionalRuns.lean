-- Prove2me | Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
-- name    : RectangleTilingsAllocatedDirectionalRuns
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:25:37.679135+00:00
-- url     : https://prove2.me/theorems/3e2518b3-170a-510b-b066-f1817eae5224
-- title:
--   RectangleTilingsAllocatedDirectionalRuns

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface

/-! Select the actual run packets on the physical event schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

noncomputable def DirectionalHoleKind.transverseOfBaseRun {movie : Fin 4}
    (kind : DirectionalHoleKind movie) (h : kind.isBaseRun = true) :
    {normal : TransverseMovieAxis movie // kind = .baseRun normal.val normal.property} := by
  cases kind with
  | bounded => cases h
  | movieLong => cases h
  | baseRun i hi => exact ⟨⟨i, hi⟩, rfl⟩

abbrev PhysicalRunIndex {ι : Type*} {movie : Fin 4} (I : Finset ι) (kind : ι → DirectionalHoleKind movie) :=
  {p : ι // p ∈ I ∧ (kind p).isBaseRun = true}

def physicalRunAxis {ι : Type*} {movie : Fin 4} {I : Finset ι} {kind : ι → DirectionalHoleKind movie}
    (p : PhysicalRunIndex I kind) : TransverseMovieAxis movie :=
  ((kind p.val).transverseOfBaseRun p.property.2).val

theorem physicalRunAxis_kind {ι : Type*} {movie : Fin 4} {I : Finset ι} {kind : ι → DirectionalHoleKind movie}
    (p : PhysicalRunIndex I kind) :
    kind p.val = .baseRun (physicalRunAxis p).val (physicalRunAxis p).property :=
  ((kind p.val).transverseOfBaseRun p.property.2).property



end ContinuousRectangleTilings


