-- Prove2me | Definitions.hex_be.hex_46.Def_RectangleTilingsScheduledWaitingRunAbsence
-- name    : RectangleTilingsScheduledWaitingRunAbsence
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:43.160922+00:00
-- url     : https://prove2.me/theorems/be46ca75-031c-57cd-8c53-1efab90a3eba
-- title:
--   RectangleTilingsScheduledWaitingRunAbsence

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Allocated complete base-run wrappers have no cells in an actual
event-free middle gap, including the cap-attached wrapper cases. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ScheduledRunReserve.not_active_in_waiting_gap
    {A B W : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {bottom top expansion : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (lo : ℤ) (height : ℕ)
    (hSpan : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : band.upper ≤ lo ∨ lo + (height : ℤ) ≤ band.lower)
    (z : ℤ) (hz : lo ≤ z ∧ z < lo + (height : ℤ)) :
    ¬ (W.lower movie ≤ z ∧ z < W.upper movie) := by
  intro hw
  rcases hClear with hc | hc
  · by_cases hu : band.upper = A.upper movie - (top : ℤ)
    · omega
    · have h := R.in_band.2
      rw [runBandUpper, if_neg hu] at h
      omega
  · by_cases hl : band.lower = A.lower movie + (bottom : ℤ)
    · omega
    · have h := R.in_band.1
      rw [runBandLower, if_neg hl] at h
      omega



end ContinuousRectangleTilings


