-- Prove2me | Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
-- name    : RectangleTilingsEventRecodingWindows
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:16:18.415735+00:00
-- url     : https://prove2.me/theorems/edbd86bf-4b8a-5d62-87b1-9961a6b81f02
-- title:
--   RectangleTilingsEventRecodingWindows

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
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_76.hex_99.Def_RectangleTilingsMovieEventRecodingSchedule
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! Exact collars adjacent to each physical event cut. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.EventInterval

def recodingWindow (B : EventInterval) (forward : Bool) (height : ℕ) : EventInterval :=
  if forward then ⟨B.upper, B.upper + (height : ℤ), by omega⟩
  else ⟨B.lower - (height : ℤ), B.lower, by omega⟩





theorem recodingWindow_avoids_laterBand {B C : EventInterval} (forward : Bool) (height : ℕ)
    (h : B.upper + 2 * (height : ℤ) < C.lower) :
    (B.recodingWindow forward height).upper < C.lower := by
  have hb := B.ordered
  cases forward <;> simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] <;> omega

theorem laterRecodingWindow_avoids_band {B C : EventInterval} (forward : Bool) (height : ℕ)
    (h : B.upper + 2 * (height : ℤ) < C.lower) :
    B.upper < (C.recodingWindow forward height).lower := by
  have hc := C.ordered
  cases forward <;> simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] <;> omega

theorem recodingWindow_phase (B : EventInterval) (forward : Bool) (height M : ℕ) (start : ℤ)
    (hH : M ∣ height) (hLow : B.lower ≡ start [ZMOD (M : ℤ)])
    (hUp : B.upper ≡ start [ZMOD (M : ℤ)]) :
    (B.recodingWindow forward height).lower ≡ start [ZMOD (M : ℤ)] ∧
      (B.recodingWindow forward height).upper ≡ start [ZMOD (M : ℤ)] := by
  have hDiv : (M : ℤ) ∣ (height : ℤ) := by exact_mod_cast hH
  have hp := Int.modEq_zero_iff_dvd.mpr hDiv
  cases forward
  · refine ⟨?_, hLow⟩
    simpa only [recodingWindow, Bool.false_eq_true, if_false, sub_zero] using hLow.sub hp
  · refine ⟨hUp, ?_⟩
    simpa only [recodingWindow, if_true, add_zero] using hUp.add hp

theorem recodingWindow_inside {B : EventInterval} (forward : Bool) (height : ℕ) (start finish : ℤ)
    (hB : start ≤ B.lower ∧ B.upper ≤ finish)
    (hRoom : if forward then B.upper + (height : ℤ) ≤ finish else start ≤ B.lower - (height : ℤ)) :
    start ≤ (B.recodingWindow forward height).lower ∧ (B.recodingWindow forward height).upper ≤ finish := by
  have h := B.ordered
  cases forward <;>
    simp only [recodingWindow, Bool.false_eq_true, if_false, if_true] at hRoom ⊢ <;> omega

end ContinuousRectangleTilings.EventInterval


