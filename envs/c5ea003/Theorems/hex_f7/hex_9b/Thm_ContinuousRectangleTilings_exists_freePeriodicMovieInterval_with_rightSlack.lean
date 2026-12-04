-- Prove2me | Theorems.hex_f7.hex_9b.Thm_ContinuousRectangleTilings_exists_freePeriodicMovieInterval_with_rightSlack
-- name    : ContinuousRectangleTilings.exists_freePeriodicMovieInterval_with_rightSlack
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:44:13.890402+00:00
-- url     : https://prove2.me/theorems/f79b3283-77bc-5d34-b4dd-fa17e88812ed
-- title:
--   A free periodic interval with right slack
-- statement:
--   In a sufficiently long interval containing finitely many occupied bands of bounded width, the theorem finds an interval of the desired periodic length with the initial phase. The selected interval clears each occupied band by the prescribed gap and leaves the required slack on the right.
-- source:
--   Lean project Theorems/RectangleTilingsFreePeriodicInterval.lean, lines 10–76. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-! A reserved periodic interval outside finitely many bounded event bands. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_freePeriodicMovieInterval_with_rightSlack {ι : Type*}
    (M : ℕ+) (I : Finset ι) (band : ι → EventInterval)
    (start finish : ℤ) (length bound gap : ℕ) (hLength : (M : ℕ) ∣ length)
    (hBound : ∀ p ∈ I, (band p).width ≤ bound)
    (hWide : ((((I.card + 1) * ((length + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start) :
    ∃ start₀ : ℤ,
      start ≤ start₀ ∧ start₀ + (length : ℤ) + (gap : ℤ) ≤ finish ∧
      start₀ ≡ start [ZMOD (M : ℤ)] ∧ start₀ + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      ∀ p ∈ I, start₀ + (length : ℤ) + (gap : ℤ) ≤ (band p).lower ∨
        (band p).upper + (gap : ℤ) ≤ start₀ := by sorry
