-- Prove2me | Theorems.hex_02.hex_11.Thm_ContinuousRectangleTilings_PrivateCommonInterval_exists_common_interval
-- name    : ContinuousRectangleTilings.PrivateCommonInterval.exists_common_interval
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:45:41.69931+00:00
-- url     : https://prove2.me/theorems/021154a4-a861-5593-a7ab-751af5ebfaeb
-- title:
--   Common periodic interval avoiding terminals and rod ends
-- statement:
--   Choose a common interval of prescribed period-multiple length and phase, with ambient margins and gaps from the finite terminal intervals, the bounded transverse rods and every rod endpoint. Rods along the common axis enter the bound through their endpoints.
-- source:
--   Lean project Theorems/RectangleTilingsPrivateCommonInterval.lean, lines 33–114. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Tactic.FinCases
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# A common fat normal interval for the physical-column processor

Avoid bounded terminal normal bands, bounded normal projections of
non-target rods, and the two endpoints of every target-normal rod.
Only the endpoints of a long target-normal rod enter the search budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

section
namespace ContinuousRectangleTilings.PrivateCommonInterval
end ContinuousRectangleTilings.PrivateCommonInterval
open ContinuousRectangleTilings
open ContinuousRectangleTilings.PrivateCommonInterval

theorem ContinuousRectangleTilings.PrivateCommonInterval.exists_common_interval {κ ι : Type} (I : Finset κ) (J : Finset ι)
    (start : κ → ℤ) (height : κ → ℕ) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3)
    (N K : ℕ) (M : ℕ+) (length bound gap margin : ℕ)
    (hN : I.card ≤ N) (hK : J.card ≤ K) (hLength : (M : ℕ) ∣ length)
    (hTerminal : ∀ t ∈ I, height t ≤ bound)
    (hRod : ∀ r ∈ J, normal r ≠ 0 → (R r).upper 0 - (R r).lower 0 ≤ (bound : ℤ))
    (lower upper phase : ℤ)
    (hRoom : (budget N K M length bound gap : ℤ) + M + 2 * margin ≤ upper - lower) :
    ∃ z : ℤ, lower + (margin : ℤ) ≤ z ∧ z + (length : ℤ) + margin ≤ upper ∧
      Int.ModEq (M : ℤ) z phase ∧ Int.ModEq (M : ℤ) (z + length) phase ∧
      (∀ t ∈ I, z + (length : ℤ) + gap ≤ start t ∨ start t + height t + (gap : ℤ) ≤ z) ∧
      (∀ r ∈ J, normal r ≠ 0 → z + (length : ℤ) + gap ≤ (R r).lower 0 ∨
        (R r).upper 0 + (gap : ℤ) ≤ z) ∧
      ∀ r ∈ J, ∀ endpoint : Bool,
        z + (length : ℤ) + gap ≤ (if endpoint then (R r).upper 0 else (R r).lower 0) ∨
          (if endpoint then (R r).upper 0 else (R r).lower 0) + (gap : ℤ) ≤ z := by sorry
