-- Prove2me | Theorems.hex_88.hex_13.Thm_ContinuousRectangleTilings_exists_exact_centered_mesh
-- name    : ContinuousRectangleTilings.exists_exact_centered_mesh
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:36:23.643845+00:00
-- url     : https://prove2.me/theorems/8813711b-8971-55eb-8315-927d0b685ff0
-- title:
--   An exact residue-preserving stretch about zero
-- statement:
--   Given two nonnegative compressed depths and target depths with the stated scale and congruences, the theorem builds a strictly increasing integer mesh fixing zero that maps each compressed endpoint to its target. Its consecutive increments are at least the scale, and its slope is the prescribed scale outside those endpoints.
-- source:
--   Lean project Theorems/RectangleTilingsExactStretching.lean, lines 44–112. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, placement and coordinate adjustments (lines 177–192).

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching

/-!
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_exact_centered_mesh (M : ℕ) (a l r L R : ℤ)
    (ha : 0 < a) (hmod : Int.ModEq (M : ℤ) a 1)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hlL : a * l ≤ L) (hrR : a * r ≤ R)
    (hlres : Int.ModEq (M : ℤ) l L) (hrres : Int.ModEq (M : ℤ) r R)
    (hlzero : l = 0 → L = 0) (hrzero : r = 0 → R = 0) :
    ∃ φ : ℤ → ℤ, AdmissibleChargeMesh M φ ∧ StrictMono φ ∧
      (∀ t, a ≤ φ (t + 1) - φ t) ∧
      φ 0 = 0 ∧ φ (-l) = -L ∧ φ r = R ∧
      (∀ t ≤ -l, φ (-l) - φ t = a * (-l - t)) ∧
      (∀ t ≥ r, φ t - φ r = a * (t - r)) := by sorry
