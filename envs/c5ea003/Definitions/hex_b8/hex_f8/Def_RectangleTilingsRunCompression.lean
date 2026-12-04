-- Prove2me | Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
-- name    : RectangleTilingsRunCompression
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:17:26.488274+00:00
-- url     : https://prove2.me/theorems/b8f811a2-ea10-59c9-9bea-8a8422d81e0a
-- title:
--   RectangleTilingsRunCompression

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Algebraic compression of rectangular runs

Contiguous interval sums compress exactly, without a coprimality condition.
Pairwise annihilation removes every product term containing two long runs.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Consecutive blocks of length m give one contiguous interval of length mL. -/
theorem geometricFactor_mul {A : Type*} [CommSemiring A] (x : A) (m L : ℕ) :
    geometricFactor x (m * L) =
      geometricFactor x m * ∑ j ∈ Finset.range L, x ^ (m * j) := by
  induction L with
  | zero => simp [geometricFactor]
  | succ L ih =>
    rw [Nat.mul_succ, geometricFactor_add, ih, Finset.sum_range_succ]
    ring











end ContinuousRectangleTilings


