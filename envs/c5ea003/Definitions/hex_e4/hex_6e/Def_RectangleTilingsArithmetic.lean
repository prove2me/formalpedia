-- Prove2me | Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic
-- name    : RectangleTilingsArithmetic
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:28.958201+00:00
-- url     : https://prove2.me/theorems/e46e6e61-f09f-592f-bcb8-81930944e74b
-- title:
--   RectangleTilingsArithmetic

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
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The finite arithmetic test for a rectangle palette

These lemmas formalize manuscript lines 58--63. Volume gcd one forces gcd
one on each individual axis. Consequently the two-axis condition need only
be checked at primes occurring among the finitely many side lengths.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem side_dvd_volume {d : ℕ} (R : Box d) (i : Fin d) :
    (R i : ℕ) ∣ volume R := by
  exact Finset.dvd_prod_of_mem (fun j : Fin d => (R j : ℕ)) (Finset.mem_univ i)







/-- The finite set of primes dividing at least one side on a given axis. -/
def axisPrimeDivisors {d : ℕ} (palette : Finset (Box d)) (i : Fin d) : Finset ℕ :=
  palette.biUnion (fun R => (R i : ℕ).primeFactors)



/-- A finite version of the pair-of-axes test, using only side-length primes. -/
def FiniteTwoAxisCondition {d : ℕ} (palette : Finset (Box d)) : Prop :=
  ∀ (i j : Fin d), i ≠ j →
    ∀ p ∈ axisPrimeDivisors palette i, ∀ q ∈ axisPrimeDivisors palette j,
      ∃ R ∈ palette, ¬ p ∣ (R i : ℕ) ∧ ¬ q ∣ (R j : ℕ)





instance finiteTwoAxisConditionDecidable {d : ℕ} (palette : Finset (Box d)) :
    Decidable (FiniteTwoAxisCondition palette) := by
  unfold FiniteTwoAxisCondition
  infer_instance

end ContinuousRectangleTilings


