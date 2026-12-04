-- Prove2me | Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights
-- name    : RectangleTilingsMacroWeights
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:05:42.465743+00:00
-- url     : https://prove2.me/theorems/7e5bad1d-696d-5a9d-ac39-738fda4fe221
-- title:
--   RectangleTilingsMacroWeights

import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Scale-independent coefficients for the macro alphabet

Each side of an original box is multiplied independently by `a` or `b`.
The two coefficients 2 and -1 implement `2*a-b=1`. Taking their products
gives coefficients for all variants, independent of the scale. Integer
Bezout coefficients for the original volumes then give total weight one.
This is the arithmetic identity in Section 3 of the archived global D4
construction; the identity itself holds in every dimension.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Integer Bezout coefficients for the gcd of a finite list of naturals. -/
theorem finset_nat_gcd_bezout {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let A := Nat.gcdA (f a) (s.gcd f)
      let B := Nat.gcdB (f a) (s.gcd f)
      refine ⟨fun i => if i = a then A else B * c i, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hsum : (∑ i ∈ s, (if i = a then A else B * c i) * (f i : ℤ)) =
          B * ∑ i ∈ s, c i * (f i : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg (ne_of_mem_of_not_mem hi ha)]
        ring
      rw [hsum, hc, Finset.gcd_insert]
      have hab := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
      change A * (f a : ℤ) + B * ((s.gcd f : ℕ) : ℤ) =
        (Nat.gcd (f a) (s.gcd f) : ℤ)
      dsimp [A, B]
      rw [hab]
      ring



/-- `false` selects the a-side; `true` selects the b-side. -/
abbrev MacroVariant (d : ℕ) := Fin d → Bool

def macroSideScale (a b : ℕ+) (e : Bool) : ℕ+ := if e then b else a

def expandedBox {d : ℕ} (a b : ℕ+) (R : Box d) (e : MacroVariant d) : Box d :=
  fun i => macroSideScale a b (e i) * R i

/-- A product of 2 for every a-side and -1 for every b-side. -/
def macroVariantWeight {d : ℕ} (e : MacroVariant d) : ℤ :=
  ∏ i : Fin d, if e i then (-1 : ℤ) else 2













/-- The canonical positive scale `b = 2*a-1`. -/
def macroAlternateScale (a : ℕ+) : ℕ+ :=
  ⟨2 * (a : ℕ) - 1, by
    have ha : 0 < (a : ℕ) := a.property
    omega⟩

















end ContinuousRectangleTilings


