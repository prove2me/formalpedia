-- Prove2me | Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
-- name    : RectangleTilingsSemigroup
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:47.83453+00:00
-- url     : https://prove2.me/theorems/c0281641-af09-57f2-9469-79416632661e
-- title:
--   RectangleTilingsSemigroup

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
import Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic
import Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- A finite family of lengths of gcd one generates every sufficiently
large natural number by nonnegative addition. -/
theorem eventually_sum_of_lengths {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : s.gcd f = 1) :
    ∃ cutoff : ℕ, ∀ n ≥ cutoff, ∃ coeff : ι → ℕ, (∑ i ∈ s, coeff i * f i) = n := by
  obtain ⟨c, hc⟩ := finset_nat_gcd_bezout s f
  rw [h, Nat.cast_one] at hc
  let p (i : ι) := (c i).toNat
  let m (i : ι) := (-c i).toNat
  let A := ∑ i ∈ s, p i * f i
  let B := ∑ i ∈ s, m i * f i
  have hsplit (i : ι) : (p i : ℤ) - (m i : ℤ) = c i := by
    dsimp [p, m]
    omega
  have hab : (A : ℤ) - (B : ℤ) = 1 := by
    dsimp only [A, B]
    push_cast
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ s, c i * (f i : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, hsplit i]
      _ = 1 := hc
  have hA : A = B + 1 := by omega
  refine ⟨B * B, ?_⟩
  intro n hn
  by_cases hB : B = 0
  · refine ⟨fun i => n * p i, ?_⟩
    have hA' : A = 1 := by omega
    simp only [mul_assoc, ← Finset.mul_sum, ← show A = (∑ i ∈ s, p i * f i) from rfl,
      hA', mul_one]
  · have hp : 0 < B := Nat.pos_of_ne_zero hB
    let q := n / B
    let r := n % B
    have hq : B ≤ q := (Nat.le_div_iff_mul_le hp).mpr hn
    have hr : r < B := Nat.mod_lt _ hp
    have hqr : q - r + r = q := Nat.sub_add_cancel (hr.le.trans hq)
    refine ⟨fun i => (q - r) * m i + r * p i, ?_⟩
    calc
      _ = (q - r) * B + r * A := by
        simp only [A, B, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
      _ = n := by
        rw [hA, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, hqr, Nat.mul_comm q B]
        exact Nat.div_add_mod n B



end ContinuousRectangleTilings


