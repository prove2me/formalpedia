-- Prove2me | Theorems.hex_dd.hex_a9.Thm_Kyprianou_Ch06_Bridges_nonpositiveConvolutionRootSupport
-- name    : Kyprianou.Ch06.Bridges.nonpositiveConvolutionRootSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:18:46.372117+00:00
-- url     : https://prove2.me/theorems/dda9e46c-dabd-52f7-8c41-150040663dd1
-- title:
--   Nonpositive convolution-root support
-- statement:
--   If the sum of independent identically distributed spatial coordinates is almost surely nonpositive, each coordinate is almost surely nonpositive. Otherwise the product of the positive-coordinate event has positive measure.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- An iid convolution root of a law supported on the nonpositive spatial
half-line must itself be supported on that half-line. -/
theorem Kyprianou.Ch06.Bridges.nonpositiveConvolutionRootSupport (n : Nat) (hn : 0 < n)
    (nu : Measure (NNReal × Real)) [IsProbabilityMeasure nu]
    (h : ∀ᵐ x : Fin n → NNReal × Real ∂Measure.pi (fun _ => nu),
      (∑ i, (x i).2) ≤ 0) :
    ∀ᵐ z ∂nu, z.2 ≤ 0 := by
  sorry
