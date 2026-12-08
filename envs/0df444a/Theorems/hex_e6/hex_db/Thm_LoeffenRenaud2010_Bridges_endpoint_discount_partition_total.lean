-- Prove2me | Theorems.hex_e6.hex_db.Thm_LoeffenRenaud2010_Bridges_endpoint_discount_partition_total
-- name    : LoeffenRenaud2010.Bridges.endpoint_discount_partition_total
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:39.865907+00:00
-- url     : https://prove2.me/theorems/e6db40e0-bc4a-5a13-a906-c11b10e875fa
-- title:
--   Discounted interval sums equal the full positive-time interval payment
-- statement:
--   Partition the full interval into adjacent disjoint Stieltjes cells.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.endpoint_discount_partition_total (μ : Measure ℝ) (F : ℝ → ℝ≥0∞) (u : ℕ → ℝ) (hu : Monotone u)
    (n : ℕ) :
    (∫⁻ t in Ioc (u 0) (u n), F t ∂μ) =
      ∑ i ∈ Finset.range n, ∫⁻ t in Ioc (u i) (u (i+1)), F t ∂μ := by
  sorry
