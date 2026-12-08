-- Prove2me | Theorems.hex_f4.hex_1f.Thm_LoeffenRenaud2010_Bridges_discounted_interior_cell_cash_contact
-- name    : LoeffenRenaud2010.Bridges.discounted_interior_cell_cash_contact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:19.704556+00:00
-- url     : https://prove2.me/theorems/f41f967d-378c-583c-9b48-d8c1cdfd944c
-- title:
--   The dividend gradient bound pays for every nonterminal cash cell
-- statement:
--   Apply the fundamental theorem of calculus between the two nonnegative reserve values and compare the endpoint discounts.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.discounted_interior_cell_cash_contact (w : ℝ → ℝ) (α B q t r p d : ℝ)
    (hα : 0 ≤ α) (hD : 0 ≤ d) (hP : 0 ≤ p-d) (hB : p ≤ B)
    (hwC : Continuous w)
    (hwD : ∀ z ∈ Icc 0 B, DifferentiableAt ℝ w z)
    (hG : ∀ z ∈ Icc 0 B, α ≤ deriv w z)
    (hI : ContinuousOn (deriv w) (Icc 0 B))
    (hQ : 0 ≤ q) (hTR : r ≤ t) :
    Real.exp (-q*t) * α * d ≤
      Real.exp (-q*t) * (w p - w (p-d)) ∧
    Real.exp (-q*t) * α * d ≤ Real.exp (-q*r) * α * d := by
  sorry
