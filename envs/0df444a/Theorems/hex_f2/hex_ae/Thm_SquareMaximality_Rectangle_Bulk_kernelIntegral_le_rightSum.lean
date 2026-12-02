-- Prove2me | Theorems.hex_f2.hex_ae.Thm_SquareMaximality_Rectangle_Bulk_kernelIntegral_le_rightSum
-- name    : SquareMaximality.Rectangle.Bulk.kernelIntegral_le_rightSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:17.510918+00:00
-- url     : https://prove2.me/theorems/f2aebbc3-1c38-589f-94af-0ded684bb829
-- title:
--   Bulk: kernel Integral le right Sum
-- statement:
--   The kernel integral is bounded by the composite right Riemann sum.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L79-L100
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L79-L100

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section

theorem SquareMaximality.Rectangle.Bulk.kernelIntegral_le_rightSum {a : ℕ} (ha : 0 < a) :
    kernelIntegral ≤ (a : ℝ)⁻¹ *
      ∑ k ∈ Finset.range a, kernel (grid a (k + 1)) := by sorry
