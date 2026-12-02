-- Prove2me | Theorems.hex_f7.hex_13.Thm_SquareMaximality_Dual_log_tauRect_per_area_le_scan_mix
-- name    : SquareMaximality.Dual.log_tauRect_per_area_le_scan_mix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:14:10.03246+00:00
-- url     : https://prove2.me/theorems/f7136b8c-dff0-5141-97d7-ae25586756b5
-- title:
--   Dual: log tau Rect per area le scan mix
-- statement:
--   Logarithmic per-area form of the finite marked-factor estimate.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L100-L131
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L100-L131

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section

theorem SquareMaximality.Dual.log_tauRect_per_area_le_scan_mix
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hfour : SquarePrefixMultiplierUpperBound 4)
    (hscan : SquareScanMultiplierUpperBound z X Y hx hy M)
    {n : ℕ} (hX : X ≤ n) (hY : Y ≤ n) :
    Real.log (tauRect n n : ℝ) / ((n : ℝ) ^ 2) ≤
      (((n - X + 1) * (n - Y + 1) : ℕ) : ℝ) / ((n : ℝ) ^ 2) *
          Real.log M +
      (((n * n - (n - X + 1) * (n - Y + 1) : ℕ) : ℝ) /
          ((n : ℝ) ^ 2)) * Real.log 4 := by sorry
