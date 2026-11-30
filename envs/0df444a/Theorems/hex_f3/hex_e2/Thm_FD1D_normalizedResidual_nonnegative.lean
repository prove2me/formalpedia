-- Prove2me | Theorems.hex_f3.hex_e2.Thm_FD1D_normalizedResidual_nonnegative
-- name    : FD1D.normalizedResidual_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:23.561037+00:00
-- url     : https://prove2.me/theorems/f3e25dcf-f292-4cc1-b5ef-7e6db20b23d1
-- title:
--   FD1 D: normalized Residual nonnegative
-- statement:
--   The normalized local Bellman residual is nonnegative on its full domain.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L282-L296
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L282-L296

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.normalizedResidual_nonnegative
    {s r v : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2) :
    0 ≤ normalizedResidual s r v := by sorry
