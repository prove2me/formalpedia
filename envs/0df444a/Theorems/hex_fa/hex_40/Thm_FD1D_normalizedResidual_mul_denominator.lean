-- Prove2me | Theorems.hex_fa.hex_40.Thm_FD1D_normalizedResidual_mul_denominator
-- name    : FD1D.normalizedResidual_mul_denominator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:48:29.809086+00:00
-- url     : https://prove2.me/theorems/fa404a43-98ba-489a-b627-0f3424068b21
-- title:
--   FD1 D: normalized Residual mul denominator
-- statement:
--   The exact bridge omitted by a bare coefficient check: equation (8), after
--   clearing its rational denominators, is exactly equation (13).
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L78-L87
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L78-L87

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.normalizedResidual_mul_denominator
    {s r v : ℝ}
    (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0)
    (hM : s + 2 + 2 * v ≠ 0) :
    normalizedResidual s r v * bellmanDenominator s v =
      bellmanPolynomial s r v := by sorry
