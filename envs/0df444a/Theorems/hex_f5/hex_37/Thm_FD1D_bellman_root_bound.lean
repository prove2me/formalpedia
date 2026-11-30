-- Prove2me | Theorems.hex_f5.hex_37.Thm_FD1D_bellman_root_bound
-- name    : FD1D.bellman_root_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:55.897586+00:00
-- url     : https://prove2.me/theorems/f537190d-da09-4353-adbd-1d733050b036
-- title:
--   FD1 D: bellman root bound
-- statement:
--   At the root, `B(h,0,y) ≥ -h²/3`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L435-L445
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L435-L445

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.bellman_root_bound
    {h y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -(h ^ 2) / 3 ≤ B h 0 y := by sorry
