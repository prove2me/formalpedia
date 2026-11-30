-- Prove2me | Theorems.hex_ec.hex_51.Thm_HardyCapset20261020_Cert_case179_finite32_6
-- name    : HardyCapset20261020.Cert.case179_finite32_6
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T03:32:49.983995+00:00
-- url     : https://prove2.me/theorems/ec5169a9-32d7-46ea-b60f-f2085262468b
-- title:
--   Finite row and cover checks for orbit 179, block 7
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [192, 224) for the original orbit 179 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_6e.hex_c2.Def_HardyCapsetCertificate17920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case179_finite32_6 (j : Fin 32) :
    ((if 192+j.val < certificate179.rows.size then rowB certificate179 certificate179.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate179.pool.size then localCoverB certificate179 (192+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
