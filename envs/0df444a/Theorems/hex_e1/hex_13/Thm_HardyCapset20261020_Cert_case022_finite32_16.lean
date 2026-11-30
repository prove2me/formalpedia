-- Prove2me | Theorems.hex_e1.hex_13.Thm_HardyCapset20261020_Cert_case022_finite32_16
-- name    : HardyCapset20261020.Cert.case022_finite32_16
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:03:12.244185+00:00
-- url     : https://prove2.me/theorems/e1132739-da5c-4ead-9b40-c8041257bad1
-- title:
--   Finite row and cover checks for orbit 022, block 17
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [512, 544) for the original orbit 022 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_1c.hex_65.Def_HardyCapsetCertificate02220261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case022_finite32_16 (j : Fin 32) :
    ((if 512+j.val < certificate022.rows.size then rowB certificate022 certificate022.rows[512+j.val]! else true) &&
    (if 512+j.val < certificate022.pool.size then localCoverB certificate022 (512+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
