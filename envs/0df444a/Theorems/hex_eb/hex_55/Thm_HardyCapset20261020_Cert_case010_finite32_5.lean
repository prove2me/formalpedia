-- Prove2me | Theorems.hex_eb.hex_55.Thm_HardyCapset20261020_Cert_case010_finite32_5
-- name    : HardyCapset20261020.Cert.case010_finite32_5
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:03:40.894919+00:00
-- url     : https://prove2.me/theorems/eb55627e-4585-4e21-9178-21dbfee9dba7
-- title:
--   Finite row and cover checks for orbit 010, block 6
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [160, 192) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite32_5 (j : Fin 32) :
    ((if 160+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate010.pool.size then localCoverB certificate010 (160+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
