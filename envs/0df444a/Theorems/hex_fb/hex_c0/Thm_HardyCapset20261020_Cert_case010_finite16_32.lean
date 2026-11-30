-- Prove2me | Theorems.hex_fb.hex_c0.Thm_HardyCapset20261020_Cert_case010_finite16_32
-- name    : HardyCapset20261020.Cert.case010_finite16_32
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:12:33.096757+00:00
-- url     : https://prove2.me/theorems/fbc0d51e-f21f-4b9b-a92e-dd8e3a419da8
-- title:
--   Finite row and cover checks for orbit 010, block 33
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [512, 528) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite16_32 (j : Fin 16) :
    ((if 512+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[512+j.val]! else true) &&
    (if 512+j.val < certificate010.pool.size then localCoverB certificate010 (512+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
