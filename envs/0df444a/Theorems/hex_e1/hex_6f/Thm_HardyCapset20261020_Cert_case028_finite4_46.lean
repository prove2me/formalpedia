-- Prove2me | Theorems.hex_e1.hex_6f.Thm_HardyCapset20261020_Cert_case028_finite4_46
-- name    : HardyCapset20261020.Cert.case028_finite4_46
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:17:40.729118+00:00
-- url     : https://prove2.me/theorems/e16f43b9-f03f-4460-9885-3e5d61bf40e3
-- title:
--   Finite row and cover checks for orbit 028, block 47
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [184, 188) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_46 (j : Fin 4) :
    ((if 184+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[184+j.val]! else true) &&
    (if 184+j.val < certificate028.pool.size then localCoverB certificate028 (184+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
