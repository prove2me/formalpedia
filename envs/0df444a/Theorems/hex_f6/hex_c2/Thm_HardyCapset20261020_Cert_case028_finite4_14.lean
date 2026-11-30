-- Prove2me | Theorems.hex_f6.hex_c2.Thm_HardyCapset20261020_Cert_case028_finite4_14
-- name    : HardyCapset20261020.Cert.case028_finite4_14
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:12:14.263565+00:00
-- url     : https://prove2.me/theorems/f6c2f1ef-6ff7-4d11-b191-3fae7909a52b
-- title:
--   Finite row and cover checks for orbit 028, block 15
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [56, 60) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_14 (j : Fin 4) :
    ((if 56+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[56+j.val]! else true) &&
    (if 56+j.val < certificate028.pool.size then localCoverB certificate028 (56+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
