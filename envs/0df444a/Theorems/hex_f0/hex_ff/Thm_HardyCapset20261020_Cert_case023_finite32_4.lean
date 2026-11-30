-- Prove2me | Theorems.hex_f0.hex_ff.Thm_HardyCapset20261020_Cert_case023_finite32_4
-- name    : HardyCapset20261020.Cert.case023_finite32_4
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:20:26.017799+00:00
-- url     : https://prove2.me/theorems/f0ff203a-ca0c-4e33-860a-67b27c3ca9ce
-- title:
--   Finite row and cover checks for orbit 023, block 5
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [128, 160) for the original orbit 023 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case023_finite32_4 (j : Fin 32) :
    ((if 128+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate023.pool.size then localCoverB certificate023 (128+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
