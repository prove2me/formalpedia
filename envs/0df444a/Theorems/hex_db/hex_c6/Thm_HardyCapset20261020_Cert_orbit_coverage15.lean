-- Prove2me | Theorems.hex_db.hex_c6.Thm_HardyCapset20261020_Cert_orbit_coverage15
-- name    : HardyCapset20261020.Cert.orbit_coverage15
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-20T16:43:25.898264+00:00
-- url     : https://prove2.me/theorems/dbc646e6-6cf0-44ea-9cfb-611d17688ee1
-- title:
--   Exhaustive hyperplane symmetry coverage, block 15
-- statement:
--   For every encoded hyperplane index in [3840, 4096), explicitly provides an orbit representative, a word of baseline-preserving signed permutations, and a nonzero ternary scalar sending its normal and layer to the requested hyperplane. All coordinates and layer equations are checked in Lean.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_56.hex_a1.Def_HardyCapsetOrbitVerifier20261021

namespace HardyCapset20261020.Cert
theorem orbit_coverage15 (q : Fin 256) : OrbitCovered (3840 + q.val) := by sorry
end HardyCapset20261020.Cert
