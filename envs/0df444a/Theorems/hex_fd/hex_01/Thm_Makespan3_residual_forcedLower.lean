-- Prove2me | Theorems.hex_fd.hex_01.Thm_Makespan3_residual_forcedLower
-- name    : Makespan3.residual_forcedLower
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T09:03:08.585121+00:00
-- url     : https://prove2.me/theorems/fd016285-2982-50a0-afb4-59f92bb03869
-- title:
--   Residual two-rate rule cannot beat 26038/18019
-- statement:
--   For every rho below 26038/18019 some valid input defeats the residual two-rate rule, whatever the machine choices.
-- source:
--   child lemma of Makespan3.residual_exact

import Definitions.hex_99.hex_97.Def_Makespan3

theorem Makespan3.residual_forcedLower : Makespan3.ForcedLower (Makespan3.twoRate .residual (1981/10000) (973/5000)) (26038/18019) := by sorry
