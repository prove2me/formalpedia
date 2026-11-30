-- Prove2me | Theorems.hex_ec.hex_91.Thm_FourierJacobi_Analysis_summable_norm_i2_case6bbb
-- name    : FourierJacobi.Analysis.summable_norm_i2_case6bbb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:14:18.437235+00:00
-- url     : https://prove2.me/theorems/ec91089a-1846-4bc5-8bf1-227a711de1ea
-- title:
--   Analysis: summable norm i2 case6bbb
-- statement:
--   The Analysis construction uses the summable norm i2 case6bbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L1001-L1006
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L1001-L1006

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_fe.hex_90.Def_FourierJacobi_Analysis_I2Convergence
import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem FourierJacobi.Analysis.summable_norm_i2_case6bbb (q t d U V T : ℂ)
    (hG : ‖T * U * t ^ 4‖ < 1) :
    Summable (fun p : I2SpatialRow 14 => ‖i2SpatialTerm q t d U V T 14 p.val‖) := by sorry
