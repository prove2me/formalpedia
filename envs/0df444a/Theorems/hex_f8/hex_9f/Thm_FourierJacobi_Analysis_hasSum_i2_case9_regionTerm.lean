-- Prove2me | Theorems.hex_f8.hex_9f.Thm_FourierJacobi_Analysis_hasSum_i2_case9_regionTerm
-- name    : FourierJacobi.Analysis.hasSum_i2_case9_regionTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:16:28.736292+00:00
-- url     : https://prove2.me/theorems/f89fbe08-48d7-4fa9-8c2d-23cd7010d661
-- title:
--   Analysis: has Sum i2 case9 region Term
-- statement:
--   The Analysis construction uses the has Sum i2 case9 region Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L1491-L1518
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L1491-L1518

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

theorem FourierJacobi.Analysis.hasSum_i2_case9_regionTerm (q t d U V T : ℂ)
    (hq : q * t ^ 2 = 1) (hd : d ≠ 0)
    (hQ : ‖t ^ 2‖ < 1)
    (hN : ‖T * V * t / d‖ < 1)
    (hE : ‖(T * V) ^ 2 * t ^ 2‖ < 1)
    (hF : ‖T * U * t ^ 2‖ < 1)
    : HasSum (fun p : I2SpatialRow 23 => i2SpatialTerm q t d U V T 23 p.val)
      (i2RegionTerm 23 t d (T * U) (T * V)) := by sorry
