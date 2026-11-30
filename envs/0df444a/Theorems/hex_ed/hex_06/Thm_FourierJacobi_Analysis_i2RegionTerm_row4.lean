-- Prove2me | Theorems.hex_ed.hex_06.Thm_FourierJacobi_Analysis_i2RegionTerm_row4
-- name    : FourierJacobi.Analysis.i2RegionTerm_row4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:31:01.483443+00:00
-- url     : https://prove2.me/theorems/ed065de2-e5bf-4612-a5d1-a8de6e294511
-- title:
--   Analysis: i2 Region Term row4
-- statement:
--   The Analysis construction uses the i2 Region Term row4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L102-L105
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L102-L105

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

theorem FourierJacobi.Analysis.i2RegionTerm_row4 (t d U V : ℂ) :
    i2RegionTerm 4 t d U V = Algebra.regionTerm29 t d U V
      (1 - d * V * t) (1 - V * t / d) (1 - V ^ 2 * t ^ 2)
      (1 - U * t ^ 2) (1 - U * t ^ 4) := by sorry

attribute [defeq] FourierJacobi.Analysis.i2RegionTerm_row4
