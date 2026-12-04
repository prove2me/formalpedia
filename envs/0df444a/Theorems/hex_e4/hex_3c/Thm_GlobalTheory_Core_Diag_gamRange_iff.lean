-- Prove2me | Theorems.hex_e4.hex_3c.Thm_GlobalTheory_Core_Diag_gamRange_iff
-- name    : GlobalTheory.Core.Diag.gamRange_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:16:01.344546+00:00
-- url     : https://prove2.me/theorems/e43c9dfc-dec9-5bc7-97a3-8de25226c618
-- title:
--   Diag: gam Range iff
-- statement:
--   The Diag construction uses the gam Range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/GammaRangeOfSizeHypotheses.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/GammaRangeOfSizeHypotheses.lean#L55-L62

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag

theorem GlobalTheory.Core.Diag.gamRange_iff {D : D7} (large₂ : SizeData₂ D) :
    GamRange D large₂.sc.L ↔ 1 ≤ large₂.CGam ∧ 8 * large₂.CGam * ((D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L) ≤ D.R.k := by sorry
