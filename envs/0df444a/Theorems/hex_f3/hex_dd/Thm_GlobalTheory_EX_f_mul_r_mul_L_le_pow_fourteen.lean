-- Prove2me | Theorems.hex_f3.hex_dd.Thm_GlobalTheory_EX_f_mul_r_mul_L_le_pow_fourteen
-- name    : GlobalTheory.EX.f_mul_r_mul_L_le_pow_fourteen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:06:39.771215+00:00
-- url     : https://prove2.me/theorems/f3dd469a-fac8-5263-9b9d-8d7c3fcd1b78
-- title:
--   EX: f mul r mul L le pow fourteen
-- statement:
--   The EX construction uses the f mul r mul L le pow fourteen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTOPPLeB.lean#L10-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowTOPPLeB.lean#L10-L58

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOPPLeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.f_mul_r_mul_L_le_pow_fourteen (s : Scale) (R : Ranks) (hx : 2 ≤ s.x) (hR : RankVal s R) :
    (R.f : ℝ) * (R.r : ℝ) * s.L ≤ s.x ^ 14 := by sorry
