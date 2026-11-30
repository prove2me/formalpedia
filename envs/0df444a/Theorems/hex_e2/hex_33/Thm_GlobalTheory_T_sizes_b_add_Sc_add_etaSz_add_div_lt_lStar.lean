-- Prove2me | Theorems.hex_e2.hex_33.Thm_GlobalTheory_T_sizes_b_add_Sc_add_etaSz_add_div_lt_lStar
-- name    : GlobalTheory.T.sizes_b_add_Sc_add_etaSz_add_div_lt_lStar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:48.323708+00:00
-- url     : https://prove2.me/theorems/e233fc7f-a5fc-53ff-8142-5a17a19b431b
-- title:
--   T: sizes b add Sc add eta Sz add div lt l Star
-- statement:
--   The T construction uses the sizes b add Sc add eta Sz add div lt l Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowLStarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowLStarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLStar
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_20.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLStarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sizes_b_add_Sc_add_etaSz_add_div_lt_lStar : SzRow (fun C D L => (L.sc.b' + L.Sc + L.etaSz + L.sc.b / lStar L < lStar L) ∧ (2 * L.etaSz + D.R.t + 8 * L.sc.b / lStar L + 7 < lStar L)) := by sorry
