-- Prove2me | Theorems.hex_f7.hex_58.Thm_GlobalTheory_T_sizes_m_mul_Sc_add_etaSz_le_w_mul_L_and_bounds
-- name    : GlobalTheory.T.sizes_m_mul_Sc_add_etaSz_le_w_mul_L_and_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:51:37.551941+00:00
-- url     : https://prove2.me/theorems/f7587503-e01a-569b-99c3-0a0142f8448d
-- title:
--   T: sizes m mul Sc add eta Sz le w mul L and bounds
-- statement:
--   The T construction uses the sizes m mul Sc add eta Sz le w mul L and bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowEtaLeWStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowEtaLeWStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaLeW
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaLeWStatement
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

theorem GlobalTheory.T.sizes_m_mul_Sc_add_etaSz_le_w_mul_L_and_bounds : SzRow (fun C D L => ((D.R.m : ℝ) * (L.Sc + L.etaSz) ≤ L.sc.w'' D.R.n * L.sc.L) ∧ ((D.R.N D.R.m : ℝ) * L.etaSz ≤ L.de2 * D.R.m * L.sc.w'' D.R.n) ∧ (L.etaSz ^ 2 * D.R.r * L.sc.L ≤ L.de2 * D.R.m * L.sc.w'' D.R.n ^ 2) ∧ ((D.R.k : ℝ) * L.Sc ≤ L.sc.w'' D.R.n)) := by sorry
