-- Prove2me | Theorems.hex_f5.hex_f4.Thm_Formalism_MainNotions_S_Inh_one_lt_scale_base
-- name    : Formalism.MainNotions.S.Inh.one_lt_scale_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:45.748522+00:00
-- url     : https://prove2.me/theorems/f5f44fc8-66d8-567d-9194-ede4c90bc037
-- title:
--   Inh: one lt scale base
-- statement:
--   The Inh construction uses the one lt scale base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L17-L18

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Inh.one_lt_scale_base (D : D7) (large₂ : SizeData₂ D) : 1 < large₂.sc.b := by sorry
