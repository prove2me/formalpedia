-- Prove2me | Theorems.hex_eb.hex_63.Thm_Formalism_MainNotions_flipTwoThree_firstColumnSpread_nonneg
-- name    : Formalism.MainNotions.flipTwoThree.firstColumnSpread_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:39.68614+00:00
-- url     : https://prove2.me/theorems/eb63983c-4b2e-5f47-9cc4-876ca0d6b9f8
-- title:
--   flip Two Three: first Column Spread nonneg
-- statement:
--   The flip Two Three construction uses the first Column Spread nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L100-L102

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.firstColumnSpread_nonneg (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) : 0 ≤ firstColumnSpread D u τ := by sorry
