-- Prove2me | Theorems.hex_e2.hex_d3.Thm_Formalism_NOK_wStep_mono
-- name    : Formalism.NOK.wStep_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:17:26.249186+00:00
-- url     : https://prove2.me/theorems/e2d30f39-6018-5bdb-8659-47f16d592e14
-- title:
--   NOK: w Step mono
-- statement:
--   The NOK construction uses the w Step mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/WStepContract.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/WStepContract.lean#L5-L19

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.wStep_mono {ℓ H H' lam a a' : ℝ} (hℓ : 3 ≤ ℓ) (hH : H ≤ H') (ha : a ≤ a') :
    WStep ℓ H lam a ≤ WStep ℓ H' lam a' := by sorry
