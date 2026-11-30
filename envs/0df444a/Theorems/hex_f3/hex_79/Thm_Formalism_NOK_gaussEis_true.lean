-- Prove2me | Theorems.hex_f3.hex_79.Thm_Formalism_NOK_gaussEis_true
-- name    : Formalism.NOK.gaussEis_true
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:38:37.983631+00:00
-- url     : https://prove2.me/theorems/f3792372-c3a2-4c47-8a6f-38c252028659
-- title:
--   NOK: gauss Eis true
-- statement:
--   The NOK construction uses the gauss Eis true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/GaussBasic.lean#L45-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/GaussBasic.lean#L45-L96

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open scoped ENNReal
open IsDiscreteValuationRing

theorem Formalism.NOK.gaussEis_true : GaussEis := by sorry
