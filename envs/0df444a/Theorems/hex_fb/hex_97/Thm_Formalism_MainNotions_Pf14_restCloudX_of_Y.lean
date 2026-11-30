-- Prove2me | Theorems.hex_fb.hex_97.Thm_Formalism_MainNotions_Pf14_restCloudX_of_Y
-- name    : Formalism.MainNotions.Pf14.restCloudX_of_Y
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:36:25.605943+00:00
-- url     : https://prove2.me/theorems/fb9760b0-36f3-5b5d-9362-495fd7ea4a60
-- title:
--   Pf14: rest Cloud X of Y
-- statement:
--   The Pf14 construction uses the rest Cloud X of Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RestCloudXOfY.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RestCloudXOfY.lean#L70-L89

import Definitions.hex_66.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_OrdMaxRest
import Definitions.hex_9c.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RestCloudXOfY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial

theorem Formalism.MainNotions.Pf14.restCloudX_of_Y (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hY : RestCloudY D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RestCloudX D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by sorry
