-- Prove2me | Theorems.hex_dd.hex_0e.Thm_P2M_FunctorialResolution_EmbeddedResolution_strictTransform__eq_saturation__8e7c363f46bf
-- name    : P2M_FunctorialResolution_EmbeddedResolution_strictTransform__eq_saturation__8e7c363f46bf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:08:13.329131+00:00
-- url     : https://prove2.me/theorems/dd0ecd2f-c3fb-5bf7-96a1-cffe6ffbd3a2
-- title:
--   P2 M Functorial Resolution Embedded Resolution strict Transform  eq saturation  8e7c363f46bf: P2 M Functorial Resolution Embedded Resolution strict Transform  eq saturation  8e7c363f46bf
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution strict Transform  eq saturation  8e7c363f46bf construction uses the P2 M Functorial Resolution Embedded Resolution strict Transform  eq saturation  8e7c363f46bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IteratedBlowups/Saturation.lean#L38-L40

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_FunctorialResolution_EmbeddedResolution_strictTransform__eq_saturation__8e7c363f46bf {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    strictTransformι π Z D = saturationι (Z.comap π) (D.comap π) := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«strictTransformι_eq_saturationι» := P2M_FunctorialResolution_EmbeddedResolution_strictTransform__eq_saturation__8e7c363f46bf
