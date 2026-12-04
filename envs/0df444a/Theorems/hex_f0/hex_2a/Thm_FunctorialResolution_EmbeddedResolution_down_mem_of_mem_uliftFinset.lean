-- Prove2me | Theorems.hex_f0.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_down_mem_of_mem_uliftFinset
-- name    : FunctorialResolution.EmbeddedResolution.down_mem_of_mem_uliftFinset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:06:17.154151+00:00
-- url     : https://prove2.me/theorems/f02a4be2-277f-555f-b0ab-081745f46264
-- title:
--   Embedded Resolution: down mem of mem ulift Finset
-- statement:
--   The Embedded Resolution construction uses the down mem of mem ulift Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/AffineSpaceCoordinateBlowup.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/AffineSpaceCoordinateBlowup.lean#L38-L40

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_c0.hex_b9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_AffineSpaceCoordinateBlowup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
universe u

theorem FunctorialResolution.EmbeddedResolution.down_mem_of_mem_uliftFinset {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ uliftFinset.{u} m S) : x.down ∈ S := by sorry
