-- Prove2me | Theorems.hex_fd.hex_7d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_dataAt_center
-- name    : FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.dataAt_center
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:26:44.599008+00:00
-- url     : https://prove2.me/theorems/fd7d2231-18e8-5f55-8c2a-fa055afe85db
-- title:
--   Marked Blowup Sequence Data: data At center
-- statement:
--   The Marked Blowup Sequence Data construction uses the data At center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MarkedSchemeWithCenter.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MarkedSchemeWithCenter.lean#L108-L109

import Mathlib
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_84.hex_51.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MarkedSchemeWithCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.dataAt_center (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.dataAt i).center = s.toBlowupSequenceData.center i := by sorry

attribute [defeq] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.dataAt_center
