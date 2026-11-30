-- Prove2me | Theorems.hex_fd.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_hyps_fda0f093b273
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_hyps_fda0f093b273
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:33:59.792252+00:00
-- url     : https://prove2.me/theorems/fd1502f2-ede8-41bb-9e7f-18738a788376
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift hyps fda0f093b273: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift hyp
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift hyps fda0f093b273 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Curves Lift hyps fda0f093b273 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OneBlockPnPt.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OneBlockPnPt.lean#L25-L31

import Mathlib
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Theorems.hex_7c.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurves_hyps_e15dd6bc43ab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_hyps_fda0f093b273 (F : Type) [Field F] :
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∧
      NumbersDVR.IsMultiProjPrime (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock
        (IndefiniteRowSideFullHecke.Kleiman2.blockVec (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1) () ∘ (Equiv.refl (Fin (1 + 1))).symm))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelCurvesLift».«hyps» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelCurvesLift_hyps_fda0f093b273
