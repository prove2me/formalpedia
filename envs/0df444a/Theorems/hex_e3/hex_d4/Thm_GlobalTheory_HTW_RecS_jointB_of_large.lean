-- Prove2me | Theorems.hex_e3.hex_d4.Thm_GlobalTheory_HTW_RecS_jointB_of_large
-- name    : GlobalTheory.HTW.RecS.jointB_of_large
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:09.081488+00:00
-- url     : https://prove2.me/theorems/e3d4bdde-3d8a-5db0-a3c2-bf922033a3e7
-- title:
--   Rec S: joint B of large
-- statement:
--   The Rec S construction uses the joint B of large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertLongOrbitWordConditionsOfLargeScale.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertLongOrbitWordConditionsOfLargeScale.lean#L20-L40

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_57.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElevenLeInertOddPrimeImagQuadraticLargeScale
import Definitions.hex_6b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PageLargeScaleBoundsOfLargeScale
import Definitions.hex_49.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceCompletionLeMaxUnramifiedAway2qdStatement
import Definitions.hex_b1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLongOrbitSmallPrimeStatement
import Definitions.hex_6b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersLetterwiseStatement
import Definitions.hex_13.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordConditionsCommonNaturalRepresentationStatement
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditionsStatement
import Definitions.hex_3a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertLongOrbitWordConditionsOfLargeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS

theorem GlobalTheory.HTW.RecS.jointB_of_large : ∀ eps ez C₂ A : ℝ, 0 < eps → 0 < ez → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L)
    (HW : HWOf D.loc), L.sc.eps = eps → L.sc.ez = ez → Pm.CLw ≤ A → x0 ≤ L.sc.x → LocalSituation.adm7 D →
    (∀ i, TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i) → LJ.ConclusionJa D → RecS.JointB L HW C₂ := by sorry
