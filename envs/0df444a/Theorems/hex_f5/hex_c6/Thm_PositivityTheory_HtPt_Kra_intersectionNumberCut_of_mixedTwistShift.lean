-- Prove2me | Theorems.hex_f5.hex_c6.Thm_PositivityTheory_HtPt_Kra_intersectionNumberCut_of_mixedTwistShift
-- name    : PositivityTheory.HtPt.Kra.intersectionNumberCut_of_mixedTwistShift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:07:35.937707+00:00
-- url     : https://prove2.me/theorems/f5c6f200-9d07-542d-9489-cbc8d9439886
-- title:
--   Kra: intersection Number Cut of mixed Twist Shift
-- statement:
--   The Kra construction uses the intersection Number Cut of mixed Twist Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/InterNumPointDeg.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/InterNumPointDeg.lean#L30-L32

import Mathlib
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_c1.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFilt
import Definitions.hex_e7.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFiltStep
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_d2.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeVanish
import Definitions.hex_19.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFiniteSections
import Definitions.hex_9f.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeTail
import Definitions.hex_83.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCutRestrLenExact
import Definitions.hex_2f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumCut
import Definitions.hex_56.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumPointDeg
import Definitions.hex_2a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumRestrict
import Definitions.hex_77.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrLenRestrict
import Definitions.hex_c1.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictQuotX
import Definitions.hex_68.hex_82.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InterNumPointDeg
import Theorems.hex_9d.hex_63.Thm_P2M_UpperTheory_Reformulated_B_KleimanIntersectionNumberCut_proof__9272f1faa9bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kra
open GroundTheory.Heights₂.Heights.Kleiman
universe u w

theorem PositivityTheory.HtPt.Kra.intersectionNumberCut_of_mixedTwistShift (h : MixedTwistShift.Statement.{u, w}) : InterNumCut.Statement.{u, w} := by sorry
