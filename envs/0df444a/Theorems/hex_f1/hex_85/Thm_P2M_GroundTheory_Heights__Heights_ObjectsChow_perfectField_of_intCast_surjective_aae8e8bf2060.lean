-- Prove2me | Theorems.hex_f1.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_perfectField_of_intCast_surjective_aae8e8bf2060
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_perfectField_of_intCast_surjective_aae8e8bf2060
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:50.198822+00:00
-- url     : https://prove2.me/theorems/f18510a8-1297-525e-aa62-b981d9aa10ce
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow perfect Field of int Cast surjective aae8e8bf2060: P2 M Ground Theory Heights  Heights Objects Chow perfect Field of int Cast surjective aae8e8bf2060
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow perfect Field of int Cast surjective aae8e8bf2060 construction uses the P2 M Ground Theory Heights  Heights Objects Chow perfect Field of int Cast surjective aae8e8bf2060 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L19-L30

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_perfectField_of_intCast_surjective_aae8e8bf2060 (F : Type) [Field F] (p : ℕ) (hp : p.Prime)
    (hs : Function.Surjective (Int.castRingHom F)) (h0 : ((p : ℤ) : F) = 0) : PerfectField F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«perfectField_of_intCast_surjective» := P2M_GroundTheory_Heights__Heights_ObjectsChow_perfectField_of_intCast_surjective_aae8e8bf2060
