-- Prove2me | Theorems.hex_e4.hex_23.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:35:24.563039+00:00
-- url     : https://prove2.me/theorems/e4234d77-4bba-42f7-ad89-8322efb3446f
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C 3fc881cfbf25: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C 3fc881cfbf25
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C 3fc881cfbf25 construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C 3fc881cfbf25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L24-L31

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25 (h : HermNorm n) (k : ℕ) {c : ℚ} (hc : c ≠ 0) :
    chowHtAt h k 0 (C c : MvPolynomial (Fin k × Fin n) ℚ) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_C» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25
