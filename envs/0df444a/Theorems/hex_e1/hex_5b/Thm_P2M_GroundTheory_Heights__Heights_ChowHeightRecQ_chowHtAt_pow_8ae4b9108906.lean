-- Prove2me | Theorems.hex_e1.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_pow_8ae4b9108906
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_pow_8ae4b9108906
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:29:07.349866+00:00
-- url     : https://prove2.me/theorems/e15b56c4-efeb-5ba2-9654-d14c0052c6c9
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At pow 8ae4b9108906: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At pow 8ae4b9108906
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At pow 8ae4b9108906 construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At pow 8ae4b9108906 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L50-L59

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

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_pow_8ae4b9108906 (h : HermNorm n) {k : ℕ} (d : ℕ) {g : MvPolynomial (Fin k × Fin n) ℚ} (hg : g ≠ 0)
    (m : ℕ) : chowHtAt h k (m * d) (g ^ m) = m * chowHtAt h k d g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_pow» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_pow_8ae4b9108906
