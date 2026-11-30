-- Prove2me | Theorems.hex_fb.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_VerticalIndex_genIndex_eq_card_b8dd9859178c
-- name    : P2M_GroundTheory_Heights__Heights_VerticalIndex_genIndex_eq_card_b8dd9859178c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:52.450296+00:00
-- url     : https://prove2.me/theorems/fbf53599-ff26-521d-87bd-691de0f55982
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Index gen Index eq card b8dd9859178c: P2 M Ground Theory Heights  Heights Vertical Index gen Index eq card b8dd9859178c
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Index gen Index eq card b8dd9859178c construction uses the P2 M Ground Theory Heights  Heights Vertical Index gen Index eq card b8dd9859178c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertRIndex.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertRIndex.lean#L36-L43

import Mathlib
import Definitions.hex_9d.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertRIndexSteps
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertRIndex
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalIndex
variable {T : Type} [Fintype T] {K' : Type} [Field K']
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_VerticalIndex_genIndex_eq_card_b8dd9859178c (y : (Σ _ : Unit, T) → K') {x : K'} (hx : x ∈ sectionMod y) :
    genIndex (chartLat y (fun _ => 1) 1) (curveMul y x) = Nat.card (sectionQuot y x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalIndex».«genIndex_eq_card» := P2M_GroundTheory_Heights__Heights_VerticalIndex_genIndex_eq_card_b8dd9859178c
