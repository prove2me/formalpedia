-- Prove2me | Theorems.hex_f1.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_VerticalIndex_aeval_mem_sectionMod_cac2c2b56b18
-- name    : P2M_GroundTheory_Heights__Heights_VerticalIndex_aeval_mem_sectionMod_cac2c2b56b18
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:51.818128+00:00
-- url     : https://prove2.me/theorems/f1eb41b5-41eb-540d-988d-e70c6cb85248
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Index aeval mem section Mod cac2c2b56b18: P2 M Ground Theory Heights  Heights Vertical Index aeval mem section Mod cac2c2b56b18
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Index aeval mem section Mod cac2c2b56b18 construction uses the P2 M Ground Theory Heights  Heights Vertical Index aeval mem section Mod cac2c2b56b18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertRIndex.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertRIndex.lean#L17-L19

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

theorem P2M_GroundTheory_Heights__Heights_VerticalIndex_aeval_mem_sectionMod_cac2c2b56b18 (y : (Σ _ : Unit, T) → K') {s : MRing (fun _ : Unit => T)}
    (hs : IsMultiHomog s (fun _ => 1)) : aeval y s ∈ sectionMod y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalIndex».«aeval_mem_sectionMod» := P2M_GroundTheory_Heights__Heights_VerticalIndex_aeval_mem_sectionMod_cac2c2b56b18
