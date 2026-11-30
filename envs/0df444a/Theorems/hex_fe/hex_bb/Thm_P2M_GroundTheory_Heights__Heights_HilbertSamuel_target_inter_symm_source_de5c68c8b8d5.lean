-- Prove2me | Theorems.hex_fe.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_target_inter_symm_source_de5c68c8b8d5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_target_inter_symm_source_de5c68c8b8d5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:35.530415+00:00
-- url     : https://prove2.me/theorems/febb3403-63d5-5dcb-b00e-419346aa58d4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel target inter symm source de5c68c8b8d5: P2 M Ground Theory Heights  Heights Hilbert Samuel target inter symm source de5c68c8b8d5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel target inter symm source de5c68c8b8d5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel target inter symm source de5c68c8b8d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean#L19-L21

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_72.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ContDiff
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_target_inter_symm_source_de5c68c8b8d5 (A : FinHolAtlas D X) (j : Fin A.n) :
    (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart j).source = (A.chart j).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«target_inter_symm_source» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_target_inter_symm_source_de5c68c8b8d5
