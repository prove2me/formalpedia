-- Prove2me | Theorems.hex_f3.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalBergmanBound_proof_2ef375dbbd99
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalBergmanBound_proof_2ef375dbbd99
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:18:59.862431+00:00
-- url     : https://prove2.me/theorems/f3728f50-df9d-55ce-a5fa-7ae4ef770830
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Local Bergman Bound proof 2ef375dbbd99: P2 M Ground Theory Heights  Heights Hilbert Samuel Local Bergman Bound proof 2ef375dbbd99
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Local Bergman Bound proof 2ef375dbbd99 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Local Bergman Bound proof 2ef375dbbd99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean#L23-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean#L23-L91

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalBergmanBound_proof_2ef375dbbd99 (hC : ChartBergmanBound.Statement) :
    LocalBergmanBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocalBergmanBound».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalBergmanBound_proof_2ef375dbbd99
