-- Prove2me | Theorems.hex_e4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_isOpenPosMeasure_4d923ce45bd2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_isOpenPosMeasure_4d923ce45bd2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:44.823882+00:00
-- url     : https://prove2.me/theorems/e4cc0e7f-1ba1-5acb-b371-bfc24d221726
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing is Open Pos Measure 4d923ce45bd2: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing is Open Pos Measure 4d923ce45bd2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing is Open Pos Measure 4d923ce45bd2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing is Open Pos Measure 4d923ce45bd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L105-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L105-L139

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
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
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_isOpenPosMeasure_4d923ce45bd2 (dV : SmoothVolume A) : dV.μ.IsOpenPosMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«isOpenPosMeasure» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_isOpenPosMeasure_4d923ce45bd2
