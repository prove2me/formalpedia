-- Prove2me | Theorems.hex_ed.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_self_ffd278effa7d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_self_ffd278effa7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:05.392322+00:00
-- url     : https://prove2.me/theorems/ed75ae36-6279-5b7b-96e5-c4b64694839b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing self ffd278effa7d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing self ffd278effa7d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing self ffd278effa7d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pairing self ffd278effa7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L54-L58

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_self_ffd278effa7d (W : Weight L) (n : ℕ) (s : Fin A.n → X → ℂ) (x : X) :
    pairing W n s s x = ((ptNormSq W n s x : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«pairing_self» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_pairing_self_ffd278effa7d
