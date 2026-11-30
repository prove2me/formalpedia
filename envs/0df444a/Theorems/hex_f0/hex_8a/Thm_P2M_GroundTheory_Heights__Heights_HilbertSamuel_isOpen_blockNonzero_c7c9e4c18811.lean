-- Prove2me | Theorems.hex_f0.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_blockNonzero_c7c9e4c18811
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_blockNonzero_c7c9e4c18811
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:00.814957+00:00
-- url     : https://prove2.me/theorems/f08a15ae-7c05-5c9f-bfda-72d0e2213af3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Open block Nonzero c7c9e4c18811: P2 M Ground Theory Heights  Heights Hilbert Samuel is Open block Nonzero c7c9e4c18811
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Open block Nonzero c7c9e4c18811 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Open block Nonzero c7c9e4c18811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L33-L38

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_54.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfIntegralMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter NumberField Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_blockNonzero_c7c9e4c18811 : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isOpen_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isOpen_blockNonzero_c7c9e4c18811
