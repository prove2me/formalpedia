-- Prove2me | Theorems.hex_ea.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_pow_mul_mem_sec_d06e707291a6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_pow_mul_mem_sec_d06e707291a6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:27.041259+00:00
-- url     : https://prove2.me/theorems/ea37a1ba-9d48-5e3a-9d5c-c4f8c9311e0f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound pow mul mem sec d06e707291a6: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound pow mul mem sec d06e707291
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound pow mul mem sec d06e707291a6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Step Bound pow mul mem sec d06e707291a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepBound.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockStepBound.lean#L36-L50

import Mathlib
import Definitions.hex_b4.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepBound
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_c7.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepBound
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_pow_mul_mem_sec_d06e707291a6 {x x' : Ix κ → Ω} {M : ℕ} (hM : ∀ s ∈ sec ℤ x' 1, (M : Ω) * s ∈ sec ℤ x 1) :
    ∀ n : ℕ, ∀ s ∈ sec ℤ x' n, (M : Ω) ^ n * s ∈ sec ℤ x n
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockStepBound».«pow_mul_mem_sec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepBound_pow_mul_mem_sec_d06e707291a6
