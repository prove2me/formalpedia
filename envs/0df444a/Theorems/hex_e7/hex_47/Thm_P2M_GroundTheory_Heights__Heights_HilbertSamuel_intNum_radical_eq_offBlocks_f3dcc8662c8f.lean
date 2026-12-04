-- Prove2me | Theorems.hex_e7.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNum_radical_eq_offBlocks_f3dcc8662c8f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNum_radical_eq_offBlocks_f3dcc8662c8f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:09.849327+00:00
-- url     : https://prove2.me/theorems/e747563e-0707-4caa-bb5a-0ef9c3db5e30
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel int Num radical eq off Blocks f3dcc8662c8f: P2 M Ground Theory Heights  Heights Hilbert Samuel int Num radical eq off Blocks f3dcc8662c8f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel int Num radical eq off Blocks f3dcc8662c8f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel int Num radical eq off Blocks f3dcc8662c8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L110-L116

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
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
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNum_radical_eq_offBlocks_f3dcc8662c8f (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {n : ℕ} (bs : Fin n → K → ℤ) :
    intNum ℂ I.radical bs =
      intNum ℂ (vanishingIdeal ℂ (zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})) bs := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«intNum_radical_eq_offBlocks» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_intNum_radical_eq_offBlocks_f3dcc8662c8f
