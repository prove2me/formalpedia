-- Prove2me | Theorems.hex_ea.hex_de.Thm_GlobalTheory_exists_bound_iteratedFDeriv_snd_of_isCompact_prod
-- name    : GlobalTheory.exists_bound_iteratedFDeriv_snd_of_isCompact_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:14.415949+00:00
-- url     : https://prove2.me/theorems/eade4073-9e77-5dcf-9fe9-d0e4e29de45d
-- title:
--   Global Theory: exists bound iterated FDeriv snd of is Compact prod
-- statement:
--   The Global Theory construction uses the exists bound iterated FDeriv snd of is Compact prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFderivParametricUniformBound.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFderivParametricUniformBound.lean#L7-L37

import Mathlib
import Definitions.hex_16.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFderivParametricUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.exists_bound_iteratedFDeriv_snd_of_isCompact_prod :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (ℝ × E)} {Φ : ℝ × E → F} {A : Set ℝ} {K : Set E}, IsOpen S → ContDiffOn ℝ ∞ Φ S → IsCompact A → IsCompact K → A ×ˢ K ⊆ S → ∀ k : ℕ, ∃ M : ℝ, ∀ ε ∈ A, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (fun y => Φ (ε, y)) x‖ ≤ M := by sorry
