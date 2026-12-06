-- Prove2me | Theorems.hex_ff.hex_b2.Thm_GlobalTheory_T_volume_maximalCompact_inter_isotropicFlagLevi
-- name    : GlobalTheory.T.volume_maximalCompact_inter_isotropicFlagLevi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:39:23.330531+00:00
-- url     : https://prove2.me/theorems/ffb22cab-b0a7-55d8-870d-597006d4b6d7
-- title:
--   T: volume maximal Compact inter isotropic Flag Levi
-- statement:
--   The T construction uses the volume maximal Compact inter isotropic Flag Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeMaximalCompactInterIsotropicFlagLeviStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeMaximalCompactInterIsotropicFlagLeviStatement.lean#L6-L7

import Mathlib
import Definitions.hex_23.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLevi
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLeviStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volume_maximalCompact_inter_isotropicFlagLevi : ∀ (n : ℕ) (ε : Fin n → Bool) (p q : ℕ), (univ.filter fun a => ε a = true).card = p → (univ.filter fun a => ε a = false).card = q → ∀ (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∀ μ, IsGaugeSub (maxK ε ∩ flagM ε W) ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) μ → μ Set.univ = ENNReal.ofReal ((∏ i, volU (j i) * (2 : ℝ) ^ (((j i : ℝ)) ^ 2 / 2)) * volU (p - ∑ i, j i) * volU (q - ∑ i, j i)) := by sorry
