-- Prove2me | Theorems.hex_e6.hex_60.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_le_of_sq_le_quad_e0a16557b536
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_le_of_sq_le_quad_e0a16557b536
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:06:06.089691+00:00
-- url     : https://prove2.me/theorems/e660a866-cc14-5864-ae8f-dc081afe2b0e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson le of sq le quad e0a16557b536: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson le of sq le quad e0a16557b536
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson le of sq le quad e0a16557b536 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson le of sq le quad e0a16557b536 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L201-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L201-L209

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_le_of_sq_le_quad_e0a16557b536 (A B s E : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hs0 : 0 ≤ s) (hE0 : 0 ≤ E)
    (h : B ^ 2 ≤ s ^ 2 * A ^ 2 + E * A * B) : B ≤ (s + E) * A := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«le_of_sq_le_quad» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_le_of_sq_le_quad_e0a16557b536
