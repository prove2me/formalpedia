-- Prove2me | Theorems.hex_ed.hex_01.Thm_GlobalTheory_CompanionTheory_Twist_FullRank_norm_det_le_factorial_mul_prod
-- name    : GlobalTheory.CompanionTheory.Twist.FullRank.norm_det_le_factorial_mul_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:58.401693+00:00
-- url     : https://prove2.me/theorems/ed01bb64-bd7d-4c7e-9f8a-c396a6b1385c
-- title:
--   Full Rank: norm det le factorial mul prod
-- statement:
--   The Full Rank construction uses the norm det le factorial mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean#L9-L21

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Twist GlobalTheory.CompanionTheory.Twist.FullRank

theorem GlobalTheory.CompanionTheory.Twist.FullRank.norm_det_le_factorial_mul_prod {a : ℕ} (P : Matrix (Fin a) (Fin a) ℂ) (c : Fin a → ℝ)
    (hc : ∀ r s, ‖P r s‖ ≤ c r) : ‖P.det‖ ≤ a.factorial * ∏ r, c r := by sorry
