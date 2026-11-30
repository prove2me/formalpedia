-- Prove2me | Theorems.hex_f5.hex_aa.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_param_mul
-- name    : GlobalTheory.CompanionTheory.EulerThree.norm_param_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:38.590406+00:00
-- url     : https://prove2.me/theorems/f5aa1784-79ce-43fe-8ae3-d66ad5be2935
-- title:
--   Euler Three: norm param mul
-- statement:
--   The Euler Three construction uses the norm param mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L8-L11

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree

theorem GlobalTheory.CompanionTheory.EulerThree.norm_param_mul {p : ℕ} (hp : 2 ≤ p) {a : ℂ} (ha : ‖a‖ = 1) (s : ℂ) :
    ‖a * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by sorry
