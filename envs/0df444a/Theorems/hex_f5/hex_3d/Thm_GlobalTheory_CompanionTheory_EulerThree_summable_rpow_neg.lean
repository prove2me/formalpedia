-- Prove2me | Theorems.hex_f5.hex_3d.Thm_GlobalTheory_CompanionTheory_EulerThree_summable_rpow_neg
-- name    : GlobalTheory.CompanionTheory.EulerThree.summable_rpow_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:22:23.727848+00:00
-- url     : https://prove2.me/theorems/f53dd289-47a7-4188-8fad-2047a2a476bb
-- title:
--   Euler Three: summable rpow neg
-- statement:
--   The Euler Three construction uses the summable rpow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L102-L104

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
variable {ι : Type*} {p : ι → ℕ} {a b c : ι → ℂ}

theorem GlobalTheory.CompanionTheory.EulerThree.summable_rpow_neg (hinj : Function.Injective p) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun i => (p i : ℝ) ^ (-σ) := by sorry
