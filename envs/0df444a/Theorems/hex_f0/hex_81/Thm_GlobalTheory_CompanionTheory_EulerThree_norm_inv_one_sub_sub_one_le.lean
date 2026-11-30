-- Prove2me | Theorems.hex_f0.hex_81.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_inv_one_sub_sub_one_le
-- name    : GlobalTheory.CompanionTheory.EulerThree.norm_inv_one_sub_sub_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:15.871327+00:00
-- url     : https://prove2.me/theorems/f081019e-1403-4e7b-9093-dd3104baa0b9
-- title:
--   Euler Three: norm inv one sub sub one le
-- statement:
--   The Euler Three construction uses the norm inv one sub sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L29-L43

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

theorem GlobalTheory.CompanionTheory.EulerThree.norm_inv_one_sub_sub_one_le {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ‖(1 - x)⁻¹ - 1‖ ≤ 2 * ‖x‖ := by sorry
