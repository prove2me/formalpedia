-- Prove2me | Theorems.hex_f1.hex_43.Thm_GlobalTheory_CompanionTheory_PresSobA_MolBounded_kernel_continuous
-- name    : GlobalTheory.CompanionTheory.PresSobA.MolBounded.kernel_continuous
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:09.016923+00:00
-- url     : https://prove2.me/theorems/f14387a5-c5d2-5dde-841b-19a754292d03
-- title:
--   Mol Bounded: kernel continuous
-- statement:
--   The Mol Bounded construction uses the kernel continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationEvaluationContinuous.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationEvaluationContinuous.lean#L16-L18

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_f0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.MolBounded
open GlobalTheory.CompanionTheory.SobGL.HaarDom
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresSobA.MolBounded.kernel_continuous {φ : Mat n → ℝ} (hφ : Continuous φ) (z : Mat n) :
    Continuous fun u : G n => φ (z * (u⁻¹ : G n).val) := by sorry
