-- Prove2me | Theorems.hex_fd.hex_67.Thm_GlobalTheory_CompanionTheory_WaveMult_val_mem_GLs
-- name    : GlobalTheory.CompanionTheory.WaveMult.val_mem_GLs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:08:30.800607+00:00
-- url     : https://prove2.me/theorems/fd67e761-7cce-4014-862f-8a3dbd5252fe
-- title:
--   Wave Mult: val mem GLs
-- statement:
--   The Wave Mult construction uses the val mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralConvApplyEq.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralConvApplyEq.lean#L56-L57

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_cc.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralConvApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult

theorem GlobalTheory.CompanionTheory.WaveMult.val_mem_GLs {n : ℕ} (y : G n) : y.val ∈ GLs n := by sorry
