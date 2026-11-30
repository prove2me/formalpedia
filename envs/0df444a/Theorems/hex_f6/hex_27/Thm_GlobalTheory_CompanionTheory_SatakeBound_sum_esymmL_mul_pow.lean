-- Prove2me | Theorems.hex_f6.hex_27.Thm_GlobalTheory_CompanionTheory_SatakeBound_sum_esymmL_mul_pow
-- name    : GlobalTheory.CompanionTheory.SatakeBound.sum_esymmL_mul_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:16.429414+00:00
-- url     : https://prove2.me/theorems/f627dc5f-1249-5ceb-9656-9bce040c0e22
-- title:
--   Satake Bound: sum esymm L mul pow
-- statement:
--   The Satake Bound construction uses the sum esymm L mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L21-L32

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeBound.sum_esymmL_mul_pow (i : Fin n) :
    ∑ r ∈ Finset.range (n + 1), (-1) ^ r * esymmL n r * varL i ^ (n - r) = 0 := by sorry
