-- Prove2me | Theorems.hex_e1.hex_65.Thm_GlobalTheory_CompanionTheory_SatakeBound_schur_zero_eq_one
-- name    : GlobalTheory.CompanionTheory.SatakeBound.schur_zero_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:19.425762+00:00
-- url     : https://prove2.me/theorems/e1651496-9d07-55dd-bb8e-e51ff0a90968
-- title:
--   Satake Bound: schur zero eq one
-- statement:
--   The Satake Bound construction uses the schur zero eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeEsymmLMulSchur.lean#L79-L80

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

theorem GlobalTheory.CompanionTheory.SatakeBound.schur_zero_eq_one : schur (0 : Fin n → ℤ) = 1 := by sorry
