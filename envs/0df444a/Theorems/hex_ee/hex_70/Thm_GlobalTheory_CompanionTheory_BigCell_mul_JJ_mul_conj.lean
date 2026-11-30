-- Prove2me | Theorems.hex_ee.hex_70.Thm_GlobalTheory_CompanionTheory_BigCell_mul_JJ_mul_conj
-- name    : GlobalTheory.CompanionTheory.BigCell.mul_JJ_mul_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:09:38.4483+00:00
-- url     : https://prove2.me/theorems/ee7048cf-6a61-40f2-90e0-99d499dd5adc
-- title:
--   Big Cell: mul JJ mul conj
-- statement:
--   The Big Cell construction uses the mul JJ mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousLowG.lean#L47-L56

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_9e.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLowG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.BigCell.mul_JJ_mul_conj {M : M2 n} (h : InG M) : M * JJ n * Mᴴ = JJ n := by sorry
