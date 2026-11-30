-- Prove2me | Theorems.hex_e5.hex_11.Thm_GlobalTheory_CompanionTheory_KerFc_ltComm_of_ltSob
-- name    : GlobalTheory.CompanionTheory.KerFc.ltComm_of_ltSob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:57.790587+00:00
-- url     : https://prove2.me/theorems/e511a9b7-db93-5a18-a3e7-e07da541a7da
-- title:
--   Ker Fc: lt Comm of lt Sob
-- statement:
--   The Ker Fc construction uses the lt Comm of lt Sob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateCommutes.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateCommutes.lean#L32-L54

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_fd.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateCommutes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.ltComm_of_ltSob : LtSob → LtComm := by sorry
