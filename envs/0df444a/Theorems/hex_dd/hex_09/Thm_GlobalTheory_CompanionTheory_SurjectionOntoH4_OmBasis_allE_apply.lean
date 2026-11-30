-- Prove2me | Theorems.hex_dd.hex_09.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_OmBasis_allE_apply
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.OmBasis.allE_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:52:50.458404+00:00
-- url     : https://prove2.me/theorems/dd090c04-b323-54cc-accc-6afdac0f1cdc
-- title:
--   Om Basis: all E apply
-- statement:
--   The Om Basis construction uses the all E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonLNegOneEMul.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonLNegOneEMul.lean#L19-L22

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
import Definitions.hex_72.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegOneEMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.OmBasis

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.OmBasis.allE_apply {n d : ℕ} (e : E n d) : (allE : Gam n d) e = 1 := by sorry
