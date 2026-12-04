-- Prove2me | Theorems.hex_e6.hex_79.Thm_GlobalTheory_CompanionTheory_FrobRec_frobU_of_split
-- name    : GlobalTheory.CompanionTheory.FrobRec.frobU_of_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:12:13.150017+00:00
-- url     : https://prove2.me/theorems/e6793ba7-69a0-570f-88c0-cc19849922f1
-- title:
--   Frob Rec: frob U of split
-- statement:
--   The Frob Rec construction uses the frob U of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryFrobeniusReciprocity.lean#L97-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryFrobeniusReciprocity.lean#L97-L116

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_46.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplittingStatement
import Definitions.hex_25.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryFrobeniusReciprocity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobRec

theorem GlobalTheory.CompanionTheory.FrobRec.frobU_of_split (hsplit : BorelSplitU) : FrobU := by sorry
