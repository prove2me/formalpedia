-- Prove2me | Theorems.hex_e0.hex_e3.Thm_GlobalTheory_CompanionTheory_ChamberInd_nrm_pos
-- name    : GlobalTheory.CompanionTheory.ChamberInd.nrm_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:07.636842+00:00
-- url     : https://prove2.me/theorems/e0e3a24a-0ce5-5b96-bd60-142e88d93b57
-- title:
--   Chamber Ind: nrm pos
-- statement:
--   The Chamber Ind construction uses the nrm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryChamberDecomposition.lean#L16-L17

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryChamberDecomposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChamberInd
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.ChamberInd.nrm_pos (χ : Fin m → ℂˣ) (i : Fin m) : 0 < nrm χ i := by sorry
