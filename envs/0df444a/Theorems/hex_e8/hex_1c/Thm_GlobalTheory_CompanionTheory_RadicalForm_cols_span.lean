-- Prove2me | Theorems.hex_e8.hex_1c.Thm_GlobalTheory_CompanionTheory_RadicalForm_cols_span
-- name    : GlobalTheory.CompanionTheory.RadicalForm.cols_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:57.85808+00:00
-- url     : https://prove2.me/theorems/e81c8ddb-a50f-599a-a10a-b8743f8584f5
-- title:
--   Radical Form: cols span
-- statement:
--   The Radical Form construction uses the cols span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RadicalSubspaceFacts.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RadicalSubspaceFacts.lean#L14-L18

import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_c2.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RadicalSubspaceFacts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RadicalForm
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.RadicalForm.cols_span (S : Submodule K (Fin n → K)) : Submodule.span K (Set.range (cols S)) = S := by sorry
