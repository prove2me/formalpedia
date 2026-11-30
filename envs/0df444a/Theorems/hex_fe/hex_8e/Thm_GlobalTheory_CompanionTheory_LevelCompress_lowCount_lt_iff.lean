-- Prove2me | Theorems.hex_fe.hex_8e.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_lt_iff
-- name    : GlobalTheory.CompanionTheory.LevelCompress.lowCount_lt_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:09.490178+00:00
-- url     : https://prove2.me/theorems/fe8e67dc-8037-5c3d-9977-9ca7bd119242
-- title:
--   Level Compress: low Count lt iff
-- statement:
--   The Level Compress construction uses the low Count lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealCompression.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealCompression.lean#L41-L47

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelCompress
open PositivityTheory.RgBcC.RealD
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LevelCompress.lowCount_lt_iff {lev : Fin n → ℕ} {a b : Fin n} :
    lowCount lev a < lowCount lev b ↔ lev a < lev b := by sorry
