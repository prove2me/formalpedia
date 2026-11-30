-- Prove2me | Theorems.hex_ef.hex_93.Thm_GlobalTheory_CompanionTheory_Rodier_LeviPart_pos_lt
-- name    : GlobalTheory.CompanionTheory.Rodier.LeviPart.pos_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:20:48.112129+00:00
-- url     : https://prove2.me/theorems/ef937638-3a0b-51c4-a485-5f423d967a42
-- title:
--   Levi Part: pos lt
-- statement:
--   The Levi Part construction uses the pos lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellLeviUnipotentConjugation.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellLeviUnipotentConjugation.lean#L45-L47

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_40.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellLeviUnipotentConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.LeviPart
variable {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N)

theorem GlobalTheory.CompanionTheory.Rodier.LeviPart.pos_lt (a : Fin h) (i j : Fin (d a)) : pos d hd ⟨a, i⟩ < pos d hd ⟨a, j⟩ ↔ i < j := by sorry
