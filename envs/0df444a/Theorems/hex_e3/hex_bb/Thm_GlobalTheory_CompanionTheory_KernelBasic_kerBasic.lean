-- Prove2me | Theorems.hex_e3.hex_bb.Thm_GlobalTheory_CompanionTheory_KernelBasic_kerBasic
-- name    : GlobalTheory.CompanionTheory.KernelBasic.kerBasic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:05:35.996401+00:00
-- url     : https://prove2.me/theorems/e3bb1aaa-5335-4f66-b7ee-19410dd44f8a
-- title:
--   Kernel Basic: ker Basic
-- statement:
--   The Kernel Basic construction uses the ker Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteOfCompact.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteOfCompact.lean#L86-L90

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_3b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KernelBasic

theorem GlobalTheory.CompanionTheory.KernelBasic.kerBasic : KerBasic := by sorry
