-- Prove2me | Theorems.hex_e6.hex_94.Thm_GlobalTheory_CompanionTheory_GelLevi_wordOp_append
-- name    : GlobalTheory.CompanionTheory.GelLevi.wordOp_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:29:29.503488+00:00
-- url     : https://prove2.me/theorems/e6943527-6ef1-509a-92a6-895602b66932
-- title:
--   Gel Levi: word Op append
-- statement:
--   The Gel Levi construction uses the word Op append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L29-L31

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.GelLevi.wordOp_append (T : ι → ι → Module.End R M) (v w : List (ι × ι)) :
    wordOp T (v ++ w) = wordOp T v * wordOp T w := by sorry
