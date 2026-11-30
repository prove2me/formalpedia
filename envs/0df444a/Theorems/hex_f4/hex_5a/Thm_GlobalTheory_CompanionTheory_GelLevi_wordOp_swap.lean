-- Prove2me | Theorems.hex_f4.hex_5a.Thm_GlobalTheory_CompanionTheory_GelLevi_wordOp_swap
-- name    : GlobalTheory.CompanionTheory.GelLevi.wordOp_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:00:06.73173+00:00
-- url     : https://prove2.me/theorems/f45ac0bf-a251-5003-a592-005a2095c87d
-- title:
--   Gel Levi: word Op swap
-- statement:
--   The Gel Levi construction uses the word Op swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L43-L57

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

theorem GlobalTheory.CompanionTheory.GelLevi.wordOp_swap (T : ι → ι → Module.End R M)
    (comm : ∀ a b c d, T a b * T c d - T c d * T a b =
      (if b = c then T a d else 0) - (if d = a then T c b else 0))
    (q t : List (ι × ι)) (a b c d : ι) :
    wordOp T (q ++ (a, b) :: (c, d) :: t) = wordOp T (q ++ (c, d) :: (a, b) :: t) +
      (if b = c then wordOp T (q ++ (a, d) :: t) else 0) -
      (if d = a then wordOp T (q ++ (c, b) :: t) else 0) := by sorry
