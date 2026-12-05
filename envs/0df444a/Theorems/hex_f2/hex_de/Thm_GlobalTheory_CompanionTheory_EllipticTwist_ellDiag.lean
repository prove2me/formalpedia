-- Prove2me | Theorems.hex_f2.hex_de.Thm_GlobalTheory_CompanionTheory_EllipticTwist_ellDiag
-- name    : GlobalTheory.CompanionTheory.EllipticTwist.ellDiag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:35:41.935+00:00
-- url     : https://prove2.me/theorems/f2de373c-3504-563a-87bc-f68ac6f6bf7a
-- title:
--   Elliptic Twist: ell Diag
-- statement:
--   The Elliptic Twist construction uses the ell Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigenbasis.lean#L83-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigenbasis.lean#L83-L161

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_cb.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigenbasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllipticTwist
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.EllipticTwist.ellDiag : EllDiag := by sorry
