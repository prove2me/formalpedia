-- Prove2me | Theorems.hex_f4.hex_9e.Thm_GlobalTheory_CompanionTheory_EllipticTwist_theta_inv_val
-- name    : GlobalTheory.CompanionTheory.EllipticTwist.theta_inv_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:35:03.835265+00:00
-- url     : https://prove2.me/theorems/f49ed200-93fe-56a1-a3e9-4fdb2a319af3
-- title:
--   Elliptic Twist: theta inv val
-- statement:
--   The Elliptic Twist construction uses the theta inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigenbasis.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigenbasis.lean#L54-L56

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

theorem GlobalTheory.CompanionTheory.EllipticTwist.theta_inv_val (g : GL (Fin n) ℂ) :
    ((thetaR (starRingEnd ℂ) n g)⁻¹).val = g.valᴴ := by sorry
