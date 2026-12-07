-- Prove2me | Theorems.hex_e2.hex_11.Thm_GlobalTheory_CompanionTheory_HalfInt_poly_le_exp
-- name    : GlobalTheory.CompanionTheory.HalfInt.poly_le_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:36.382078+00:00
-- url     : https://prove2.me/theorems/e21199dc-d322-5e15-9c94-65c50ed2036e
-- title:
--   Half Int: poly le exp
-- statement:
--   The Half Int construction uses the poly le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HalfIntegralEisensteinContinuation.lean#L39-L56

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt

theorem GlobalTheory.CompanionTheory.HalfInt.poly_le_exp (p : ℕ) (b : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, |s.re| ≤ b →
    (1 + ‖s‖) ^ p ≤ D * Real.exp (p * s.im ^ 2) := by sorry
