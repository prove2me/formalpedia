-- Prove2me | Theorems.hex_f0.hex_e5.Thm_GlobalTheory_CompanionTheory_HalfIntZero_cont_zero
-- name    : GlobalTheory.CompanionTheory.HalfIntZero.cont_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:19.353194+00:00
-- url     : https://prove2.me/theorems/f0e58a4d-35d8-5fc0-b5df-77c5d0d76301
-- title:
--   Half Int Zero: cont zero
-- statement:
--   The Half Int Zero construction uses the cont zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L129-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumFloorHalf.lean#L129-L183

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumFloorHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntZero
variable {M : ℕ} [NeZero M]

theorem GlobalTheory.CompanionTheory.HalfIntZero.cont_zero (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (HP (-1)))
    (hGs : ∀ s : ℂ, 1 < s.re → G s = (s - 1) * LSeries (fun n : ℕ => (c ^ 2) (n : ZMod M)) s) :
    G 0 = 0 := by sorry
