-- Prove2me | Theorems.hex_f3.hex_6e.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_Wm_inv
-- name    : GlobalTheory.CompanionTheory.GodementWeight.measurable_Wm_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:54.332939+00:00
-- url     : https://prove2.me/theorems/f36e2ac5-3719-5c95-a3c6-98f4680339f5
-- title:
--   Godement Weight: measurable Wm inv
-- statement:
--   The Godement Weight construction uses the measurable Wm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L39-L52

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementWeight
open Ad3.LR

theorem GlobalTheory.CompanionTheory.GodementWeight.measurable_Wm_inv (k : ℕ) :
    Measurable (fun h : M22 => Wm k ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) := by sorry
