-- Prove2me | Theorems.hex_e8.hex_6f.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_inv_entry
-- name    : GlobalTheory.CompanionTheory.GodementWeight.measurable_inv_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:33.369102+00:00
-- url     : https://prove2.me/theorems/e86fca48-9997-515a-9733-4f6ea90512f7
-- title:
--   Godement Weight: measurable inv entry
-- statement:
--   The Godement Weight construction uses the measurable inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L16-L26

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

theorem GlobalTheory.CompanionTheory.GodementWeight.measurable_inv_entry (i j : Fin 2) :
    Measurable (fun h : M22 => ((Matrix.of h)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) i j) := by sorry
