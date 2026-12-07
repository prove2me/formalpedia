-- Prove2me | Theorems.hex_f9.hex_24.Thm_GlobalTheory_CompanionTheory_AdjointLift_anOf
-- name    : GlobalTheory.CompanionTheory.AdjointLift.anOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:18.173695+00:00
-- url     : https://prove2.me/theorems/f924b916-e0cc-50a1-a000-f8431334959c
-- title:
--   Adjoint Lift: an Of
-- statement:
--   The Adjoint Lift construction uses the an Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleCharacterInv.lean#L86-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleCharacterInv.lean#L86-L114

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_9b.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCharacterInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S
open GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjointLift

theorem GlobalTheory.CompanionTheory.AdjointLift.anOf : AnOf := by sorry
