-- Prove2me | Theorems.hex_e1.hex_f8.Thm_GlobalTheory_CompanionTheory_Unfolding_hasSum_weight
-- name    : GlobalTheory.CompanionTheory.Unfolding.hasSum_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:20.21639+00:00
-- url     : https://prove2.me/theorems/e1f89b1a-5e09-5b65-ad4e-4c535be71b86
-- title:
--   Unfolding: has Sum weight
-- statement:
--   The Unfolding construction uses the has Sum weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepresentsTransferOneOne.lean#L157-L159

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}

theorem GlobalTheory.CompanionTheory.Unfolding.hasSum_weight {β : ℍ → ℝ} (hβ : IsWt L β) (z : ℍ) :
    HasSum (fun γ : Gamma0 L => β (((γ⁻¹ : Gamma0 L) : SL(2, ℤ)) • z)) 2 := by sorry
