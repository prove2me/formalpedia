-- Prove2me | Theorems.hex_fa.hex_ab.Thm_GlobalTheory_BKGal_JumpDR_Horiz_const_mem_of_stable
-- name    : GlobalTheory.BKGal.JumpDR.Horiz.const_mem_of_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:56.124871+00:00
-- url     : https://prove2.me/theorems/faabf6f6-9c5f-5702-95bf-1c7832b9ea4b
-- title:
--   Horiz: const mem of stable
-- statement:
--   The Horiz construction uses the const mem of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L10-L39

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz

theorem GlobalTheory.BKGal.JumpDR.Horiz.const_mem_of_stable {R κ : Type} [CommRing R] (hR : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : R))
    (Λ : Submodule R⟦X⟧ (κ → R⟦X⟧)) (α : ℕ) (hα : ∀ h : κ → R⟦X⟧, (X : R⟦X⟧) ^ α • h ∈ Λ)
    (hθ : ∀ v ∈ Λ, (fun k => X * PowerSeries.derivative R (v k)) ∈ Λ) {v : κ → R⟦X⟧} (hv : v ∈ Λ) :
    (fun k => C (constantCoeff (v k))) ∈ Λ := by sorry
