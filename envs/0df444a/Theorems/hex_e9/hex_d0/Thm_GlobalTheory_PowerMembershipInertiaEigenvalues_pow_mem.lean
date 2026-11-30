-- Prove2me | Theorems.hex_e9.hex_d0.Thm_GlobalTheory_PowerMembershipInertiaEigenvalues_pow_mem
-- name    : GlobalTheory.PowerMembershipInertiaEigenvalues.pow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:03:12.186731+00:00
-- url     : https://prove2.me/theorems/e9d0bd7c-fb23-4581-adcf-810272813ff3
-- title:
--   Power Membership Inertia Eigenvalues: pow mem
-- statement:
--   The Power Membership Inertia Eigenvalues construction uses the pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisBis.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisBis.lean#L5-L13

import Mathlib
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerMembershipInertiaEigenvalues

theorem GlobalTheory.PowerMembershipInertiaEigenvalues.pow_mem {k U : Type} [Field k] [AddCommGroup U] [Module k U] (T : Module.End k U)
    (Q : Submodule k U) (hT : ∀ y ∈ Q, (T : U → U) y ∈ Q) (n : ℕ) :
    ∀ y ∈ Q, ((T ^ n : Module.End k U) : U → U) y ∈ Q := by sorry
