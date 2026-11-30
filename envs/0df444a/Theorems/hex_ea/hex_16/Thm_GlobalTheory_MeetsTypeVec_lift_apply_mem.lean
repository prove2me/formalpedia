-- Prove2me | Theorems.hex_ea.hex_16.Thm_GlobalTheory_MeetsTypeVec_lift_apply_mem
-- name    : GlobalTheory.MeetsTypeVec.lift_apply_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:09:11.546039+00:00
-- url     : https://prove2.me/theorems/ea160f4e-c0d4-503b-845c-39eb39508696
-- title:
--   Meets Type Vec: lift apply mem
-- statement:
--   The Meets Type Vec construction uses the lift apply mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableSubmoduleMeetsCharacterTypeVectors.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableSubmoduleMeetsCharacterTypeVectors.lean#L8-L14

import Mathlib
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_25.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableSubmoduleMeetsCharacterTypeVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MeetsGen
noncomputable section
open GlobalTheory GlobalTheory.MeetsTypeVec

theorem GlobalTheory.MeetsTypeVec.lift_apply_mem {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (φ : G →* Module.End K V) (W : Submodule K V) (hW : ∀ g x, x ∈ W → φ g x ∈ W)
    (a : MonoidAlgebra K G) {x : V} (hx : x ∈ W) :
    MonoidAlgebra.lift K (Module.End K V) G φ a x ∈ W := by sorry
