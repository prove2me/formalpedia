-- Prove2me | Theorems.hex_dd.hex_3c.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_congr
-- name    : GroundTheory.PAdicHodge.PhiModule.isPhiModule_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:28:55.677741+00:00
-- url     : https://prove2.me/theorems/dd3cd3fd-f2a3-4832-8ec4-5c9586d84d60
-- title:
--   Phi Module: is Phi Module congr
-- statement:
--   The Phi Module construction uses the is Phi Module congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L51-L56

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.PAdicHodge.PhiModule.isPhiModule_congr {M₂ : Type*} [AddCommGroup M₂] [Module R M₂] [Module.Free R M]
    [Module.Finite R M] (e : M ≃ₗ[R] M₂) {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}
    (he : ∀ x, e (Φ x) = Φ₂ (e x)) : IsPhiModule Φ ↔ IsPhiModule Φ₂ := by sorry
