-- Prove2me | Theorems.hex_e3.hex_d6.Thm_GroundTheory_PAdicHodge_PhiModule_IsEquivariant_quotKerEquivRange
-- name    : GroundTheory.PAdicHodge.PhiModule.IsEquivariant.quotKerEquivRange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:48:21.969756+00:00
-- url     : https://prove2.me/theorems/e3d642ad-725e-5c84-91e1-eed9e6342c1d
-- title:
--   Is Equivariant: quot Ker Equiv Range
-- statement:
--   The Is Equivariant construction uses the quot Ker Equiv Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L262-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L262-L267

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
variable {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
variable {f : M →ₗ[R] M₂} {Φ : M →ₛₗ[φ] M} {Φ₂ : M₂ →ₛₗ[φ] M₂}

theorem GroundTheory.PAdicHodge.PhiModule.IsEquivariant.quotKerEquivRange (hf : IsEquivariant f Φ Φ₂) (x : M ⧸ LinearMap.ker f) :
    f.quotKerEquivRange (quot Φ _ hf.isStable_ker x) =
      restrict Φ₂ _ hf.isStable_range (f.quotKerEquivRange x) := by sorry
