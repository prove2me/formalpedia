-- Prove2me | Theorems.hex_fb.hex_ce.Thm_GlobalTheory_Semicont_ker_of_valuationRing
-- name    : GlobalTheory.Semicont.ker_of_valuationRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:49:59.45425+00:00
-- url     : https://prove2.me/theorems/fbcee043-8ef9-5a15-a391-d8c0f7ba153f
-- title:
--   Semicont: ker of valuation Ring
-- statement:
--   The Semicont construction uses the ker of valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L348-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L348-L363

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {M₀ M₁ : Type*}
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]

theorem GlobalTheory.Semicont.ker_of_valuationRing [Module.Finite R M₀] [Module.IsTorsionFree R M₀]
    [Module.IsTorsionFree R M₁] (d : M₀ →ₗ[R] M₁) :
    Module.Free R (LinearMap.range d) ∧
    Module.Finite R (LinearMap.ker d) ∧ Module.Free R (LinearMap.ker d) ∧
    (∃ N : Submodule R M₀, IsCompl (LinearMap.ker d) N) ∧
    ∀ (S N : Type*) [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N] [Module S N]
      [IsScalarTower R S N], Injective (LinearMap.tensorKer S N d) ∧
        (Module.Flat R N → Bijective (LinearMap.tensorKer S N d)) := by sorry
