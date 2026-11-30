-- Prove2me | Theorems.hex_e5.hex_d9.Thm_GlobalTheory_ker_free_of_valuationRing
-- name    : GlobalTheory.ker_free_of_valuationRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:35:32.96849+00:00
-- url     : https://prove2.me/theorems/e5d9c53d-c670-5e9b-b580-534905d2cfa0
-- title:
--   Global Theory: ker free of valuation Ring
-- statement:
--   The Global Theory construction uses the ker free of valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L660-L671
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L660-L671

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
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

theorem GlobalTheory.ker_free_of_valuationRing {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    {M₀ M₁ : Type*} [AddCommGroup M₀] [Module O M₀] [AddCommGroup M₁] [Module O M₁]
    [Module.Finite O M₀] [Module.Projective O M₀] [Module.Projective O M₁] (d : M₀ →ₗ[O] M₁) :
    Module.Finite O (LinearMap.ker d) ∧ Module.Free O (LinearMap.ker d) ∧
    (∃ N : Submodule O M₀, IsCompl (LinearMap.ker d) N) ∧
    Bijective (LinearMap.tensorKer F F d) ∧
    Injective (LinearMap.tensorKer (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) d) := by sorry
