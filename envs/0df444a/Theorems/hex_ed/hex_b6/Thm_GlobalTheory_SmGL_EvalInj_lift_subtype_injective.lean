-- Prove2me | Theorems.hex_ed.hex_b6.Thm_GlobalTheory_SmGL_EvalInj_lift_subtype_injective
-- name    : GlobalTheory.SmGL.EvalInj.lift_subtype_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:22:00.72354+00:00
-- url     : https://prove2.me/theorems/edb61ad7-918d-5afb-ab76-1cedd3752389
-- title:
--   Eval Inj: lift subtype injective
-- statement:
--   The Eval Inj construction uses the lift subtype injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveTensorLiftEquivariantMapsOfIrreducible.lean#L89-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveTensorLiftEquivariantMapsOfIrreducible.lean#L89-L120

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.EvalInj
open ValuativeRel Topology

theorem GlobalTheory.SmGL.EvalInj.lift_subtype_injective :
    ∀ (H X Y : Type) [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      (τ : Representation ℂ H X) (ρ : Representation ℂ H Y), ρ.IsIrreducible →
      (∀ T : ρ.IntertwiningMap ρ, ∃ c : ℂ, ∀ v, T v = c • v) →
      ∀ (M : Submodule ℂ (Y →ₗ[ℂ] X)), (∀ φ ∈ M, ∀ g v, φ (ρ g v) = τ g (φ v)) →
      Function.Injective (TensorProduct.lift M.subtype) := by sorry
