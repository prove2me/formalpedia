-- Prove2me | Theorems.hex_ef.hex_eb.Thm_GlobalTheory_InertiaFixedDVR_isDiscreteValuationRing_fixedField_inertia
-- name    : GlobalTheory.InertiaFixedDVR.isDiscreteValuationRing_fixedField_inertia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:15:29.488347+00:00
-- url     : https://prove2.me/theorems/efeb6c20-a7e1-5f37-bb8d-ea0661c2cde7
-- title:
--   Inertia Fixed DVR: is Discrete Valuation Ring fixed Field inertia
-- statement:
--   The Inertia Fixed DVR construction uses the is Discrete Valuation Ring fixed Field inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDiscreteValuationRingFixedFieldInertia.lean#L16-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDiscreteValuationRingFixedFieldInertia.lean#L16-L124

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_61.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedFieldMaximalIdealDvdUniformizer
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemDivUniformizerPow
import Definitions.hex_bb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingFixedFieldInertia
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaFixedDVR

theorem GlobalTheory.InertiaFixedDVR.isDiscreteValuationRing_fixedField_inertia : ∀ (R K Ω : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (V : ValuationSubring Ω), IsAbove R K V.toSubring →
    IsDiscreteValuationRing (V.comap (algebraMap (IntermediateField.fixedField (inertia K V)) Ω)) := by sorry
