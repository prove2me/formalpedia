-- Prove2me | Theorems.hex_f3.hex_b5.Thm_PositivityTheory_Xgn_CurveExistence_val_stalk
-- name    : PositivityTheory.Xgn.CurveExistence.val_stalk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:26.336129+00:00
-- url     : https://prove2.me/theorems/f3b59556-a018-56ac-99a6-ee0dca2610ac
-- title:
--   Curve Existence: val stalk
-- statement:
--   The Curve Existence construction uses the val stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveThroughSpecialPoint.lean#L122-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsCurveThroughSpecialPoint.lean#L122-L138

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CurveExistence
open IsLocalRing

theorem PositivityTheory.Xgn.CurveExistence.val_stalk {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hξ : IsCptGen ξ)
    (x : Cpt ξ) {R : Type} [CommRing R] [IsLocalRing R] (φ : X.presheaf.stalk x.1 →+* R)
    (h : genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1)) (σ : X.presheaf.stalk x.1) :
    ValAt ξ (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1) (genMap ξ x σ) (φ σ) ∧
      (IsUnit (φ σ) → unitAt ξ ⟨_, h⟩ (genMap ξ x σ)) := by sorry
