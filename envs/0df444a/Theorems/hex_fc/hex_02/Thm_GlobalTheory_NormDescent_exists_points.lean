-- Prove2me | Theorems.hex_fc.hex_02.Thm_GlobalTheory_NormDescent_exists_points
-- name    : GlobalTheory.NormDescent.exists_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:12.95161+00:00
-- url     : https://prove2.me/theorems/fc02269f-06dd-5f9d-9364-14f78695b0da
-- title:
--   Norm Descent: exists points
-- statement:
--   The Norm Descent construction uses the exists points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L401-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L401-L430

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)

theorem GlobalTheory.NormDescent.exists_points (hL : Laws) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (P : PolAV (Sp K))
    (Q : PolAV (Sp ℂ)) (φ : Q.A.left ⟶ P.A.left) {n : ℕ} (hn : 0 < n) (h : IsPolFibre σ P Q φ) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (i : K →+* k) (P₁ : PolAV (Sp k))
      (φ₁ : P₁.A.left ⟶ P.A.left) (Φ : Q.A.left ⟶ P₁.A.left), (algebraMap k ℂ).comp i = σ ∧ IsPolFibre i P P₁ φ₁ ∧
      IsPolFibre (algebraMap k ℂ) P₁ Q Φ ∧ Φ ≫ φ₁ = φ ∧ ∀ x : 𝟙_ (Over (Sp ℂ)) ⟶ Q.A, x ^ n = 1 →
        ∃ x₁ : 𝟙_ (Over (Sp k)) ⟶ P₁.A, x.left ≫ Φ = spMap (algebraMap k ℂ) ≫ x₁.left := by sorry
