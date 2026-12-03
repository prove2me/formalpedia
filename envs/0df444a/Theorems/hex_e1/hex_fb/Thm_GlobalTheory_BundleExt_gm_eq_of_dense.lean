-- Prove2me | Theorems.hex_e1.hex_fb.Thm_GlobalTheory_BundleExt_gm_eq_of_dense
-- name    : GlobalTheory.BundleExt.gm_eq_of_dense
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:10:56.359565+00:00
-- url     : https://prove2.me/theorems/e1fb8627-ee89-5a3a-af5c-d46895e59649
-- title:
--   Bundle Ext: gm eq of dense
-- statement:
--   The Bundle Ext construction uses the gm eq of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsBundleIsoExtendingGeneric.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsBundleIsoExtendingGeneric.lean#L205-L212

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}

theorem GlobalTheory.BundleExt.gm_eq_of_dense (q₀ : X₀ ⟶ X) [QuasiCompact q₀] [IsSchemeTheoreticallyDominant q₀] (g : Y ⟶ X) [Flat g]
    {W : X.Opens} (s : Γ(X, W)ˣ) (v : Γ(Y, ⊤)ˣ)
    (h : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ Y) (r : Z ⟶ X₀) (z : Z), r ≫ q₀ = ρ ≫ g → g (ρ z) ∈ W →
      gm (ρ ≫ g) z W s = gm ρ z ⊤ v) {Z : Scheme.{0}} (ρ : Z ⟶ Y) (z : Z) (hz : g (ρ z) ∈ W) :
    gm (ρ ≫ g) z W s = gm ρ z ⊤ v := by sorry
