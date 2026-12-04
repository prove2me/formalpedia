-- Prove2me | Theorems.hex_fc.hex_ec.Thm_GlobalTheory_PreUnifLocal_gw_compat
-- name    : GlobalTheory.PreUnifLocal.gw_compat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:27:18.58031+00:00
-- url     : https://prove2.me/theorems/fcec55d7-7cf8-5ddc-9799-c4245b1899b8
-- title:
--   Pre Unif Local: gw compat
-- statement:
--   The Pre Unif Local construction uses the gw compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPreUOfFibres.lean#L178-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPreUOfFibres.lean#L178-L198

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtCoordOfTorusQuotient
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyFormalUniformisationTowerStatement
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAlgebraisationFormalTowerAmpleStatement
import Definitions.hex_a5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdditiveWeightPointsOfTorusTowerStatement
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubicalBundleRelAmpleOfAmpleFibresStatement
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfClosedFibreLocalRingStatement
import Definitions.hex_88.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompatStatement
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreUOfFibres
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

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
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.PreUnifLocal
variable {S S' : Scheme.{0}} {G : Over S'} {B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem GlobalTheory.PreUnifLocal.gw_compat (hG : GlobalFnsSt) [ConnectedSpace S'] [ConnectedSpace G.left] {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] (Q : TQ G X) {S₁ : Scheme.{0}} {G₁ : Over S₁} {H : Over S} [GrpObj G₁] [IsCommMonObj G₁]
    [GrpObj H] [IsCommMonObj H] {P₀ : CP G} {P₁ : CP G₁} {P : CP H} {M : CP B} {t : S' ⟶ S₁} {f₁ : S₁ ⟶ S}
    {f₀ : S' ⟶ S} {m : G.left ⟶ G₁.left} {F₁ : G₁.left ⟶ H.left} {F₀ : G.left ⟶ H.left} {p₁ : G₁.left ⟶ B.left}
    {p₀ : G.left ⟶ B.left} (ef : t ≫ f₁ = f₀) (eF : m ≫ F₁ = F₀) (ep : m ≫ p₁ = p₀)
    (hm : IsGrpPullback G G₁ t m) {hF₀ hF₁ hp₀ hp₁ u₀ u₁ v₀ v₁} (U₀ : IsCPMap P₀ P f₀ F₀ hF₀ u₀)
    (U₁ : IsCPMap P₁ P f₁ F₁ hF₁ u₁) (V₀ : IsCPMap P₀ M f₀ p₀ hp₀ v₀) (V₁ : IsCPMap P₁ M f₁ p₁ hp₁ v₁) {w₀ w₁}
    (W₀ : IsQuotIso u₀ v₀ w₀) (W₁ : IsQuotIso u₁ v₁ w₁) (Z : Scheme.{0}) (x : Z ⟶ G.left) (z : Z) (j k)
    (hj : p₀ (x z) ∈ M.L.L.U j) (hk : F₀ (x z) ∈ P.L.L.U k) :
    gw w₁ (x ≫ m) z j (fun _ => k) = gw w₀ x z j (fun _ => k) := by sorry
