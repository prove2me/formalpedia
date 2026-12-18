-- Prove2me | Theorems.hex_de.hex_29.Thm_GlobalTheory_WeilIntegral_exists_unit
-- name    : GlobalTheory.WeilIntegral.exists_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:43:10.607831+00:00
-- url     : https://prove2.me/theorems/de295371-ad38-519f-8fce-2ac7b773db52
-- title:
--   Weil Integral: exists unit
-- statement:
--   The Weil Integral construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeIsoSemiabelian.lean#L98-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleBaseChangeIsoSemiabelian.lean#L98-L136

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionGenericFibre
import Definitions.hex_b5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeMapEq
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedCubicalSymmetricExtensionNormalB
import Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalBundlePairingCompatiblePullback
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_d0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalExtendsAndExtendGen
import Definitions.hex_5e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeIsoSemiabelian
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_MapToProj_exists_unit
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_SS_LiftTorus_exists_unit
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SecLift_exists_unit
import Theorems.hex_66.hex_4e.Thm_GlobalTheory_ShFam_Pad_GenId_exists_unit
import Theorems.hex_23.hex_35.Thm_GlobalTheory_ShFam_Pad_Pull_exists_unit
import Theorems.hex_e4.hex_b8.Thm_GlobalTheory_ShortSpanCompare_exists_unit
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_95.hex_37.Thm_GlobalTheory_TransferCompare_BoundedDenominators_exists_unit
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
import Theorems.hex_76.hex_b6.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_unit
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_e2.hex_04.Thm_Reformulated_AutPerF_IsPrimitive_exists_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral

theorem GlobalTheory.WeilIntegral.exists_unit (hC : GlobalTheory.Published.CubeTheorem) {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {G : Over (Sp R)} [GrpObj G] {A : Over (Sp K)} [GrpObj A]
    {φ : A.left ⟶ G.left} (hG : IsSemiAbelian G) (hp : IsGrpPullback A G (spMap (algebraMap R K)) φ)
    (hA : IsAbelianScheme A) {P : LB (A ⊗ A).left} (hP : IsDual A A P) {N : ℕ} {B : Type} [CommRing B] [Algebra R B]
    {x y : SpAlg R B ⟶ G} (hx : x ^ N = 1) (hy : y ^ N = 1) {D C : Type} [CommRing D] [Algebra K D] [CommRing C]
    [Algebra K C] {x' y' : SpAlg K D ⟶ A} (hx' : x' ^ N = 1) (hy' : y' ^ N = 1) {U : Dˣ}
    (hU : Out.WeilIs (A ⊗ A) P (N : ℤ) (T := SpAlg K D) (lift x' 1) (lift 1 y') (unitOn U))
    (g : D →ₐ[K] C) (f : B →+* C) (ex : (spOver g ≫ x').left ≫ φ = spMap f ≫ x.left)
    (ey : (spOver g ≫ y').left ≫ φ = spMap f ≫ y.left) : ∃ U' : Bˣ, g U.val = f U'.val := by sorry
