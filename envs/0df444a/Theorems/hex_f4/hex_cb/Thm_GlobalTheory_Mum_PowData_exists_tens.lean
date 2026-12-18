-- Prove2me | Theorems.hex_f4.hex_cb.Thm_GlobalTheory_Mum_PowData_exists_tens
-- name    : GlobalTheory.Mum.PowData.exists_tens
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:37:12.777959+00:00
-- url     : https://prove2.me/theorems/f4cb3c1d-f265-5849-9de3-06242c76de49
-- title:
--   Pow Data: exists tens
-- statement:
--   The Pow Data construction uses the exists tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationDataEighthPowerViaCharacterMaps.lean#L89-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationDataEighthPowerViaCharacterMaps.lean#L89-L205

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_89.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SamePolarisedDataOfIdempotentFactorUniformisatio
import Definitions.hex_1a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAddNsmul
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianPartHomUniformisedGroups
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstant
import Definitions.hex_b5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomInducedMapsUnique
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupProdZpowOverAbelianPartsStatement
import Definitions.hex_3c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupProdZpowCharacterMapStatement
import Definitions.hex_ed.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricTorsionMatchOfCharacterMapOnTorusStatement
import Definitions.hex_e3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAbelianPartsOfUniformisedRetractStatement
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodPointMapOfAdjointSplitUniformisationStatement
import Definitions.hex_00.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierEqOfPrimitiveAdjointBundleStatement
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionExpansionGeneratorOfTauBimultStatement
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionComparisonGeneratorOfAdjointStatement
import Definitions.hex_7f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerDataTensorBundleIsoWithPsiValuesStatement
import Definitions.hex_d0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefOfRefinesTensorStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedEighthPowerBundleClassEqSumStatement
import Definitions.hex_f3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataEighthPowerViaCharacterMaps
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowData

theorem GlobalTheory.Mum.PowData.exists_tens (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R) (D D₀ : DegData R (maximalIdeal R))
    (A A₀ : PolAV (Sp (FractionRing R))) (G G₀ : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    (hG : IsSemiAbelian G) (hG₀ : IsSemiAbelian G₀) (U : Unif (maximalIdeal R) D A G) (U₀ : Unif (maximalIdeal R) D₀ A₀ G₀)
    {r : ℕ} (W N : Matrix (Fin r) (Fin r) ℤ) (hN : (W + W.transpose) * N = 1) (q : Fin r → (G ⟶ G₀)) (hq : ∀ u, IsMonHom (q u))
    (huniv : ∀ (T : Over (Sp R)) (y : Fin r → (T ⟶ G₀)), ∃! x : T ⟶ G, ∀ u, x ≫ q u = y u)
    (hc : cls U.LG.L U.LG.isLB = ∑ a, ∑ b, W a b • lam (cls U₀.LG.L U₀.LG.isLB) (q a) (q b))
    (h : Fin r → (D₀.toPre.X →+ D.toPre.X)) (hh : ∀ u, OnTorus U.toUnifPre U₀.toUnifPre (q u) (h u))
    (xe : D.toPre.X ≃+ (Fin r → D₀.toPre.X))
    (hxe : ∀ mu, xe.symm mu = ∑ u, h u (∑ v, (W + W.transpose) u v • mu v)) :
    ∃ T : Tens D₀.toPre D.toPre W, T.xe = xe := by sorry
