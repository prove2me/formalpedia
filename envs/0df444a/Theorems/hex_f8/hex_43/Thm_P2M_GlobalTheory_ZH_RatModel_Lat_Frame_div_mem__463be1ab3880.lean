-- Prove2me | Theorems.hex_f8.hex_43.Thm_P2M_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem__463be1ab3880
-- name    : P2M_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem__463be1ab3880
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:37.085202+00:00
-- url     : https://prove2.me/theorems/f8433025-ec7c-5dbd-90d6-84fb6079ae14
-- title:
--   P2 M Global Theory ZH Rat Model Lat Frame div mem  463be1ab3880: P2 M Global Theory ZH Rat Model Lat Frame div mem  463be1ab3880
-- statement:
--   The P2 M Global Theory ZH Rat Model Lat Frame div mem  463be1ab3880 construction uses the P2 M Global Theory ZH Rat Model Lat Frame div mem  463be1ab3880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyAbelianSchemeProjectiveClosure.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyAbelianSchemeProjectiveClosure.lean#L146-L150

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjBundleClosureStatement
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEq
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomSpecOfLeRingOnStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominantStatement
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DivIffMemNonzeroLocusStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionBaseChangeProjChartStatement
import Definitions.hex_d1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatiosStatement
import Definitions.hex_36.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullbackStatement
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibilityStatement
import Definitions.hex_b3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullbackOfProjChartStatement
import Definitions.hex_89.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomogeneousCoordinatesMulVecOfGenericValueStatement
import Definitions.hex_48.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAbelianSchemeProjectiveClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {φ : Ω →ₐ[o] Ω'}
open GlobalTheory.ZH.RatModel.Lat GlobalTheory.ZH.RatModel.Lat.Frame
variable {J : Type} [Fintype J] {EE : M.Lat J}

theorem P2M_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem__463be1ab3880 {N : RatModel o Ω'} {q : N.Z ⟶ M.Z} (hq : M.IsHom N φ q) (l : EE.Frame) {t : J → Ω'}
    {i : J} {z : N.Z} (hz : q z ∈ l.W) (h : N.Div (l.co φ t) i z) (j : J) :
    t j / l.co φ t i ∈ N.O z := by sorry

alias «GlobalTheory».«ZH».«RatModel».«Lat».«Frame».«div_mem'» := P2M_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem__463be1ab3880
