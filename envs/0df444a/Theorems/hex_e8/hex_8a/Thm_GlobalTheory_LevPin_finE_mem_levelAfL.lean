-- Prove2me | Theorems.hex_e8.hex_8a.Thm_GlobalTheory_LevPin_finE_mem_levelAfL
-- name    : GlobalTheory.LevPin.finE_mem_levelAfL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:34:28.024117+00:00
-- url     : https://prove2.me/theorems/e88a4127-3ebf-52da-9130-fd279bf7f8fc
-- title:
--   Lev Pin: fin E mem level Af L
-- statement:
--   The Lev Pin construction uses the fin E mem level Af L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyEquivClassSet.lean#L419-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyEquivClassSet.lean#L419-L425

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentLatticeMarkingAdelic
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DictIsUnifOfMarkingRuleDictionary
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Member
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LevPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Geo.Def Formalism.IndefR.Lev Formalism.L2.DIV
open Formalism.UG (levelVL levelAfL prV bc stabGL)
variable (D)
variable {D}

theorem GlobalTheory.LevPin.finE_mem_levelAfL (V : HSp D) {N : ℕ} {y : GA D V} (h : HatCong V N y) (h' : HatCong V N y⁻¹) :
    finE V y ∈ levelAfL D.sp.cm.sig V.gram (latC V) := by sorry
