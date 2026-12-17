-- Prove2me | Theorems.hex_f4.hex_1e.Thm_GlobalTheory_UPel_HT_Unif_exists_unifAt_of_exp
-- name    : GlobalTheory.UPel.HT.Unif.exists_unifAt_of_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:10:18.48434+00:00
-- url     : https://prove2.me/theorems/f41e3987-eadf-5577-908c-a1ee49206868
-- title:
--   Unif: exists unif At of exp
-- statement:
--   The Unif construction uses the exists unif At of exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexUniformisationHarrisTaylor.lean#L88-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexUniformisationHarrisTaylor.lean#L88-L150

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_9c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexFibreExponentialFullLatticeStatement
import Definitions.hex_bc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLinearLiftOfAbelianEndomorphismStatement
import Definitions.hex_06.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveRiemannFormOfRelAmpleExponentialStatement
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointIffBiextensionPullbacksIsomorphicStatement
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionUniformisingSpaceIsTypeStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomConjOfTraceEqHarrisTaylorOrderStatement
import Definitions.hex_4c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClassStatement
import Definitions.hex_74.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtTransportIsometryStatement
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomMatrixLiftOfOrderActionExponentialStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImHermFormAlternatingNondegenerateOnLatticeStatement
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearEquivIntertwiningStatement
import Definitions.hex_6e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylor
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e3.hex_24.Thm_GlobalTheory_CMVal_Euler_LocIn_inv
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Unif
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.Unif.exists_unifAt_of_exp (D : Datum p) {R : Type} [CommRing R] (b : Base D R) (N : ℕ) (σ : R →+* ℂ)
    (o : Obj b N (spMap σ)) (h : SmoothOfRelativeDimension D.g o.A.hom)
    (hL : (o.P.pull (lift (𝟙 o.A) (𝟙 o.A)).left).IsLB) (hN : 0 < N)
    (ρ' : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) (e : (Fin D.g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ o.A))
    (Λ : Submodule ℤ (Fin D.g → ℂ)) (he : IsExp (𝟙 _) e) (hd : DiscreteTopology Λ)
    (hs : Submodule.span ℝ (Λ : Set (Fin D.g → ℂ)) = ⊤) (hk : ∀ z, e z = 1 ↔ z ∈ Λ)
    (hρ : ∀ a z, e (ρ' a *ᵥ z) = e z ≫ o.act.act a) :
    ∃ (D' : PLat D.O D.inv) (t : D.La → D'.La) (Q : D'.La →+ (Fin D.g → ℂ)), UnifAt (o.fam h hL) σ ρ' N D' t Q (𝟙 _) e := by sorry
