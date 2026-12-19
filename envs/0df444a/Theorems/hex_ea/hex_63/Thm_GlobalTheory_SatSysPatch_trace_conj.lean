-- Prove2me | Theorems.hex_ea.hex_63.Thm_GlobalTheory_SatSysPatch_trace_conj
-- name    : GlobalTheory.SatSysPatch.trace_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:50:57.610884+00:00
-- url     : https://prove2.me/theorems/ea6337f6-c06e-5796-ab75-b325aed90719
-- title:
--   Sat Sys Patch: trace conj
-- statement:
--   The Sat Sys Patch construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResInjective.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResInjective.lean#L158-L171

import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_aa.hex_e6.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_RealStructures_Imports
import Definitions.hex_8b.hex_62.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_ImportsBis
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_5f.hex_aa.Def_CompanionTheory_EightfoldTheory_VariationTheory_TwistedTheory_FrobeniusPowerCompatibility
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_c1.hex_f6.Def_CompanionTheory_EightfoldTheory_VariationTheory_TwistedTheory_SemisimpleRestrictionToNormalSubgroup
import Definitions.hex_b2.hex_41.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_AdTransfer
import Definitions.hex_5c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsSide
import Definitions.hex_1d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsomorphismOfFrobeniusTraces
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GaloisRepTowerRestriction
import Definitions.hex_55.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AttachedGaloisRepUnique
import Definitions.hex_79.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AttachedRepConjugateInvariant
import Definitions.hex_43.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AttachedRepConjugationTrace
import Definitions.hex_db.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AttachedRepsAgreeOnIntersection
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticCmCharacterInjective
import Definitions.hex_e0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SemisimpleIsoOfTraceEq
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSatFamOfIsDiscrete
import Definitions.hex_19.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResInjective
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9d.hex_db.Thm_Formalism_FourierDecayAlt_P_S6x2_trace_conj
import Theorems.hex_c1.hex_bb.Thm_Formalism_FourierDecayAlt_P_S6x4_trace_conj
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b9.hex_65.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtUnitaryInvariance_trace_conj
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_eb.hex_89.Thm_GlobalTheory_DiagDifferent_trace_conj
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d2.hex_00.Thm_GlobalTheory_OpTrace_IsTraceClass_trace_conj
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.SatSysPatch
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc GlobalTheory.RealGal
open scoped Pointwise
open GlobalTheory.RealGal.TrInv

theorem GlobalTheory.SatSysPatch.trace_conj (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K Ω] [IsScalarTower F K Ω] [IsAlgClosure K Ω] (h2 : Module.finrank F K = 2) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ) (sat : HeightOneSpectrum (𝓞 F) → Multiset ℂˣ → Prop) (hu : ∀ v B B', sat v B → sat v B' → B = B') (r : G K Ω →* GL (Fin a) (Qbar l)) (hr : Continuous r) (hss : IsSSRep r) (hatt : AttSys sat ι K r) (g : G F Ω) (s s' : G K Ω) (hs : res F Ω K s' = g * res F Ω K s * g⁻¹) : ((r s' : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).trace = ((r s : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).trace := by sorry
