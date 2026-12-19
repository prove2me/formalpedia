-- Prove2me | Theorems.hex_fc.hex_b1.Thm_UpperTheory_HilbertEisensteinWeightOne_OpenKernelEisenstein_det_mem
-- name    : UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein.det_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:10:05.497809+00:00
-- url     : https://prove2.me/theorems/fcb1bf26-51e3-5962-b88c-b5b303984125
-- title:
--   Open Kernel Eisenstein: det mem
-- statement:
--   The Open Kernel Eisenstein construction uses the det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/OpenKernelHolds.lean#L134-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/OpenKernelHolds.lean#L134-L144

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_c2.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibOpenLevel
import Definitions.hex_d9.hex_c0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_OpenKernelHolds
import Theorems.hex_03.hex_8a.Thm_Formalism_FourierDecayAlt_P_A5x6_det_mem
import Theorems.hex_bd.hex_5c.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_det_mem
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_fa.hex_d9.Thm_Formalism_L2_LamCM_A2_det_mem
import Theorems.hex_6a.hex_33.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_det_mem
import Theorems.hex_b2.hex_d1.Thm_Formalism_L2_SG_Pf_G1_det_mem
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_FrameCmp_TraitCmp_det_mem
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_HolEval_det_mem
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0a.hex_99.Thm_GlobalTheory_NormSum_VacInt_det_mem
import Theorems.hex_13.hex_5f.Thm_GlobalTheory_OneBasis_Places_det_mem
import Theorems.hex_95.hex_f1.Thm_GlobalTheory_SS_Ord_det_mem
import Theorems.hex_60.hex_43.Thm_GlobalTheory_ZH_MinorBundle_det_mem
import Theorems.hex_f9.hex_a9.Thm_PI_UnitaryApproxFinWork_det_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory.HilbertEisensteinWeightOne.LibOpenLevel
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.OpenKernelEisenstein.det_mem {c : HeightOneSpectrum (𝓞 F) → ℕ} {k : GL (Fin 2) (Af F)} (hk : k ∈ Kc F c) (v : HeightOneSpectrum (𝓞 F)) :
    pLoc F v ((Matrix.GeneralLinearGroup.det k : (Af F)ˣ) : Af F) ∈ v.adicCompletionIntegers F := by sorry
