-- Prove2me | Theorems.hex_e5.hex_b2.Thm_GlobalTheory_DiscChar_IsDiscreteWith_unique
-- name    : GlobalTheory.DiscChar.IsDiscreteWith.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:43:21.12648+00:00
-- url     : https://prove2.me/theorems/e5b25493-a66b-5271-95a0-b3b547d0fde9
-- title:
--   Is Discrete With: unique
-- statement:
--   The Is Discrete With construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteSpectrumGLTwoOfCuspidalSpectrum.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DiscreteSpectrumGLTwoOfCuspidalSpectrum.lean#L65-L68

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterPrescribedCentre
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c6.hex_ba.Thm_GlobalTheory_OneRep_Repr_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.DiscChar
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω χ : HChar E}
  {V : Submodule ℂ (Sm E a)}

theorem GlobalTheory.DiscChar.IsDiscreteWith.unique {ω' : HChar E} (h : IsDiscreteWith ω V) (h' : IsDiscreteWith ω' V) : ω = ω' := by sorry
