-- Prove2me | Theorems.hex_ea.hex_2b.Thm_GlobalTheory_UnipThetaMean_ins0_eq_extend
-- name    : GlobalTheory.UnipThetaMean.ins0_eq_extend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:31:43.560056+00:00
-- url     : https://prove2.me/theorems/ea2b1330-308c-507e-b4b4-857568217d43
-- title:
--   Unip Theta Mean: ins0 eq extend
-- statement:
--   The Unip Theta Mean construction uses the ins0 eq extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaIntegral.lean#L251-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaIntegral.lean#L251-L259

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneCompatible
import Definitions.hex_d8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalArchimedeanFactor
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_0d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermThetaSumSchrLin
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenberg
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_df.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMap
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_01.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaIntegral
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.UnipThetaMean
open GlobalTheory.ThK.PlaneEv GlobalTheory.SympChange GlobalTheory.SympChangeBij GlobalTheory.ThK.Adapt

theorem GlobalTheory.UnipThetaMean.ins0_eq_extend {R : Type} [Zero R] {n d d₁ : ℕ} (hd : d = d₁ + 2) (x : Fin n × Fin d₁ → R) :
    ins0 hd x = Function.extend (fun p => (idx hd).symm (Sum.inl p)) x 0 := by sorry
