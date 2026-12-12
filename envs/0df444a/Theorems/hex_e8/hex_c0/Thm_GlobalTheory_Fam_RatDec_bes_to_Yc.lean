-- Prove2me | Theorems.hex_e8.hex_c0.Thm_GlobalTheory_Fam_RatDec_bes_to_Yc
-- name    : GlobalTheory.Fam.RatDec.bes_to_Yc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:58:52.917823+00:00
-- url     : https://prove2.me/theorems/e8c0a314-2e85-5a6c-bca6-259e61a2f95b
-- title:
--   Rat Dec: bes to Yc
-- statement:
--   The Rat Dec construction uses the bes to Yc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineVectorBesselExistence.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LineVectorBesselExistence.lean#L78-L86

import Mathlib
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Framed
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSBesUnscaledDual
import Definitions.hex_2a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StarSmulVec
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_3b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetNeZeroOfHasSignature
import Definitions.hex_2e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThetaLiftSpacesPositiveIndexWithLineNormsStatement
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramEqOfInst
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineVectorBesselExistence
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.RatDec
variable {D : D7}

theorem GlobalTheory.Fam.RatDec.bes_to_Yc (j ρ : ℕ) (hj : j ≤ D.R.m) {V : HSp D} (b : BesAt V (D.sp.X j) ρ) (hr : V.rank = D.R.rankY j)
    (hs : V.SigOK) (hsig : ∀ τ, V.sig τ = sigYD D.R j) :
    ∃ b' : BesAt (Yc D j) (D.sp.X j) ρ, star b'.ζ ⬝ᵥ b'.L.gram *ᵥ b'.ζ = star b.ζ ⬝ᵥ b.L.gram *ᵥ b.ζ := by sorry
