-- Prove2me | Theorems.hex_fc.hex_04.Thm_GlobalTheory_TwCoefFrame_exists_frame_core
-- name    : GlobalTheory.TwCoefFrame.exists_frame_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:05:03.375744+00:00
-- url     : https://prove2.me/theorems/fc04ccb6-a351-5e93-be45-e3c098bba00d
-- title:
--   Tw Coef Frame: exists frame core
-- statement:
--   The Tw Coef Frame construction uses the exists frame core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealFrameTwistedCoeffs.lean#L150-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealFrameTwistedCoeffs.lean#L150-L243

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftCompatible
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleEquivStatement
import Definitions.hex_33.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLiftMaximalCompact
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompaStatement
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_56.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMinorMulDiagonal
import Definitions.hex_6d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherRest
import Definitions.hex_5b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherSide
import Definitions.hex_c9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameTwistedCoeffs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4b.hex_8f.Thm_GlobalTheory_CartanRefl_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.TwCoefFrame
open Matrix Formalism.BasicNotions.TH GlobalTheory.TwCoef GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
open GlobalTheory.ThK.RealK (herm)
open GlobalTheory.RealPar.DerivedAdjoint
variable {d d₁ R S : ℕ}

theorem GlobalTheory.TwCoefFrame.exists_frame_core (A : Fin (R + 1)) (M θ : Matrix (Fin d) (Fin d) ℂ) (M₁ θ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ι : Matrix (Fin d) (Fin d₁) ℂ) (x : Fin d → ℂ) (C : Matrix (Fin d₁) (Ix R S) ℂ)
    (hM : Mᵀ = M.map star) (hθ : IsCartan M θ) (hgram : ιᵀ * M * ι.map star = M₁)
    (horth : ιᵀ *ᵥ (M *ᵥ star x) = 0) (hθι : θ * ι = ι * θ₁) (hxx : hf M x x = 0) (hx : x ≠ 0)
    (hC : IsFrame M₁ C) (hθC : θ₁ * C = C * Jm R S) (hd : d = d₁ + 2) :
    ∃ ε φ : Fin d → ℂ, (IsFrame M (extFrame A (ι * C) ε φ) ∧
        θ * extFrame A (ι * C) ε φ = extFrame A (ι * C) ε φ * Jm (R + 1) (S + 1)) ∧
      ∀ (K : Matrix (Fin d) (Fin d) ℂ) (t : ℂ), Commute K θ → K *ᵥ x = t • x → K *ᵥ ε = t • ε ∧ K *ᵥ φ = t • φ := by sorry
