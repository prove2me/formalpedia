-- Prove2me | Theorems.hex_f9.hex_c8.Thm_GlobalTheory_ThetaSkew_sum_eq_zero_of_const
-- name    : GlobalTheory.ThetaSkew.sum_eq_zero_of_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T05:02:49.377477+00:00
-- url     : https://prove2.me/theorems/f9c8163a-e78b-5aa2-843a-251c2c95672f
-- title:
--   Theta Skew: sum eq zero of const
-- statement:
--   The Theta Skew construction uses the sum eq zero of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaUnramified.lean#L45-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaUnramified.lean#L45-L92

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleFiniteMapsForallPlacesStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_23.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedVanishingStatement
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaL2DerivativeMatchedStatement
import Definitions.hex_1a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaUnramified
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaSkew
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem GlobalTheory.ThetaSkew.sum_eq_zero_of_const {f g : ℝ → X → ℂ} {f₀ g₀ f₁ g₁ : X → ℂ}
    (hf : ∀ t, MemLp (f t) 2 ν) (hg : ∀ t, MemLp (g t) 2 ν) (hf₀ : MemLp f₀ 2 ν) (hg₀ : MemLp g₀ 2 ν)
    (hf₁ : MemLp f₁ 2 ν) (hg₁ : MemLp g₁ 2 ν)
    (df : Tendsto (fun t : ℝ => eLpNorm (fun x => (t : ℂ)⁻¹ * (f t x - f₀ x) - f₁ x) 2 ν) (𝓝[≠] 0) (𝓝 0))
    (dg : Tendsto (fun t : ℝ => eLpNorm (fun x => (t : ℂ)⁻¹ * (g t x - g₀ x) - g₁ x) 2 ν) (𝓝[≠] 0) (𝓝 0))
    (hc : ∀ t, ∫ x, f t x * conj (g t x) ∂ν = ∫ x, f₀ x * conj (g₀ x) ∂ν) :
    ∫ x, f₁ x * conj (g₀ x) ∂ν + ∫ x, f₀ x * conj (g₁ x) ∂ν = 0 := by sorry
