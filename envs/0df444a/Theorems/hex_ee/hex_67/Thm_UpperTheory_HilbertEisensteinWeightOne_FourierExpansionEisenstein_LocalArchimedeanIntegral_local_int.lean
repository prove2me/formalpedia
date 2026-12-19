-- Prove2me | Theorems.hex_ee.hex_67.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalArchimedeanIntegral_local_int
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral.local_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:18:09.837809+00:00
-- url     : https://prove2.me/theorems/ee67943c-7bbc-5802-9b34-7e808171e5d9
-- title:
--   Local Archimedean Integral: local int
-- statement:
--   The Local Archimedean Integral construction uses the local int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ArchimedeanIntegralHolds.lean#L303-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/ArchimedeanIntegralHolds.lean#L303-L344

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_18.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_12.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_local_int
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Set Filter
open GroundTheory.Global GroundTheory.Global.IdeleGroup InfinitePlace InfinitePlace.Completion Formalism.L2.Host UpperTheory.V.Sd
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral.local_int {ω : HChar F} {c : HeightOneSpectrum (𝓞 F) → ℕ} (H : Hyp ω c) (y : (UpperTheory.V.TR.Rinf F)ˣ)
    (hy : ∀ v, 0 < y.val v) (ξ : Fˣ) (v : InfinitePlace F) :
    Integrable (gv ω y (ξ : F) v) (infinitePlaceUnitsMeasure v) ∧
      ∫ u, gv ω y (ξ : F) v u ∂infinitePlaceUnitsMeasure v =
        if 0 < reAt v (ξ : F) then 2 * Complex.exp (-(2 * Real.pi : ℂ) * ((reAt v (ξ : F) : ℂ) * (y.val v : ℂ))) else 0 := by sorry
