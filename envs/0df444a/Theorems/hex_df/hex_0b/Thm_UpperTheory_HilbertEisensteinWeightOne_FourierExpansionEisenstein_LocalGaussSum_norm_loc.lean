-- Prove2me | Theorems.hex_df.hex_0b.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalGaussSum_norm_loc
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalGaussSum.norm_loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:41:56.452596+00:00
-- url     : https://prove2.me/theorems/df0b631f-cc5c-559f-9d45-f31b2dad58d0
-- title:
--   Local Gauss Sum: norm loc
-- statement:
--   The Local Gauss Sum construction uses the norm loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LocalIntegralOfSubstitution.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LocalIntegralOfSubstitution.lean#L70-L72

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_f6.hex_fb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_QuasiCharConductorLoc
import Definitions.hex_cf.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LocalIntegralOfSubstitution
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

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
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalGaussSum
open L4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalGaussSum.norm_loc {ω : HChar F} (hfin : IsOfFinOrder ω) (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ) :
    ‖((ω.loc v x : ℂˣ) : ℂ)‖ = 1 := by sorry
