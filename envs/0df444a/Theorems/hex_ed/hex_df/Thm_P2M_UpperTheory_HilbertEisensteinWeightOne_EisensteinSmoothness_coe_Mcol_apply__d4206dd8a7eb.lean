-- Prove2me | Theorems.hex_ed.hex_df.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_coe_Mcol_apply__d4206dd8a7eb
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_coe_Mcol_apply__d4206dd8a7eb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:45:19.638189+00:00
-- url     : https://prove2.me/theorems/eddf85b4-7f04-54c2-abaa-917e2854cf39
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness coe Mcol apply  d4206dd8a7eb: P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness coe Mcol apply  d4206dd8a7eb
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness coe Mcol apply  d4206dd8a7eb construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness coe Mcol apply  d4206dd8a7eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/FiniteSupportOfHyp.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/FiniteSupportOfHyp.lean#L61-L65

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_37.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_FiniteSupportOfHyp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
open scoped Matrix nonZeroDivisors
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
omit [IsTotallyReal F]

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_coe_Mcol_apply__d4206dd8a7eb (g : GA F 2) (a : Ideles F) (j i : Fin 2) :
    ((g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹ : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F)) j i =
      ((g⁻¹ : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F)) j i * ((a⁻¹ : Ideles F) : Ad F) := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«EisensteinSmoothness».«coe_Mcol_apply'» := P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_coe_Mcol_apply__d4206dd8a7eb
