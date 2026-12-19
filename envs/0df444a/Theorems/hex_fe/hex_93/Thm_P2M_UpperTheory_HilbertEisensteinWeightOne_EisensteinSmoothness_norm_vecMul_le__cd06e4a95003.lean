-- Prove2me | Theorems.hex_fe.hex_93.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_norm_vecMul_le__cd06e4a95003
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_norm_vecMul_le__cd06e4a95003
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:31:17.185051+00:00
-- url     : https://prove2.me/theorems/fe938b6a-8731-534a-853c-dae0f3427a73
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness norm vec Mul le  cd06e4a95003: P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness norm vec Mul le  cd06e4a95003
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness norm vec Mul le  cd06e4a95003 construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One Eisenstein Smoothness norm vec Mul le  cd06e4a95003 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PFinModuleSectionInv.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PFinModuleSectionInv.lean#L19-L29

import Definitions.hex_77.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
import Definitions.hex_0c.hex_86.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ExistsDecayBoundTwo
import Definitions.hex_0a.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SigmaFinitePosRealMeasure
import Definitions.hex_37.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_FiniteSupportOfHyp
import Definitions.hex_3b.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinModuleSectionInv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open scoped Matrix SchwartzMap ContDiff
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_norm_vecMul_le__cd06e4a95003 (v : Vr F) (M : Matrix (Fin 2) (Fin 2) (UpperTheory.V.TR.Rinf F)) :
    ‖v ᵥ* M‖ ≤ ‖v‖ * ∑ i, ∑ j, ‖M i j‖ := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«EisensteinSmoothness».«norm_vecMul_le'» := P2M_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_norm_vecMul_le__cd06e4a95003
