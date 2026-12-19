-- Prove2me | Theorems.hex_e2.hex_64.Thm_GlobalTheory_KA_TameLim_mul_sub_mul_le
-- name    : GlobalTheory.KA.TameLim.mul_sub_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:41:57.154315+00:00
-- url     : https://prove2.me/theorems/e26430db-673b-53c1-b8b1-48289a75f9dc
-- title:
--   Tame Lim: mul sub mul le
-- statement:
--   The Tame Lim construction uses the mul sub mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameClassLimitOfNormCompatibleShapiroSystem.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameClassLimitOfNormCompatibleShapiroSystem.lean#L58-L64

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecCauchy
import Definitions.hex_50.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormIntCastLeOfDvd
import Definitions.hex_c0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameClassLimitOfNormCompatibleShapiroSystem
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameLim
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KA.TameLim.mul_sub_mul_le (a a' u u' : Qbar l) (C : ℝ) (ha' : ‖a'‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (h1 : ‖a' - a‖ ≤ C) (h2 : ‖u' - u‖ ≤ C) : ‖a' * u' - a * u‖ ≤ C := by sorry
