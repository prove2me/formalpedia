-- Prove2me | Theorems.hex_e8.hex_df.Thm_UpperTheory_admissible_of_newform_attached
-- name    : UpperTheory.admissible_of_newform_attached
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:20:22.124549+00:00
-- url     : https://prove2.me/theorems/e8dfa4e4-5434-529d-a21f-a9bc9c1b542b
-- title:
--   Upper Theory: admissible of newform attached
-- statement:
--   The Upper Theory construction uses the admissible of newform attached property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AdmissibleOfNewformAttached.lean#L4-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AdmissibleOfNewformAttached.lean#L4-L16

import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_71.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AdmissibleOfNewformAttached
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.admissible_of_newform_attached :
    NewformAut → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (e M : ℕ), 1 ≤ e → ∀ W : G ℚ Ω →* GL (Fin 2) (Qbar l), IsIrr W → (∃ f : Newform (2 * e + 1), f.Att ι (tw W (cycBar ℚ Ω l ^ (-(e : ℤ))))) → Level l M ![(e : ℤ), -(e : ℤ)] W → IsCycWt l 0 (Matrix.GeneralLinearGroup.det.comp W) → AdmR ι M ![(e : ℤ), -(e : ℤ)] 0 W := by sorry
