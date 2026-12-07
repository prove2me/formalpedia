-- Prove2me | Theorems.hex_fc.hex_22.Thm_GlobalTheory_BCT_ClsSupp_ne_zero_of_finprod
-- name    : GlobalTheory.BCT.ClsSupp.ne_zero_of_finprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:20:59.708923+00:00
-- url     : https://prove2.me/theorems/fc22b119-11d4-5807-833c-ceee825c6831
-- title:
--   Cls Supp: ne zero of finprod
-- statement:
--   The Cls Supp construction uses the ne zero of finprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularRationalPointTestSupportDoubleCosetsFinit.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularRationalPointTestSupportDoubleCosetsFinit.lean#L33-L41

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableCharpolyOfTestFunctionNeZeroRegularPlac
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEq
import Definitions.hex_83.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalFinitenessRegularSemisimpleCentralizStatement
import Definitions.hex_95.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryConjOfCharpolyEqStatement
import Definitions.hex_fb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularRationalPointTestSupportDoubleCosetsFinit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClsSupp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.ClsSupp.ne_zero_of_finprod {S : Set (Pl E)} {g : Pl E → ℂ} (hg : ∀ᶠ w in cofinite, g w = 1)
    (h : ∏ᶠ w ∈ S, g w ≠ 0) : ∀ w ∈ S, g w ≠ 0 := by sorry
