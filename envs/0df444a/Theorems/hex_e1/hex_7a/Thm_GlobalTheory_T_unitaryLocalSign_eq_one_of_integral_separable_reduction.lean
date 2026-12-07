-- Prove2me | Theorems.hex_e1.hex_7a.Thm_GlobalTheory_T_unitaryLocalSign_eq_one_of_integral_separable_reduction
-- name    : GlobalTheory.T.unitaryLocalSign_eq_one_of_integral_separable_reduction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:29.620313+00:00
-- url     : https://prove2.me/theorems/e17a26be-91ae-5152-be07-a8fbeee5f69f
-- title:
--   T: unitary Local Sign eq one of integral separable reduction
-- statement:
--   The T construction uses the unitary Local Sign eq one of integral separable reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalSignEqOneOfIntegralSeparableReductioStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalSignEqOneOfIntegralSeparableReductioStatement.lean#L9-L15

import Mathlib
import Definitions.hex_16.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductio
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductioStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryLocalSign_eq_one_of_integral_separable_reduction : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
    (∀ x, cj w (cj w x) = x) → (∀ x, Valued.v (cj w x) = Valued.v x) →
    ∀ P₀ : (w.adicCompletionIntegers E)[X], IsCoprime P₀ (derivative P₀) →
    ∀ γ : UL n w, γ.1.val.charpoly = P₀.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) →
    γ ∈ KL n w → ∀ Q₁ : (w.adicCompletion E)[X],
    Q₁ ∣ P₀.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) → kapSign n w Q₁ γ.1 = 1 := by sorry
