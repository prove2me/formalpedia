-- Prove2me | Theorems.hex_e0.hex_09.Thm_GlobalTheory_complexConjugation_mul_self
-- name    : GlobalTheory.complexConjugation_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:32.558278+00:00
-- url     : https://prove2.me/theorems/e009d6d4-e3e5-5959-998d-5908d753b0fd
-- title:
--   Global Theory: complex Conjugation mul self
-- statement:
--   The Global Theory construction uses the complex Conjugation mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisAddHomVanishesComplexConjugation.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisAddHomVanishesComplexConjugation.lean#L9-L15

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_2b.hex_14.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HilbertClassFieldA
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisAddHomVanishesComplexConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.HilbertClassField
open GlobalTheory

theorem GlobalTheory.complexConjugation_mul_self {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (c : Ω ≃ₐ[E] Ω) (hc : IsComplexConjugation c) : c * c = 1 := by sorry
