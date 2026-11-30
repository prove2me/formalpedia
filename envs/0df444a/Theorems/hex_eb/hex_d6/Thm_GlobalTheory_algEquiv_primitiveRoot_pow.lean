-- Prove2me | Theorems.hex_eb.hex_d6.Thm_GlobalTheory_algEquiv_primitiveRoot_pow
-- name    : GlobalTheory.algEquiv_primitiveRoot_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:13:42.026922+00:00
-- url     : https://prove2.me/theorems/ebd65155-ba71-440f-a731-b84153da61d7
-- title:
--   Global Theory: alg Equiv primitive Root pow
-- statement:
--   The Global Theory construction uses the alg Equiv primitive Root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalAlgClosureRatPrimitiveRootEqPow.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalAlgClosureRatPrimitiveRootEqPow.lean#L8-L26

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalAlgClosureRatPrimitiveRootEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory

theorem GlobalTheory.algEquiv_primitiveRoot_pow :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (s : Ω ≃ₐ[ℚ] Ω) (q : ℕ), 0 < q →
      ∃ e : ℤ, IsCoprime e (q : ℤ) ∧ ∀ ζ : Ω, IsPrimitiveRoot ζ q → s ζ = ζ ^ e := by sorry
