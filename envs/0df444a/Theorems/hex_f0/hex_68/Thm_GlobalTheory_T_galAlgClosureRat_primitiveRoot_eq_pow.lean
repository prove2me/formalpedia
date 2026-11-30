-- Prove2me | Theorems.hex_f0.hex_68.Thm_GlobalTheory_T_galAlgClosureRat_primitiveRoot_eq_pow
-- name    : GlobalTheory.T.galAlgClosureRat_primitiveRoot_eq_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:25:30.629065+00:00
-- url     : https://prove2.me/theorems/f068a3fe-2fa0-484d-aa70-aa8c11f1e857
-- title:
--   T: gal Alg Closure Rat primitive Root eq pow
-- statement:
--   The T construction uses the gal Alg Closure Rat primitive Root eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalAlgClosureRatPrimitiveRootEqPowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalAlgClosureRatPrimitiveRootEqPowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalAlgClosureRatPrimitiveRootEqPow
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_76.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalAlgClosureRatPrimitiveRootEqPowStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galAlgClosureRat_primitiveRoot_eq_pow : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (s : Ω ≃ₐ[ℚ] Ω) (q : ℕ), 0 < q → ∃ e : ℤ, IsCoprime e (q : ℤ) ∧ ∀ ζ : Ω, IsPrimitiveRoot ζ q → s ζ = ζ ^ e := by sorry
