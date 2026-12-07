-- Prove2me | Theorems.hex_e6.hex_70.Thm_GlobalTheory_T_norm_galoisCharacter_padicAlgClosure_eq_one
-- name    : GlobalTheory.T.norm_galoisCharacter_padicAlgClosure_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:08:47.058739+00:00
-- url     : https://prove2.me/theorems/e670a9be-51d0-5aa1-87ef-7e7e083d215e
-- title:
--   T: norm galois Character padic Alg Closure eq one
-- statement:
--   The T construction uses the norm galois Character padic Alg Closure eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGaloisCharacterPadicAlgClosureEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGaloisCharacterPadicAlgClosureEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOne
import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_4b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ExpFrame Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N ReciprocityTheory.Gal Formalism.ConjugateSelfDual Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_galoisCharacter_padicAlgClosure_eq_one : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (χ : G E Ω →* (PadicAlgCl l)ˣ), Continuous (GlobalTheory.TripleGal.rk1 χ) → ∀ g, ‖((χ g : (PadicAlgCl l)ˣ) : PadicAlgCl l)‖ = 1 := by sorry
