-- Prove2me | Theorems.hex_e6.hex_c1.Thm_GlobalTheory_T_tameGenerator_image_eq_coprime_pow
-- name    : GlobalTheory.T.tameGenerator_image_eq_coprime_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:50:17.424207+00:00
-- url     : https://prove2.me/theorems/e6c187b0-9f1a-5a10-8254-0310238af8c0
-- title:
--   T: tame Generator image eq coprime pow
-- statement:
--   The T construction uses the tame Generator image eq coprime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameGeneratorImageEqCoprimePowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameGeneratorImageEqCoprimePowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_22.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePow
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_74.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tameGenerator_image_eq_coprime_pow : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (γ γ' : G E Ω), TameGenAt A γ → TameGenAt A γ' → ∀ (M : Type) [Group M] (φ : G E Ω →* M), IsOpen (φ.ker : Set (G E Ω)) → (∀ s : G E Ω, (∀ y : Ω, y ≠ 0 → A.valuation (s y / y - 1) < 1) → φ s = 1) → ∃ n : ℕ, n.Coprime (orderOf (φ γ)) ∧ 0 < orderOf (φ γ) ∧ φ γ' = φ γ ^ n := by sorry
