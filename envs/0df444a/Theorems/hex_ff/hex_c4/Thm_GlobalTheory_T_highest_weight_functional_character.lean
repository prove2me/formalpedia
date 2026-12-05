-- Prove2me | Theorems.hex_ff.hex_c4.Thm_GlobalTheory_T_highest_weight_functional_character
-- name    : GlobalTheory.T.highest_weight_functional_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:48.269786+00:00
-- url     : https://prove2.me/theorems/ffc43d59-859e-5524-84b4-f149fed149a7
-- title:
--   T: highest weight functional character
-- statement:
--   The T construction uses the highest weight functional character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacterStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacterStatement.lean#L13-L14

import Mathlib
import Definitions.hex_b0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacter
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.highest_weight_functional_character : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) (E : Fin n → Fin n → Module.End ℂ V) (χ : Fin n → ℂ), GlRel E → (∀ (Y : ℂ) (v : V), qdet E (Y + ((n : ℂ) - 1) / 2) v = (∏ s, (Y + χ s)) • v) → ∀ (p q : Fin n), p ≠ q → ∀ (ℓ : V →ₗ[ℂ] ℂ) (α β : ℂ), ℓ ≠ 0 → (∀ b, b ≠ p → ∀ v, ℓ (E p b v) = 0) → (∀ a, a ≠ q → ∀ v, ℓ (E a q v) = 0) → (∀ v, ℓ (E p p v) = α * ℓ v) → (∀ v, ℓ (E q q v) = β * ℓ v) → ∃ i j, i ≠ j ∧ χ i = α - ((n : ℂ) - 1) / 2 ∧ χ j = β + ((n : ℂ) - 1) / 2 := by sorry
