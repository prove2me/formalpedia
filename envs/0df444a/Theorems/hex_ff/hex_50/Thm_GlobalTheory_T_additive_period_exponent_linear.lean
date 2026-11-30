-- Prove2me | Theorems.hex_ff.hex_50.Thm_GlobalTheory_T_additive_period_exponent_linear
-- name    : GlobalTheory.T.additive_period_exponent_linear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:14:53.409445+00:00
-- url     : https://prove2.me/theorems/ff5026b0-40e9-47b1-8788-c8ebdb49c493
-- title:
--   T: additive period exponent linear
-- statement:
--   The T construction uses the additive period exponent linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivePeriodExponentLinearStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivePeriodExponentLinearStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinear
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.additive_period_exponent_linear : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → IsPreconnected U → ∀ (s : Fl g → E → ℂ) (a : E → Fin g → ℂ), (∀ l ∈ stdLat g, ContinuousOn (s l) U) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b ∈ U, s (l + l') b = s l b + s l' b) → DifferentiableOn ℂ a U → (∀ l ∈ stdLat g, ∀ b ∈ U, Complex.exp (a b ⬝ᵥ per (τ b) l) = Complex.exp (4 * π * Complex.I * s l b)) → ∃ x : Fl g, IsBundleIso U τ (stdLat g) (fun l _ => Complex.exp (2 * π * Complex.I * (-(riem x l : ℂ)))) (fun l P => Complex.exp (2 * π * Complex.I * s l P.1)) (fun P => Complex.exp (a P.1 ⬝ᵥ P.2 / 2)) := by sorry
