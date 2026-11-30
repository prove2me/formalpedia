-- Prove2me | Theorems.hex_eb.hex_67.Thm_GlobalTheory_T_exists_holomorphic_normal_frame
-- name    : GlobalTheory.T.exists_holomorphic_normal_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:26:57.615374+00:00
-- url     : https://prove2.me/theorems/eb673a89-2693-4085-bcbc-73cc3f4e29f8
-- title:
--   T: exists holomorphic normal frame
-- statement:
--   The T construction uses the exists holomorphic normal frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightedPolynomialHomogeneousCoeffBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightedPolynomialHomogeneousCoeffBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f5.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedPolynomialHomogeneousCoeffBound
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_8f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedPolynomialHomogeneousCoeffBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_holomorphic_normal_frame : ∀ (d : ℕ) (G : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (y₀ : Fin d → ℂ), (G y₀).PosDef → (∀ y, (G y).IsHermitian) → (∀ p q, ContDiffAt ℝ 2 (fun y => G y p q) y₀) → ∃ g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ, (∀ p q, Differentiable ℂ fun y => g y p q) ∧ IsUnit (g y₀).det ∧ (g y₀)ᴴ * G y₀ * g y₀ = 1 ∧ ∀ p q, fderiv ℝ (fun y => ((g y)ᴴ * G y * g y) p q) y₀ = 0 := by sorry
