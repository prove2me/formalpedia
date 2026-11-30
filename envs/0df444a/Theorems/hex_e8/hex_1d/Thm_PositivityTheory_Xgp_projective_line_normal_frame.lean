-- Prove2me | Theorems.hex_e8.hex_1d.Thm_PositivityTheory_Xgp_projective_line_normal_frame
-- name    : PositivityTheory.Xgp.projective_line_normal_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:58:24.234858+00:00
-- url     : https://prove2.me/theorems/e81d3845-8c60-4c78-8463-eb9d982f813f
-- title:
--   Xgp: projective line normal frame
-- statement:
--   The Xgp construction uses the projective line normal frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ProjectiveLineNormalFrame.lean#L33-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ProjectiveLineNormalFrame.lean#L33-L110

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
import Definitions.hex_e6.hex_b4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ProjectiveLineNormalFrame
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

theorem PositivityTheory.Xgp.projective_line_normal_frame : ∀ (d : ℕ) (G : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (y₀ : Fin d → ℂ), (G y₀).PosDef → (∀ y, (G y).IsHermitian) → (∀ p q, ContDiffAt ℝ 2 (fun y => G y p q) y₀) → ∃ g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ, (∀ p q, Differentiable ℂ fun y => g y p q) ∧ IsUnit (g y₀).det ∧ (g y₀)ᴴ * G y₀ * g y₀ = 1 ∧ ∀ p q, fderiv ℝ (fun y => ((g y)ᴴ * G y * g y) p q) y₀ = 0 := by sorry
