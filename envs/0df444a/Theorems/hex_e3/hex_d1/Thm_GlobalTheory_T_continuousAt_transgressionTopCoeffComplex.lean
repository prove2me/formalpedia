-- Prove2me | Theorems.hex_e3.hex_d1.Thm_GlobalTheory_T_continuousAt_transgressionTopCoeffComplex
-- name    : GlobalTheory.T.continuousAt_transgressionTopCoeffComplex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:45:48.853871+00:00
-- url     : https://prove2.me/theorems/e3d1f872-9b92-593f-ad3b-0186a385ed1e
-- title:
--   T: continuous At transgression Top Coeff Complex
-- statement:
--   The T construction uses the continuous At transgression Top Coeff Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtTransgressionTopCoeffComplexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtTransgressionTopCoeffComplexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_99.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtTransgressionTopCoeffComplex
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtTransgressionTopCoeffComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuousAt_transgressionTopCoeffComplex : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] {ρ : V n → ℝ} {G₀ G₁ : V n → Matrix r r ℂ} {v : V n}, ContDiffAt ℝ 1 ρ v → MContDiffAt 2 G₀ v → IsUnit (G₀ v).det → MContDiffAt 2 G₁ v → IsUnit (G₁ v).det → ContinuousAt (corrC ρ G₀ G₁) v := by sorry
