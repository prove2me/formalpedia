-- Prove2me | Theorems.hex_e3.hex_e4.Thm_GlobalTheory_T_near_triangular_of_step_conditions
-- name    : GlobalTheory.T.near_triangular_of_step_conditions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:25:11.349911+00:00
-- url     : https://prove2.me/theorems/e3e4d187-b809-507a-8c3f-312203f3c601
-- title:
--   T: near triangular of step conditions
-- statement:
--   The T construction uses the near triangular of step conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NearTriangularOfStepConditionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NearTriangularOfStepConditionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NearTriangularOfStepConditions
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_f1.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NearTriangularOfStepConditionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.near_triangular_of_step_conditions : ∀ (N j : ℕ) (a b ca cb : Fin N) (C : Matrix (Fin N) (Fin N) ℂ), j ≤ N → (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsBlockDiag j C → (∀ i, IsProperStep N j i → i ≠ a → ∀ r c, c ∈ stepCols N j i → r ∉ stepCols N j i → C r c = 0) → ∀ r c, c < r → ¬ (r = cb ∧ c = ca) → C r c = 0 := by sorry
