-- Prove2me | Theorems.hex_e8.hex_db.Thm_GlobalTheory_CompanionTheory_RgEisHGood_gauss_bound
-- name    : GlobalTheory.CompanionTheory.RgEisHGood.gauss_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:52.774132+00:00
-- url     : https://prove2.me/theorems/e8dbf690-e427-587b-9dbb-ca6b20dc9854
-- title:
--   Rg Eis HGood: gauss bound
-- statement:
--   The Rg Eis HGood construction uses the gauss bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGood.lean#L71-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightTermGood.lean#L71-L118

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightTermGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open scoped NNReal Real Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisHGood

theorem GlobalTheory.CompanionTheory.RgEisHGood.gauss_bound (b a : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, b ≤ z.re → z.re ≤ a →
    ‖Complex.exp (z ^ 2) * (z - 1)‖ * (1 + ‖z‖) ^ 2 ≤ M := by sorry
