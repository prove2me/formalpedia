-- Prove2me | Theorems.hex_f9.hex_ca.Thm_GlobalTheory_CompanionTheory_WaveSpd_DensDeriv_hasDerivAt_Rt
-- name    : GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.hasDerivAt_Rt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:30:57.481424+00:00
-- url     : https://prove2.me/theorems/f9caaddb-09a4-5e9c-98c6-73a521bea323
-- title:
--   Dens Deriv: has Deriv At Rt
-- statement:
--   The Dens Deriv construction uses the has Deriv At Rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivative.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivative.lean#L128-L130

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.DensDeriv
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.hasDerivAt_Rt {u : ℝ → Mat n → W} (hu : Sm u) (X : Mat n) (s : ℝ) {y : Mat n}
    (hy : y ∈ GLs n) : HasDerivAt (fun r => Rt X u r y) (Rr X (dt u s) y) s := by sorry
