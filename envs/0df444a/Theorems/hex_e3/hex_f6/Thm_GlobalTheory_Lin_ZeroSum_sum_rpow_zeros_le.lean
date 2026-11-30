-- Prove2me | Theorems.hex_e3.hex_f6.Thm_GlobalTheory_Lin_ZeroSum_sum_rpow_zeros_le
-- name    : GlobalTheory.Lin.ZeroSum.sum_rpow_zeros_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:32:57.227358+00:00
-- url     : https://prove2.me/theorems/e3f690d7-cc68-517b-abe6-67d4cc563266
-- title:
--   Zero Sum: sum rpow zeros le
-- statement:
--   The Zero Sum construction uses the sum rpow zeros le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLe.lean#L124-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLe.lean#L124-L232

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogFreeZeroDensityDirichletOneModulusStatement
import Definitions.hex_c4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedDerivLogDerivDirichletLViaNearbyZerosStatement
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.ZeroSum

theorem GlobalTheory.Lin.ZeroSum.sum_rpow_zeros_le : ∃ A C η₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < η₀ ∧ ∀ (q : ℕ) [NeZero q] (T u η : ℝ), 2 ≤ T → ((q : ℝ) * T) ^ A ≤ u → 0 ≤ η → ∑ χ : DirichletCharacter ℂ q, (∑ᶠ ρ ∈ zerosBox χ (1 / 2) T ∩ {ρ | ρ.re ≤ 1 - η}, (ord χ ρ : ℝ) * u ^ (ρ.re - 1)) ≤ C * (u ^ (-η / 2) + u ^ (-η₀)) := by sorry
