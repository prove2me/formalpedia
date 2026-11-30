-- Prove2me | Theorems.hex_e6.hex_45.Thm_GlobalTheory_CompanionTheory_WaveSpd_inv_mul_mem_GLs
-- name    : GlobalTheory.CompanionTheory.WaveSpd.inv_mul_mem_GLs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:58.386168+00:00
-- url     : https://prove2.me/theorems/e645aaba-5c8f-50bc-a092-e895a2ba32b3
-- title:
--   Wave Spd: inv mul mem GLs
-- statement:
--   The Wave Spd construction uses the inv mul mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivative.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TranslatedLengthBoundedDerivative.lean#L25-L30

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_84.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TranslatedLengthBoundedDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveSpd.inv_mul_mem_GLs {x y : Mat n} (hx : x ∈ GLs n) (hy : y ∈ GLs n) : x⁻¹ * y ∈ GLs n := by sorry
