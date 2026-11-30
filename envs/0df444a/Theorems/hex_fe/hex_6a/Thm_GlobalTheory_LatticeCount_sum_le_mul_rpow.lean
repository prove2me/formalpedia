-- Prove2me | Theorems.hex_fe.hex_6a.Thm_GlobalTheory_LatticeCount_sum_le_mul_rpow
-- name    : GlobalTheory.LatticeCount.sum_le_mul_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:23.639128+00:00
-- url     : https://prove2.me/theorems/fe6aa6e1-a2c6-5a7e-9fa6-ac1ecd7b3a21
-- title:
--   Lattice Count: sum le mul rpow
-- statement:
--   The Lattice Count construction uses the sum le mul rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L64-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L64-L90

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.LatticeCount.sum_le_mul_rpow [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    [Nontrivial V] {s : ℝ} (hs : (finrank ℝ V : ℝ) < s) (Λ : AddSubgroup V) {r : ℝ} (hr : 0 < r)
    (hmin : ∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) (t : Finset ((Λ : Set V) \ {0} : Set V)) :
    ∑ x ∈ t, (1 + ‖(x : V)‖) ^ (-s) ≤
      (2 ^ s * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂μ).toReal * 2 ^ finrank ℝ V /
        (μ (ball 0 1)).toReal) * r ^ (-(finrank ℝ V : ℝ)) := by sorry
