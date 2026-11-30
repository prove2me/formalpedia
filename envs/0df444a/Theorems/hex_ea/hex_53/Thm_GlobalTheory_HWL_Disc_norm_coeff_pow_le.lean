-- Prove2me | Theorems.hex_ea.hex_53.Thm_GlobalTheory_HWL_Disc_norm_coeff_pow_le
-- name    : GlobalTheory.HWL.Disc.norm_coeff_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:16:26.422899+00:00
-- url     : https://prove2.me/theorems/ea530348-3e2a-5d9e-927d-7df513e86fd6
-- title:
--   Disc: norm coeff pow le
-- statement:
--   The Disc construction uses the norm coeff pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L90-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L90-L106

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]

theorem GlobalTheory.HWL.Disc.norm_coeff_pow_le (y : K⟦X⟧) (k : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : ∀ i ≤ k, ‖coeff i y‖ ≤ r * R ^ i) (m : ℕ) : ∀ i ≤ k, ‖coeff i (y ^ m)‖ ≤ r ^ m * R ^ i := by sorry
