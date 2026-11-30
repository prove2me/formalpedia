-- Prove2me | Theorems.hex_e5.hex_9f.Thm_GlobalTheory_BK_FrobDecay_bd_of_coeff_zero
-- name    : GlobalTheory.BK.FrobDecay.bd_of_coeff_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:19.243072+00:00
-- url     : https://prove2.me/theorems/e59feac9-6f0d-5de7-82fc-3c8429f9a6f6
-- title:
--   Frob Decay: bd of coeff zero
-- statement:
--   The Frob Decay construction uses the bd of coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L50-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L50-L65

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.FrobDecay.bd_of_coeff_zero {r ρ N : ℝ} {f : K⟦X⟧} (hr : 0 < r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    (hf : CoeffBd r N f) (h0 : coeff 0 f = 0) : CoeffBd ρ (N / r * ρ) f := by sorry
