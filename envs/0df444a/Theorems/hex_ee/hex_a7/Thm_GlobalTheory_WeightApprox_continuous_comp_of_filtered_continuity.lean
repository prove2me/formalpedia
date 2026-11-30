-- Prove2me | Theorems.hex_ee.hex_a7.Thm_GlobalTheory_WeightApprox_continuous_comp_of_filtered_continuity
-- name    : GlobalTheory.WeightApprox.continuous_comp_of_filtered_continuity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:46.862216+00:00
-- url     : https://prove2.me/theorems/eea7c46f-fbc1-42aa-b75f-83ecb5a1ad81
-- title:
--   Weight Approx: continuous comp of filtered continuity
-- statement:
--   The Weight Approx construction uses the continuous comp of filtered continuity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoIntegralWeightsApproxReal.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoIntegralWeightsApproxReal.lean#L15-L42

import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula Filter Topology
open GlobalTheory GlobalTheory.WeightApprox

theorem GlobalTheory.WeightApprox.continuous_comp_of_filtered_continuity {ι : Type} [Fintype ι] {N : ℕ} (Φ : Pol ι N →ₗ[ℝ] ℝ) (d : ℕ) :
    ∀ Q : Pol ι N, Continuous (fun lam : ι → Fin N → ℝ => Φ (linRoot lam ^ d * Q)) := by sorry
