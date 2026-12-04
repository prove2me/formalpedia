-- Prove2me | Theorems.hex_e5.hex_55.Thm_GlobalTheory_T_gaussNormAcris_teichmuller_tilt_sub_eq_one
-- name    : GlobalTheory.T.gaussNormAcris_teichmuller_tilt_sub_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:09.514506+00:00
-- url     : https://prove2.me/theorems/e5550b8f-f741-583f-92b8-f7791d9909a1
-- title:
--   T: gauss Norm Acris teichmuller tilt sub eq one
-- statement:
--   The T construction uses the gauss Norm Acris teichmuller tilt sub eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaussNormAcrisTeichmullerTiltSubEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaussNormAcrisTeichmullerTiltSubEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisTeichmullerTiltSubEqOne
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisTeichmullerTiltSubEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussNormAcris_teichmuller_tilt_sub_eq_one : ∀ (l : ℕ) [Fact l.Prime] (ζ ζ' : Formalism.Per.Fl l), ‖(((ζ - ζ').untilt : Formalism.Per.OC l) : ℂ_[l])‖ = 1 → ∀ ρ : ℝ, (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → gC l ρ (tc l ζ - tc l ζ') = 1 := by sorry
