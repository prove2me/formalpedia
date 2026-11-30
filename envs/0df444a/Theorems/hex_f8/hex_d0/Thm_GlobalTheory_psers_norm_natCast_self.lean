-- Prove2me | Theorems.hex_f8.hex_d0.Thm_GlobalTheory_psers_norm_natCast_self
-- name    : GlobalTheory.psers_norm_natCast_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:39.423355+00:00
-- url     : https://prove2.me/theorems/f8d0c59d-597e-5f92-bbab-a83358974454
-- title:
--   Global Theory: psers norm nat Cast self
-- statement:
--   The Global Theory construction uses the psers norm nat Cast self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoUntiltFrobeniusSeriesTermNormsZero.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoUntiltFrobeniusSeriesTermNormsZero.lean#L7-L10

import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_d3.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoUntiltFrobeniusSeriesTermNormsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory

theorem GlobalTheory.psers_norm_natCast_self (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by sorry
