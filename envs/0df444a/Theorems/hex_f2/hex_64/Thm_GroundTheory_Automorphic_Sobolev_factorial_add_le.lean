-- Prove2me | Theorems.hex_f2.hex_64.Thm_GroundTheory_Automorphic_Sobolev_factorial_add_le
-- name    : GroundTheory.Automorphic.Sobolev.factorial_add_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:46:39.959323+00:00
-- url     : https://prove2.me/theorems/f264b199-9191-404a-883c-68f77a483b36
-- title:
--   Sobolev: factorial add le
-- statement:
--   The Sobolev construction uses the factorial add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L31-L38

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.factorial_add_le (k σ : ℕ) :
    ((k + σ).factorial : ℝ) ≤ 2 ^ (k + σ) * k.factorial * σ.factorial := by sorry
