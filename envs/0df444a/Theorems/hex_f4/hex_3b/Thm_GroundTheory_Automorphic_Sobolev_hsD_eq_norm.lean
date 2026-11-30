-- Prove2me | Theorems.hex_f4.hex_3b.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_norm
-- name    : GroundTheory.Automorphic.Sobolev.hsD_eq_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:06:59.120947+00:00
-- url     : https://prove2.me/theorems/f43ba99c-37df-4b1f-9c00-de3f2385e18d
-- title:
--   Sobolev: hs D eq norm
-- statement:
--   The Sobolev construction uses the hs D eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L292-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L292-L294

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.hsD_eq_norm (k : ℕ) (f : 𝔼 → ℂ) (x : 𝔼) : hsD k f x = ‖hsVec k f x‖ := by sorry
