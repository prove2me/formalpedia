-- Prove2me | Theorems.hex_ea.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_fderiv_fderiv_apply_comm
-- name    : GroundTheory.Automorphic.Sobolev.fderiv_fderiv_apply_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:00:54.540881+00:00
-- url     : https://prove2.me/theorems/eac0f4de-8f60-4c99-bfb7-46e0b50e68a7
-- title:
--   Sobolev: fderiv fderiv apply comm
-- statement:
--   The Sobolev construction uses the fderiv fderiv apply comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L78-L87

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

theorem GroundTheory.Automorphic.Sobolev.fderiv_fderiv_apply_comm {g : 𝔼 → ℂ} (hg : ContDiff ℝ ∞ g) (x a b : 𝔼) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y b) x a = fderiv ℝ (fun y ↦ fderiv ℝ g y a) x b := by sorry
