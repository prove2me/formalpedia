-- Prove2me | Theorems.hex_f6.hex_70.Thm_GroundTheory_Automorphic_Sobolev_pdT_pderiv_comm
-- name    : GroundTheory.Automorphic.Sobolev.pdT_pderiv_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:37.484942+00:00
-- url     : https://prove2.me/theorems/f670fbc7-820e-496b-acab-22b3fd533fb0
-- title:
--   Sobolev: pd T pderiv comm
-- statement:
--   The Sobolev construction uses the pd T pderiv comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L131-L133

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

theorem GroundTheory.Automorphic.Sobolev.pdT_pderiv_comm {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (I : Fin k → Fin n)
    (α : Fin n → ℕ) : pdT I (pderiv α f) = pderiv α (pdT I f) := by sorry
