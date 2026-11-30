-- Prove2me | Theorems.hex_ec.hex_09.Thm_GroundTheory_Automorphic_Sobolev_hsD_add_sq
-- name    : GroundTheory.Automorphic.Sobolev.hsD_add_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:01:20.709253+00:00
-- url     : https://prove2.me/theorems/ec0939de-4b10-47a9-9ccd-dc9d24391a32
-- title:
--   Sobolev: hs D add sq
-- statement:
--   The Sobolev construction uses the hs D add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L271-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L271-L280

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

theorem GroundTheory.Automorphic.Sobolev.hsD_add_sq {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (m k : ℕ) (x : 𝔼) :
    hsD (m + k) f x ^ 2 = ∑ I : Fin k → Fin n, hsD m (pdT I f) x ^ 2 := by sorry
