-- Prove2me | Theorems.hex_e4.hex_f1.Thm_GroundTheory_Automorphic_Sobolev_dT_cons
-- name    : GroundTheory.Automorphic.Sobolev.dT_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:00:29.729933+00:00
-- url     : https://prove2.me/theorems/e4f18082-a18c-48c4-880a-1382c53bd32b
-- title:
--   Sobolev: d T cons
-- statement:
--   The Sobolev construction uses the d T cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L41-L47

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

theorem GroundTheory.Automorphic.Sobolev.dT_cons {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (a : 𝔼) (v : Fin k → 𝔼) :
    dT (Fin.cons a v) f = fun x ↦ fderiv ℝ (dT v f) x a := by sorry
