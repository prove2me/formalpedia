-- Prove2me | Theorems.hex_e7.hex_49.Thm_GroundTheory_Automorphic_Sobolev_vfOp_congr_of_eqOn
-- name    : GroundTheory.Automorphic.Sobolev.vfOp_congr_of_eqOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:51:53.118795+00:00
-- url     : https://prove2.me/theorems/e749f4b1-dbd4-4f51-9c42-b8f72ab5e5aa
-- title:
--   Sobolev: vf Op congr of eq On
-- statement:
--   The Sobolev construction uses the vf Op congr of eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L252-L255

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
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
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.vfOp_congr_of_eqOn {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u v : 𝔼 → ℂ} (h : Set.EqOn u v Ω)
    (c : 𝔼 → 𝔼) {x : 𝔼} (hx : x ∈ Ω) : vfOp c u x = vfOp c v x := by sorry
