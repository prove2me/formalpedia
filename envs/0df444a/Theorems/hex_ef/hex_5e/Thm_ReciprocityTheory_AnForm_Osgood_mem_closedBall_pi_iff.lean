-- Prove2me | Theorems.hex_ef.hex_5e.Thm_ReciprocityTheory_AnForm_Osgood_mem_closedBall_pi_iff
-- name    : ReciprocityTheory.AnForm.Osgood.mem_closedBall_pi_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:18:46.695535+00:00
-- url     : https://prove2.me/theorems/ef5e4e35-c239-407f-b4b5-6423f362b361
-- title:
--   Osgood: mem closed Ball pi iff
-- statement:
--   The Osgood construction uses the mem closed Ball pi iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/AnalyticCharts/OsgoodA.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/AnalyticCharts/OsgoodA.lean#L29-L31

import Mathlib
import Definitions.hex_20.hex_b0.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_OsgoodA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.Osgood
open Complex Metric MeasureTheory Set Filter Topology
open scoped Real

theorem ReciprocityTheory.AnForm.Osgood.mem_closedBall_pi_iff {n : ℕ} {c z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ closedBall c r ↔ ∀ i, z i ∈ closedBall (c i) r := by sorry
