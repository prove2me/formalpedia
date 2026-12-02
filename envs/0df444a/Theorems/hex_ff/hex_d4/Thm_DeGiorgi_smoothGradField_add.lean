-- Prove2me | Theorems.hex_ff.hex_d4.Thm_DeGiorgi_smoothGradField_add
-- name    : DeGiorgi.smoothGradField_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:09.525375+00:00
-- url     : https://prove2.me/theorems/ffd4c930-eb00-540d-8a59-b46e4eecded6
-- title:
--   De Giorgi: smooth Grad Field add
-- statement:
--   The De Giorgi construction uses the smooth Grad Field add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L77-L91
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L77-L91

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.smoothGradField_add
    {u v : E → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    smoothGradField (fun x => u x + v x) =
      fun x => smoothGradField u x + smoothGradField v x := by sorry
