-- Prove2me | Theorems.hex_e4.hex_80.Thm_DeGiorgi_superExactFwd_rhs_dom_on_ball
-- name    : DeGiorgi.superExactFwd_rhs_dom_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:57.679538+00:00
-- url     : https://prove2.me/theorems/e4805563-0dcd-5325-99cd-e922b6c50bbc
-- title:
--   De Giorgi: super Exact Fwd rhs dom on ball
-- statement:
--   The De Giorgi construction uses the super Exact Fwd rhs dom on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L363-L378
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L363-L378

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.superExactFwd_rhs_dom_on_ball
    {u : E → ℝ} {p s : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (_hs : 0 < s)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) s, 0 < u x) :
    ∀ n, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      |superExactShiftPow (superEpsSeq n) p (u x)| ≤ 1 + |u x| ^ p := by sorry
