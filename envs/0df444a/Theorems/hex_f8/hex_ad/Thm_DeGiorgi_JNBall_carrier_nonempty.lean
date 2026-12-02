-- Prove2me | Theorems.hex_f8.hex_ad.Thm_DeGiorgi_JNBall_carrier_nonempty
-- name    : DeGiorgi.JNBall.carrier_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:12:17.663243+00:00
-- url     : https://prove2.me/theorems/f8ad1ee6-3f39-526d-b3db-684342c891f0
-- title:
--   JNBall: carrier nonempty
-- statement:
--   The JNBall construction uses the carrier nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L76-L77
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L76-L77

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.JNBall

theorem DeGiorgi.JNBall.carrier_nonempty {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    b.carrier.Nonempty := by sorry
