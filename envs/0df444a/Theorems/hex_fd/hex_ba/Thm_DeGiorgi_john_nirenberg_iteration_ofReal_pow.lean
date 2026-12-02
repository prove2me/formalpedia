-- Prove2me | Theorems.hex_fd.hex_ba.Thm_DeGiorgi_john_nirenberg_iteration_ofReal_pow
-- name    : DeGiorgi.john_nirenberg_iteration_ofReal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:11:44.493715+00:00
-- url     : https://prove2.me/theorems/fdbaad48-857e-5a48-85ae-6515a0b58f27
-- title:
--   De Giorgi: john nirenberg iteration of Real pow
-- statement:
--   `ENNReal.ofReal θ ^ n = ENNReal.ofReal (θ ^ n)` for `θ ≥ 0`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L129-L135
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L129-L135

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.john_nirenberg_iteration_ofReal_pow (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    ENNReal.ofReal θ ^ n = ENNReal.ofReal (θ ^ n) := by sorry
