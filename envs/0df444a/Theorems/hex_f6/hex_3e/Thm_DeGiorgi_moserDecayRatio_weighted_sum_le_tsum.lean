-- Prove2me | Theorems.hex_f6.hex_3e.Thm_DeGiorgi_moserDecayRatio_weighted_sum_le_tsum
-- name    : DeGiorgi.moserDecayRatio_weighted_sum_le_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:31.773278+00:00
-- url     : https://prove2.me/theorems/f63ed416-f1d0-5076-9cfa-68fd250845b6
-- title:
--   De Giorgi: moser Decay Ratio weighted sum le tsum
-- statement:
--   The De Giorgi construction uses the moser Decay Ratio weighted sum le tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L395-L411
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L395-L411

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserDecayRatio_weighted_sum_le_tsum
    (hd : 2 < (d : ℝ)) (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => (i : ℝ) * moserDecayRatio d ^ i) ≤
      ∑' i : ℕ, (i : ℝ) * moserDecayRatio d ^ i := by sorry
