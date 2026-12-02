-- Prove2me | Theorems.hex_f9.hex_7b.Thm_DeGiorgi_moser_geometric_majorant
-- name    : DeGiorgi.moser_geometric_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:37.728154+00:00
-- url     : https://prove2.me/theorems/f97b541d-bf36-51f0-9311-3288a532af77
-- title:
--   De Giorgi: moser geometric majorant
-- statement:
--   The De Giorgi construction uses the moser geometric majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L413-L571
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L413-L571

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_geometric_majorant
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) :
    ∀ n,
      moserIterMajorant (d := d) A (u := u) p₀ n ≤
        moserLinftyMajorant (d := d) A (u := u) p₀ := by sorry
