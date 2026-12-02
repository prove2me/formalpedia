-- Prove2me | Theorems.hex_ff.hex_d4.Thm_DeGiorgi_local_ae_bound_on_halfBall_of_subsolution
-- name    : DeGiorgi.local_ae_bound_on_halfBall_of_subsolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:02.030775+00:00
-- url     : https://prove2.me/theorems/ffd415a0-71dd-5e4b-974f-592e0af54466
-- title:
--   De Giorgi: local ae bound on half Ball of subsolution
-- statement:
--   The De Giorgi construction uses the local ae bound on half Ball of subsolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L387-L442
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L387-L442

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.local_ae_bound_on_halfBall_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hball_sub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2))), max (u x) 0 ≤ lamStar := by sorry
