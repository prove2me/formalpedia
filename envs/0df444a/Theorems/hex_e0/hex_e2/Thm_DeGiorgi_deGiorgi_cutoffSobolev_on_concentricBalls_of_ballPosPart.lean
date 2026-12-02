-- Prove2me | Theorems.hex_e0.hex_e2.Thm_DeGiorgi_deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart
-- name    : DeGiorgi.deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:13.341991+00:00
-- url     : https://prove2.me/theorems/e0e293d8-7dbf-5635-a420-cecaadb1e253
-- title:
--   De Giorgi: de Giorgi cutoff Sobolev on concentric Balls of ball Pos Part
-- statement:
--   Sobolev/Hölder step for De Giorgi pre-iteration on concentric balls.
--
--   The argument passes through a zero-trace cutoff witness for
--   `η² (u - θ)₊`. The originally intended statement with only the bare
--   `θ`-truncation gradient on the right-hand side is false, e.g. for constant
--   superlevel functions. The proof here records the actual Chapter 05 mechanism:
--
--   1. build a `W₀^{1,2}` witness for `η² (u - θ)₊`,
--   2. zero-extend it to the whole space,
--   3. apply whole-space Sobolev, and
--   4. combine it with the `L²`-to-`L^{2d/(d-2)}` restriction estimate on
--      `{x | λ < u x}`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean#L666-L709
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean#L666-L709

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgi_cutoffSobolev_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam : ℝ}
    (hd : 2 < (d : ℝ))
    (hr : 0 < r) (hrs : r < s)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hθl : θ < lam)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (_hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s) :
    ∃ hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u θ) (Metric.ball x₀ s),
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        (C_gns d 2) ^ 2 *
          (∫ x in Metric.ball x₀ s, ‖hwηθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ)) := by sorry
