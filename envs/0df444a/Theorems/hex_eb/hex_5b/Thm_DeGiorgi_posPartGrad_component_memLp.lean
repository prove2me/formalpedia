-- Prove2me | Theorems.hex_eb.hex_5b.Thm_DeGiorgi_posPartGrad_component_memLp
-- name    : DeGiorgi.posPartGrad_component_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:04.890923+00:00
-- url     : https://prove2.me/theorems/eb5bc4a7-f8a9-5b41-b04a-8fe274cf54b5
-- title:
--   De Giorgi: pos Part Grad component mem Lp
-- statement:
--   Each component of the truncated positive-part gradient lies in `L²`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/PositivePartPrelude.lean#L52-L63
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/PositivePartPrelude.lean#L52-L63

import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Definitions.hex_84.hex_d6.Def_DeGiorgi_SobolevSpace_PositivePartPrelude
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.posPartGrad_component_memLp
    {Ω : Set E} {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω) (i : Fin d) :
    MemLp (fun x => (if 0 < u x then hw.weakGrad x else 0) i) 2
      (volume.restrict Ω) := by sorry
