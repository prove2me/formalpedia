-- Prove2me | Theorems.hex_fa.hex_ce.Thm_DeGiorgi_moserClippedPosPartWitness_grad_zero_on_toplevel
-- name    : DeGiorgi.moserClippedPosPartWitness_grad_zero_on_toplevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:02.377733+00:00
-- url     : https://prove2.me/theorems/faced627-2cfb-5c35-b636-9c899d133f06
-- title:
--   De Giorgi: moser Clipped Pos Part Witness grad zero on toplevel
-- statement:
--   The De Giorgi construction uses the moser Clipped Pos Part Witness grad zero on toplevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L904-L971
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L904-L971

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserClippedPosPartWitness_grad_zero_on_toplevel
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      N ≤ u x →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x = 0 := by sorry
