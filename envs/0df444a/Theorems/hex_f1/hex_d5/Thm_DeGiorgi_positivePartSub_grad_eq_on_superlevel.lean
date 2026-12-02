-- Prove2me | Theorems.hex_f1.hex_d5.Thm_DeGiorgi_positivePartSub_grad_eq_on_superlevel
-- name    : DeGiorgi.positivePartSub_grad_eq_on_superlevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:49.32889+00:00
-- url     : https://prove2.me/theorems/f1d582e5-800d-5981-b9e7-737fe858d512
-- title:
--   De Giorgi: positive Part Sub grad eq on superlevel
-- statement:
--   The De Giorgi construction uses the positive Part Sub grad eq on superlevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L791-L821
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L791-L821

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.positivePartSub_grad_eq_on_superlevel
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x = hw_trunc.weakGrad x := by sorry
