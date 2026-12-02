-- Prove2me | Theorems.hex_e9.hex_7f.Thm_DeGiorgi_smoothGradNorm_eq_zero_of_notMem_tsupport
-- name    : DeGiorgi.smoothGradNorm_eq_zero_of_notMem_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:41:42.704264+00:00
-- url     : https://prove2.me/theorems/e97f10d8-eee4-5f59-a68b-f3924cf0af2a
-- title:
--   De Giorgi: smooth Grad Norm eq zero of not Mem tsupport
-- statement:
--   The De Giorgi construction uses the smooth Grad Norm eq zero of not Mem tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L60-L69
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L60-L69

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.smoothGradNorm_eq_zero_of_notMem_tsupport
    {u : E → ℝ} {x : E} (hx : x ∉ tsupport u) :
    smoothGradNorm u x = 0 := by sorry
