-- Prove2me | Theorems.hex_ed.hex_07.Thm_DeGiorgi_support_smoothGradNorm_subset_tsupport
-- name    : DeGiorgi.support_smoothGradNorm_subset_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:41:46.636156+00:00
-- url     : https://prove2.me/theorems/ed073c90-570a-546a-8396-397afb4077bd
-- title:
--   De Giorgi: support smooth Grad Norm subset tsupport
-- statement:
--   The De Giorgi construction uses the support smooth Grad Norm subset tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L72-L77
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L72-L77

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

theorem DeGiorgi.support_smoothGradNorm_subset_tsupport
    {u : E → ℝ} :
    Function.support (smoothGradNorm u) ⊆ tsupport u := by sorry
