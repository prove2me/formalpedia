-- Prove2me | Theorems.hex_fa.hex_50.Thm_RefractedLevy2010_Bridges_exponentialScaleTailCoefficient
-- name    : RefractedLevy2010.Bridges.exponentialScaleTailCoefficient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:03.8379+00:00
-- url     : https://prove2.me/theorems/fa501d60-61f8-51cc-b78c-367c4ecaf345
-- title:
--   Integrate exact derivative of the finite scale sum against the shifted exponential tail
-- statement:
--   Integrate exact derivative of the finite scale sum against the shifted exponential tail.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.exponentialScaleTailCoefficient {ι : Type*} [Fintype ι] (D θ : ι → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0:ℝ), W t = ∑ i,D i*Real.exp (θ i*t))
    (r b : ℝ) (hb : 0 ≤ b) (hr : ∀ i, θ i < r) :
    r*Real.exp (r*b)*tailLaplace (deriv W) r b =
      r*∑ i,D i*θ i*Real.exp (θ i*b)/(r-θ i)  := by sorry
