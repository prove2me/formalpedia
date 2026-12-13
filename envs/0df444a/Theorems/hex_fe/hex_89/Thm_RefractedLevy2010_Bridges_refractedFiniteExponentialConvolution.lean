-- Prove2me | Theorems.hex_fe.hex_89.Thm_RefractedLevy2010_Bridges_refractedFiniteExponentialConvolution
-- name    : RefractedLevy2010.Bridges.refractedFiniteExponentialConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:21.961436+00:00
-- url     : https://prove2.me/theorems/fe89025c-1fdc-590a-b46c-425581f732dc
-- title:
--   Evaluate the refraction convolution in finite exponential sums
-- statement:
--   Evaluate the refraction convolution in finite exponential sums.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractedFiniteExponentialConvolution {ι κ : Type*} [Fintype ι] [Fintype κ] (D θ : ι → ℝ) (E ρ : κ → ℝ)
    (W V : ℝ → ℝ) (hW : ∀ t ≥ 0,W t=∑ i,D i*Real.exp (θ i*t))
    (hV : ∀ t ≥ 0,V t=∑ j,E j*Real.exp (ρ j*t))
    (hDiff : ∀ i j,θ i ≠ ρ j) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x) :
    (∫ z in b..x,V (x-z)*deriv W z) = ∑ j,∑ i,
      E j*D i*θ i*(Real.exp (θ i*x)-Real.exp (θ i*b)*Real.exp (ρ j*(x-b)))/(θ i-ρ j)  := by sorry
