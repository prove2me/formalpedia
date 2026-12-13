-- Prove2me | Theorems.hex_f7.hex_74.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailFromLower
-- name    : RefractedLevy2010.Bridges.shiftedDerivativeTailFromLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:16.805321+00:00
-- url     : https://prove2.me/theorems/f7749b64-6127-588b-9168-cd83311014c3
-- title:
--   Uniform shifted derivative tail bound on each half-line
-- statement:
--   Translate the lower branch and bound its exponential factor uniformly on each half-line.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedDerivativeTailFromLower (W : ℝ → ℝ) (r b y l : ℝ) (hr : 0 ≤ r) (hy : l ≤ y) (hyb : y ≤ b)
    (hW : Monotone W) (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    IntegrableOn (fun z => Real.exp (-r*z)*deriv W (z-y)) (Ioi b) ∧
      tailLaplace (fun z => deriv W (z-y)) r b ≤ Real.exp (-r*l)*tailLaplace (deriv W) r 0  := by sorry
