-- Prove2me | Theorems.hex_e9.hex_f3.Thm_KLP2012_Bridges_signedLaplaceBoundaryTransfer
-- name    : KLP2012.Bridges.signedLaplaceBoundaryTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:05:33.608396+00:00
-- url     : https://prove2.me/theorems/e9f3249b-5287-579f-ba44-8a8bae4d3d75
-- title:
--   Single-crossing Laplace weights propagate right-boundary sign
-- statement:
--   Compare the extra damping factor at the sign change of the antitone score. Take the lower reserve down to the boundary without requiring integrability at that boundary.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.signedLaplaceBoundaryTransfer (μ : Measure ℝ) (g w : ℝ → ℝ) (b : ℝ)
    (hw : ∀ t ∈ Ioi (0:ℝ), 0 ≤ w t) (hg : AntitoneOn g (Ioi (0:ℝ)))
    (hi : ∀ x>b,IntegrableOn (fun t=>Real.exp (-x*t)*(w t*g t)) (Ioi (0:ℝ)) μ)
    (c : ℝ) (hc : 0≤c)
    (hlim : Tendsto (fun x => ∫ t in Ioi (0:ℝ), Real.exp (-x*t)*(w t*g t) ∂μ)
      (𝓝[>] b) (𝓝 c)) :
    ∀ x>b,0≤∫ t in Ioi (0:ℝ),Real.exp (-x*t)*(w t*g t) ∂μ  := by sorry
