-- Prove2me | Theorems.hex_fb.hex_85.Thm_RefractedLevy2010_Bridges_farUpperRefractedKernel
-- name    : RefractedLevy2010.Bridges.farUpperRefractedKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:10:04.887233+00:00
-- url     : https://prove2.me/theorems/fb85bbfd-043e-505d-9d43-319d7492a1b8
-- title:
--   Pointwise normalized refracted kernel limit as the upper barrier diverges
-- statement:
--   The shifted scale ratio and dominated convolution yield the exact limit in both branches.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.farUpperRefractedKernel (W V : ℝ → ℝ) (δ b p r L M : ℝ) (hb : 0 ≤ b) (hpr : p < r)
    (hL : 0 < L) (hM : 0 < M)
    (hWm : Monotone W) (hVm : Measurable V) (hV0 : ∀ x < 0, V x = 0)
    (hVn : ∀ x, 0 ≤ V x) (hVpos : ∀ x > 0, 0 < V x)
    (hWpos : ∀ x > 0, 0 < W x)
    (hTW : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L))
    (hTV : Tendsto (fun x : ℝ => Real.exp (-r*x)*V x) atTop (𝓝 M))
    (hMW : Monotone (fun x : ℝ => Real.exp (-p*x)*W x))
    (hMV : Monotone (fun x : ℝ => Real.exp (-r*x)*V x))
    (hI : ∀ y ≤ b, IntegrableOn
      (fun z => Real.exp (-r*z)*deriv W (z-y)) (Ioi b)) :
    (∀ y ≤ b, Tendsto (fun a : ℝ => w W V δ b a y/V a) atTop
      (𝓝 (δ*tailLaplace (fun z => deriv W (z-y)) r b))) ∧
    (∀ y, Tendsto (fun a : ℝ => kernel W V δ b a y/V a) atTop
      (𝓝 (if b ≤ y then Real.exp (-r*y) else δ*tailLaplace (fun z => deriv W (z-y)) r b)))  := by sorry
