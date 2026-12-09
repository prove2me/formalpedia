-- Prove2me | Theorems.hex_f8.hex_87.Thm_Noba2021_Bridges_uniformErrorEnvelope
-- name    : Noba2021.Bridges.uniformErrorEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:07:57.069946+00:00
-- url     : https://prove2.me/theorems/f88751c4-a3e9-5a59-8b09-b313cae02f16
-- title:
--   Uniform short-time error has a vanishing scalar envelope
-- statement:
--   The supremum of the normalized global residual is finite, and the uniform local error inequality forces its right limit to zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformErrorEnvelope (R : ℝ → ℝ → ℝ)
    (hB : ∀ t, t>0 → BddAbove (range (fun x => |R t x|/t)))
    (h : ∀ ε>0, ∃ δ>0, ∀ t, 0<t → t<δ → ∀ x, |R t x|≤t*ε) :
    ∃ e : ℝ → ℝ,
      (∀ t, 0≤e t) ∧ Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        ∀ t, 0<t → ∀ x, |R t x|≤t*e t := by sorry
