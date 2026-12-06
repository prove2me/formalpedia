-- Prove2me | Theorems.hex_f2.hex_de.Thm_Kyprianou_Ch09_McKean_esscherRootCriticalSlope
-- name    : Kyprianou.Ch09.McKean.esscherRootCriticalSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:35:16.123981+00:00
-- url     : https://prove2.me/theorems/f2deb2d9-26c5-5c50-ab06-e23db137bdd9
-- title:
--   Critical Esscher slope at unit tilting
-- statement:
--   Identify the limiting secant at the unit exponent using differentiability.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology
set_option autoImplicit false

/-- At a differentiable Laplace exponent point, the removable Esscher
coefficient agrees with the derivative once the largest-root branch
approaches from the right. -/

theorem Kyprianou.Ch09.McKean.esscherRootCriticalSlope (ψ Φ : ℝ → ℝ) (c d : ℝ)
    (hd : HasDerivAt ψ d c)
    (hC : Tendsto (fun h : ℝ => Φ (h+ψ c)) (𝓝[>] 0) (𝓝 c))
    (hR : ∀ h : ℝ, 0 < h → c < Φ (h+ψ c) ∧ ψ (Φ (h+ψ c)) = h+ψ c) :
    Tendsto (fun h : ℝ => h / (Φ (h+ψ c)-c)) (𝓝[>] 0) (𝓝 d) := by sorry
