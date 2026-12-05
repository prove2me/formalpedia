-- Prove2me | Theorems.hex_e5.hex_1b.Thm_Kyprianou_Ch08_StageB_esscher_right_root_coefficient_limit
-- name    : Kyprianou.Ch08.StageB.esscher_right_root_coefficient_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:32:44.235501+00:00
-- url     : https://prove2.me/theorems/e51b695a-b782-5743-8914-8c23a2a17deb
-- title:
--   Right root quotient at the Esscher boundary
-- statement:
--   If an exponent has a largest right root with the usual scale-transform threshold property, the boundary Esscher quotient at a root equals the exponent’s finite right slope when the root is largest. If the chosen root differs from the largest one, the quotient tends to zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter Set Topology

/-- Transfer the right slope of an exponent to the zero-discount
    quotient formed with its largest right root. If the selected Esscher
    parameter is a different root, the limit is zero instead. -/

theorem Kyprianou.Ch08.StageB.esscher_right_root_coefficient_limit (ψ φ : ℝ → ℝ)
    (hR : ∀ q : ℝ, 0 ≤ q → 0 ≤ φ q ∧ ψ (φ q) = q)
    (hD : ∀ q : ℝ, 0 ≤ q → ∀ β : ℝ, 0 ≤ β → (φ q < β ↔ q < ψ β))
    (p c : ℝ) (hp : 0 ≤ p) (hc : ψ c = p) :
    (c ≠ φ p → Tendsto (fun h : ℝ => h / (φ (h+p)-c)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (c = φ p → ∀ d : ℝ,
      Tendsto (fun h : ℝ => (ψ (c+h)-ψ c)/h) (𝓝[>] (0 : ℝ)) (𝓝 d) →
      Tendsto (fun h : ℝ => h / (φ (h+p)-c)) (𝓝[>] (0 : ℝ)) (𝓝 d)) := by sorry
