-- Prove2me | Theorems.hex_eb.hex_4f.Thm_Kyprianou_Ch08_StageB_phi_tendsto_zero_from_scale_domain
-- name    : Kyprianou.Ch08.StageB.phi_tendsto_zero_from_scale_domain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:57:20.494818+00:00
-- url     : https://prove2.me/theorems/eb4f6f94-d037-58ba-b722-6b7d7a6d24c7
-- title:
--   Right-continuity at zero of the largest-root curve from the Laplace domain
-- statement:
--   If ψ(Φ(0))=0, Φ(0) is nonnegative, and for nonnegative q and β the Laplace-domain equivalence β>Φ(q) iff ψ(β)>q holds, then Φ(q) tends to Φ(0) as q decreases to zero. This includes Φ(0)=0.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
open Filter Set Topology

/-- The largest-root curve in a Laplace threshold is continuous
at zero from positive discounts. -/

theorem Kyprianou.Ch08.StageB.phi_tendsto_zero_from_scale_domain (ψ φ : ℝ → ℝ)
    (h0 : 0 ≤ φ 0) (hψ0 : ψ (φ 0) = 0)
    (hD : ∀ q : ℝ, 0 ≤ q → ∀ β : ℝ, 0 ≤ β → (φ q < β ↔ q < ψ β)) :
    Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by sorry
