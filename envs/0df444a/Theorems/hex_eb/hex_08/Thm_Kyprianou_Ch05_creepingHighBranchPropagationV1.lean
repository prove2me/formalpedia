-- Prove2me | Theorems.hex_eb.hex_08.Thm_Kyprianou_Ch05_creepingHighBranchPropagationV1
-- name    : Kyprianou.Ch05.creepingHighBranchPropagationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:05:33.094125+00:00
-- url     : https://prove2.me/theorems/eb08faa7-29b7-429d-85a1-ff4877e9d4cb
-- title:
--   creepingHighBranchPropagationV1
-- statement:
--   Supremum of the high branch before a hypothetical low point is high by left upper semicontinuity. Near-origin high points and supermultiplicativity extend it, contradicting the supremum.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingHighBranchPropagationV1
    (p : ℝ → ℝ) (x L H : ℝ) (hx : 0 < x)
    (hLH : L < H) (hHpos : 0 < H) (hHle : H ≤ 1)
    (hNonneg : ∀ t : ℝ, 0 < t → 0 ≤ p t)
    (hMul : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hNear : ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, c < 1 →
      ∃ h ∈ Ioo (0 : ℝ) δ, c < p h)
    (hLeft : ∀ s : ℝ, 0 < s → ∀ c : ℝ, p s < c →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (s-δ) s, p t < c)
    (hGap : ∀ t ∈ Ioc (0 : ℝ) x, p t ≤ L ∨ H ≤ p t) :
    ∀ y ∈ Ioc (0 : ℝ) x, H ≤ p y := by sorry
