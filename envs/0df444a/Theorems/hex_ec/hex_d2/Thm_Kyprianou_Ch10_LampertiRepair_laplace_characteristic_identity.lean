-- Prove2me | Theorems.hex_ec.hex_d2.Thm_Kyprianou_Ch10_LampertiRepair_laplace_characteristic_identity
-- name    : Kyprianou.Ch10.LampertiRepair.laplace_characteristic_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:26:08.786226+00:00
-- url     : https://prove2.me/theorems/ecd2af1a-8a13-54d2-9831-b31027c97943
-- title:
--   The branching characteristic preserves the Laplace solution
-- statement:
--   Differentiate the transform along the scalar branching characteristic.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.laplace_characteristic_identity (F D : ℝ → ℝ → ℝ) (ψ y : ℝ → ℝ) (q T H : ℝ) (hT : 0 ≤ T) (hTH : T < H)
    (hy0 : y 0 = q)
    (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t)
    (htime : ∀ t ≥ 0, ∀ q > 0,
      HasDerivWithinAt (fun s => F s q) (-(ψ q * D t q)) (Ici t) t)
    (hLocal : ∀ t ≥ 0, ∀ q > 0, ∀ ε > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
        ∀ z : ℝ, ‖z-q‖ < δ → HasDerivAt (F s) (D s z) z ∧ ‖D s z - D t q‖ < ε)
    (hCont : ContinuousOn (fun s => F s (y (T-s))) (Icc 0 T)) :
    F T q = F 0 (y T) := by
  sorry
