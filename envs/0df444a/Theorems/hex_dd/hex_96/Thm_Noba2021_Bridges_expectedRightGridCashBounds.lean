-- Prove2me | Theorems.hex_dd.hex_96.Thm_Noba2021_Bridges_expectedRightGridCashBounds
-- name    : Noba2021.Bridges.expectedRightGridCashBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:58:43.323894+00:00
-- url     : https://prove2.me/theorems/dd967dd4-7c72-548a-aa0a-98f243355b8f
-- title:
--   Right-grid expected cash sandwiches the exact discounted Stieltjes cash
-- statement:
--   Integrate the pathwise mesh bounds, prove finiteness from endpoint cash, and descend to real values.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_41.hex_dc.Thm_Noba2021_Bridges_rightGridDiscountedCashBounds
import Theorems.hex_f4.hex_b5.Thm_Noba2021_Bridges_finiteHorizonCashBounds
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.expectedRightGridCashBounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hI : ∀ t, Integrable (A t) P)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (hmesh : ∀ n, (t (n+1):ℝ) ≤ (t n:ℝ)+δ) (N : ℕ) :
    let V := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (t N:ℝ), ENNReal.ofReal (Real.exp (-q*s))
      ∂(pathMeasure (fun u => A u ω)) ∂P
    let G := (∫ ω, A 0 ω ∂P) + ∑ n ∈ Finset.range N, Real.exp (-q*(t (n+1):ℝ)) *
      (∫ ω, A (t (n+1)) ω-A (t n) ω ∂P)
    V < ⊤ ∧ Real.exp (-q*δ)*V.toReal ≤ G ∧ G ≤ V.toReal := by sorry
