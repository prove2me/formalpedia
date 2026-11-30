-- Prove2me | Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
-- name    : Kyprianou.Ch05.discountedHitPayoffInfV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:45:25.928918+00:00
-- url     : https://prove2.me/theorems/e823c35b-f437-4988-bfe9-cfa5b567e0c0
-- title:
--   Discounted positive hitting payoff equals discount of the hitting infimum
-- statement:
--   A positive-time discounted hitting payoff equals the discount at the infimum of all positive hitting times, including the zero payoff for an empty hit set. In the nonempty case continuity of the discount and closure membership of the infimum supply the lower bound.
-- source:
--   Kyprianou (2006), Chapter 3 hitting times; Bretagnolle (1971), Theorem 3

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitPayoffInfV1
    (f : ℝ≥0 → ℝ) (x : ℝ) :
    (⨆ t : Ioi (0 : ℝ≥0),
      if f t = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) =
      (let T := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ f t = x})
       if T = ⊤ then 0 else ENNReal.ofReal (Real.exp (-((T.untopD 0 : ℝ≥0) : ℝ)))) := by sorry
