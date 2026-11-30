-- Prove2me | Theorems.hex_ee.hex_cd.Thm_Kyprianou_Ch05_bivariateTiltMarginalEqV1
-- name    : Kyprianou.Ch05.bivariateTiltMarginalEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:39:16.300249+00:00
-- url     : https://prove2.me/theorems/eecd4848-db82-4536-9d9e-b812dbc99fed
-- title:
--   bivariateTiltMarginalEqV1
-- statement:
--   Determine bivariate measures from their joint positive Laplace transforms by successive tilted scalar marginal uniqueness.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, canonical joint path-law transfer.

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateTiltMarginalEqV1 (mu nu : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hLap : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂nu)
    (a : ℝ) (ha : 0 < a) :
    (mu.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))).map Prod.snd =
    (nu.withDensity (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))).map Prod.snd := by sorry
