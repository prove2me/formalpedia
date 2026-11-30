-- Prove2me | Theorems.hex_e2.hex_93.Thm_Kyprianou_Ch05_laplaceAtOneCumulativeIntegral
-- name    : Kyprianou.Ch05.laplaceAtOneCumulativeIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:05.374155+00:00
-- url     : https://prove2.me/theorems/e293002e-ce8b-49cf-a1e1-7b2fe5a52b87
-- title:
--   Laplace transform at one equals the exponentially weighted cumulative integral
-- statement:
--   Laplace transform at one equals the exponentially weighted cumulative integral
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.laplaceAtOneCumulativeIntegral
    (U : Measure Real) (hs : U (Iio 0) = 0)
    (hf : ∀ x : Real, U (Icc 0 x) < ⊤)
    (hi : IntegrableOn (fun y : Real => Real.exp (-y)*(U (Icc 0 y)).toReal) (Ioi 0)) :
    positiveLaplace U 1 ≠ ⊤ ∧
    (positiveLaplace U 1).toReal = ∫ y in Ioi (0 : Real),
      Real.exp (-y)*(U (Icc 0 y)).toReal := by sorry
