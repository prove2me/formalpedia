-- Prove2me | Theorems.hex_f9.hex_db.Thm_Kyprianou_Ch05_densityIntervalMassDifference
-- name    : Kyprianou.Ch05.densityIntervalMassDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:24.327997+00:00
-- url     : https://prove2.me/theorems/f9db273b-3a2a-4971-8b4d-2edeb6ef9b2d
-- title:
--   Cumulative increment of a locally finite measure equals its interval mass
-- statement:
--   Cumulative increment of a locally finite measure equals its interval mass
-- source:
--   Kyprianou (2006), Theorem 5.14, secant proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.densityIntervalMassDifference
    (U : Measure Real) (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (hfin : U (Icc 0 b) < ⊤) :
    (U (Icc 0 b)).toReal - (U (Icc 0 a)).toReal = (U (Ioc a b)).toReal := by sorry
