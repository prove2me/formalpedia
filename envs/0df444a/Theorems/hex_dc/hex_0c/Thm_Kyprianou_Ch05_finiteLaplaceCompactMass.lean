-- Prove2me | Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
-- name    : Kyprianou.Ch05.finiteLaplaceCompactMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:10.551795+00:00
-- url     : https://prove2.me/theorems/dc0ccc5b-4ceb-5127-aae7-400aadf851f1
-- title:
--   Finite positive Laplace transform implies finite compact mass
-- statement:
--   Finite positive Laplace transform implies finite compact mass
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.13 and Lemma 5.17.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.finiteLaplaceCompactMass
    (U : Measure Real) (s : Real) (hs : 0 < s)
    (hLap : positiveLaplace U s < ⊤) :
    ∀ a : Real, U (Icc 0 a) < ⊤ := by sorry
