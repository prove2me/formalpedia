-- Prove2me | Theorems.hex_e8.hex_7e.Thm_Kyprianou_Ch05_densityInitialMassNegligible
-- name    : Kyprianou.Ch05.densityInitialMassNegligible
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:36.774536+00:00
-- url     : https://prove2.me/theorems/e87e6604-536f-4ee6-8f64-aa176c2ab531
-- title:
--   Fixed mass divided by divergent density normaliser tends to zero
-- statement:
--   Fixed mass divided by divergent density normaliser tends to zero
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.densityInitialMassNegligible
    (u : Real → Real) (K : Real)
    (h : Tendsto (fun x : Real => x*u x) atTop atTop) :
    Tendsto (fun x : Real => K/(x*u x)) atTop (nhds 0) := by sorry
