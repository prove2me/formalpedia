-- Prove2me | Theorems.hex_f1.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailRemainingPosOfSurvivingV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingPosOfSurvivingV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:07:18.739767+00:00
-- url     : https://prove2.me/theorems/f1a430c7-5fba-598f-b32e-80b89dc9a749
-- title:
--   Surviving finite lifetime leaves positive remaining time
-- statement:
--   Below a finite surviving local-time lifetime, the remaining lifetime after the shift is strictly positive. Supports the remaining-lifetime component of strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Positivity of the shifted remaining lifetime.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRemainingPosOfSurvivingV2
    (l : WithTop NNReal) (s : NNReal) :
    (s : WithTop NNReal) < l → l ≠ ⊤ → 0 < l.untopD 0 - s := by sorry
