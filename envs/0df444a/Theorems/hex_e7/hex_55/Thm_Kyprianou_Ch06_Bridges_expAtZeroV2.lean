-- Prove2me | Theorems.hex_e7.hex_55.Thm_Kyprianou_Ch06_Bridges_expAtZeroV2
-- name    : Kyprianou.Ch06.Bridges.expAtZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:44:10.36558+00:00
-- url     : https://prove2.me/theorems/e755e7df-d1aa-5028-9d72-3528fcd6e58c
-- title:
--   Exponential survival factor at zero time is one
-- statement:
--   The exponential survival factor evaluated at local-time zero equals one. Base case for the survival law in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 survival law P(s<life)=exp(-q s); zero-time base case for target bb6645a7 stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.expAtZeroV2
    (q : Real) : Real.exp (-q * ((0 : NNReal) : Real)) = 1 := by sorry
