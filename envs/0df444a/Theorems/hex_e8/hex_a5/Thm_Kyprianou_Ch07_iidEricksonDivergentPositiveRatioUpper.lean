-- Prove2me | Theorems.hex_e8.hex_a5.Thm_Kyprianou_Ch07_iidEricksonDivergentPositiveRatioUpper
-- name    : Kyprianou.Ch07.iidEricksonDivergentPositiveRatioUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:18:32.373216+00:00
-- url     : https://prove2.me/theorems/e8a5008b-9fb2-560b-9e24-009609da7c29
-- title:
--   Erickson divergent positive-mark test implies infinite upper normalised limit
-- statement:
--   A divergent positive-jump mark-ratio integral forces arbitrarily large positive normalised partial sums at arbitrarily late indices almost surely.
-- source:
--   Erickson (1973), The strong law of large numbers when the mean is undefined, Theorem 2 and Corollary 1.

import Mathlib
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.iidEricksonDivergentPositiveRatioUpper : IIDMarkEricksonUpperCriterion := by
  sorry
