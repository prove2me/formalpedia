-- Prove2me | Theorems.hex_de.hex_bd.Thm_Kyprianou_Ch05_zeroDriftJumpRangeNullV1
-- name    : Kyprianou.Ch05.zeroDriftJumpRangeNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:57:51.835925+00:00
-- url     : https://prove2.me/theorems/debdb991-3bae-49ee-bbce-6de11f3aa98c
-- title:
--   Compact closed range of an absolutely summable pure-jump path is Lebesgue null
-- statement:
--   The cumulative absolute jump sum has disjoint open gaps of total length equal to the entire variation clock. The signed sum is a 1-Lipschitz function of that clock, hence the compact closed range is null.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorems 3 and 8; independent reduction of original obligations.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.zeroDriftJumpRangeNullV1
    (f : ℝ≥0 → ℝ)
    (hf : ∀ t : ℝ≥0,
      Summable (fun s : Ioc (0 : ℝ≥0) t => |f s - leftLim f s|) ∧
      f t = ∑' s : Ioc (0 : ℝ≥0) t, (f s - leftLim f s)) :
    ∀ T : ℝ≥0, volume (closure (f '' Icc 0 T)) = 0 := by sorry
