-- Prove2me | Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
-- name    : Kyprianou.Ch06.Bridges.subordinatorToPublished
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:46:24.054563+00:00
-- url     : https://prove2.me/theorems/ea6acc39-a48d-5ec0-b4b9-49f16e1b284a
-- title:
--   subordinatorToPublished
-- statement:
--   Transfer monotone Chapter 6 paths to the published scalar subordinator interface used throughout Chapter 5.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.subordinatorToPublished
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (h : Kyprianou.Ch06.IsSubordinatorProcess P X) :
    Kyprianou.Ch03.IsSubordinator P (fun t w => if t = 0 then 0 else X t w) := by
  sorry
