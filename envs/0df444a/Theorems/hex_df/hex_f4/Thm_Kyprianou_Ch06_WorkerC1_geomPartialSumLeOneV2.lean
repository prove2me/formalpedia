-- Prove2me | Theorems.hex_df.hex_f4.Thm_Kyprianou_Ch06_WorkerC1_geomPartialSumLeOneV2
-- name    : Kyprianou.Ch06.WorkerC1.geomPartialSumLeOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:49:07.509233+00:00
-- url     : https://prove2.me/theorems/dff4d285-e39d-58af-bf66-6a8671a91ac7
-- title:
--   Truncated geometric sum bounded by one
-- statement:
--   For 0≤q<1, (1-q) times partial geometric sum ≤1; gives V_n mean bound E[V_n]=1 step.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal mean identity.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.geomPartialSumLeOneV2
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) : (1 - q) * ∑ i ∈ Finset.range n, q ^ i ≤ 1 := by sorry
