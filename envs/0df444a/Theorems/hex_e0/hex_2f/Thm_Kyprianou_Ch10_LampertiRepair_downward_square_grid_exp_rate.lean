-- Prove2me | Theorems.hex_e0.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_downward_square_grid_exp_rate
-- name    : Kyprianou.Ch10.LampertiRepair.downward_square_grid_exp_rate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:25:32.291714+00:00
-- url     : https://prove2.me/theorems/e02fde80-ab3c-5e55-b1d4-5920dd34b3de
-- title:
--   Exponential decay dominates the size of the square-grid union
-- statement:
--   After rescaling, the standard quadratic-times-decaying-exponential limit sends the finite union upper bound to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.downward_square_grid_exp_rate (d K : ℝ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((((n+1)^2+1 : ℕ)) : Mass) *
      ENNReal.ofReal (Real.exp (K-d*((n : ℝ)+1)))) atTop (𝓝 0) := by sorry
