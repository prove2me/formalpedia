-- Prove2me | Theorems.hex_e4.hex_f4.Thm_Kyprianou_Ch09_B1_sourceRussianPathKernelRestartV1
-- name    : Kyprianou.Ch09.B1.sourceRussianPathKernelRestartV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:29.934714+00:00
-- url     : https://prove2.me/theorems/e4f48fe2-4daa-54e6-bd7b-92532ee8c2bc
-- title:
--   Pathwise restart of the reflected Russian state
-- statement:
--   Split the running maximum at the observation time into the stopped maximum and the translated maximum of the residual path.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
set_option autoImplicit false
open Set
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Exact source running-maximum restart from the current drawdown.
The two closed intervals overlap at the restart point, which causes no
change in the supremum. -/

theorem Kyprianou.Ch09.B1.sourceRussianPathKernelRestartV1 (f : ℝ≥0 → ℝ) (x : ℝ) (s t : ℝ≥0)
    (hB : ∀ b : ℝ≥0, BddAbove (f '' Icc 0 b)) :
    max x (pathSupAt (fun u (_ : Unit) => f u) (↑(s+t) : WithTop ℝ≥0) ()) =
      f s + max
        (max x (pathSupAt (fun u (_ : Unit) => f u) (↑s : WithTop ℝ≥0) ()) - f s)
        (pathSupAt (fun u (_ : Unit) => f (s+u) - f s) (↑t : WithTop ℝ≥0) ()) := by sorry
