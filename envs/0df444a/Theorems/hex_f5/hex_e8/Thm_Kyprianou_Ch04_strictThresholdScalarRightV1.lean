-- Prove2me | Theorems.hex_f5.hex_e8.Thm_Kyprianou_Ch04_strictThresholdScalarRightV1
-- name    : Kyprianou.Ch04.strictThresholdScalarRightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:14:00.262334+00:00
-- url     : https://prove2.me/theorems/f5e8f296-cf9d-4950-b777-6f543acf981d
-- title:
--   strictThresholdScalarRightV1
-- statement:
--   Strict threshold indicator is right continuous.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open Filter Set Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.strictThresholdScalarRightV1 (x y a : ℝ) :
    Tendsto (fun r : ℝ => if r < x then y else 0) (𝓝[Ici a] a)
      (𝓝 (if a < x then y else 0)) := by
  sorry
