-- Prove2me | Theorems.hex_e9.hex_2f.Thm_syracuse_anchored_double_adjacent_swaps_nondivisible_at_period_190537
-- name    : syracuse_anchored_double_adjacent_swaps_nondivisible_at_period_190537
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:53:30.157289+00:00
-- url     : https://prove2.me/theorems/e92fdaa0-a50e-577c-b509-a8e6a2575987
-- title:
--   Affine nondivisibility after two anchored adjacent swaps at Syracuse period 190537
-- statement:
--   At period $190537$ and total valuation $301994$, swap the first two letters of the lower mechanical word and any other pair of consecutive interior letters disjoint from the first pair. After any cyclic rotation, the corresponding affine constant is not divisible by $2^{301994}-3^{190537}$.
-- source:
--   Further restriction at the first remaining Farey pair following https://prove2.me/theorems/e78b9167-0664-5bc2-80cb-c4c3fa271702.

import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

theorem syracuse_anchored_double_adjacent_swaps_nondivisible_at_period_190537 (i r : ℕ) (hiLo : 2 ≤ i) (hiHi : i < 190536) :
    let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
    let w := [2,1] ++ (List.range' 2 (i-2)).map e ++ [e (i+1), e i] ++
      (List.range' (i+2) (190537-(i+2))).map e
    ¬ (2^(301994 : ℕ)-3^(190537 : ℕ)) ∣ syracuseAffineConstant (w.rotate r) := by sorry
