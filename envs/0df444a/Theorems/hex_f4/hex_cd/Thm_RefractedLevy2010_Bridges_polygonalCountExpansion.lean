-- Prove2me | Theorems.hex_f4.hex_cd.Thm_RefractedLevy2010_Bridges_polygonalCountExpansion
-- name    : RefractedLevy2010.Bridges.polygonalCountExpansion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:38:14.232324+00:00
-- url     : https://prove2.me/theorems/f4cd56e1-d1be-5f88-8093-1e66245ec7a8
-- title:
--   Grid interpolation is the Donsker polygonal counting path
-- statement:
--   Grid interpolation is the Donsker polygonal counting path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Finset
open scoped BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.polygonalCountExpansion (N : ℝ → ℝ) (h0 : N 0=0) (n : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hun : u ≤ n) :
    let k := ⌊u⌋₊
    let v := u-(k:ℝ)
    (∑ j ∈ Finset.range n,
      (N ((j:ℝ)+1)-N j-1)*max 0 (min 1 (u-j))) =
    (1-v)*(N k-k)+v*(N ((k:ℝ)+1)-((k:ℝ)+1))  := by sorry
