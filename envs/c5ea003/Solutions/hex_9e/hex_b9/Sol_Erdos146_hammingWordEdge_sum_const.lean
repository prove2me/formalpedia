-- Prove2me | solution 1 for Erdos146.hammingWordEdge_sum_const
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-08-04T05:35:53.547097+00:00
-- url     : https://prove2.me/submissions/f7c9d9aa-7afc-4b19-8be6-521948f6ce6c

import Definitions.hex_6d.hex_17.Def_erdos146_core2
import Mathlib.InformationTheory.Hamming
import Theorems.hex_5d.hex_4f.Thm_Erdos146_hammingWordNeighbor_sum_const

open Erdos146
open Filter Finset SimpleGraph
open scoped Topology

theorem solution
    (dimension radius : ℕ) (weight : ℝ) :
    (∑ left : HammingWord dimension,
      ∑ right : HammingWord dimension,
        if hammingDist left right ≤ radius then weight else 0) =
      ((2 ^ dimension : ℕ) : ℝ) *
        ((∑ distance ∈ Finset.range (radius + 1),
          dimension.choose distance : ℕ) : ℝ) * weight := by
  classical
  simp_rw [hammingWordNeighbor_sum_const]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [HammingWord]
  ring
