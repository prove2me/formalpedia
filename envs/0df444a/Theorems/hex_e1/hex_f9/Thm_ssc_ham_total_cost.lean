-- Prove2me | Theorems.hex_e1.hex_f9.Thm_ssc_ham_total_cost
-- name    : ssc_ham_total_cost
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:46:19.865677+00:00
-- url     : https://prove2.me/theorems/e1f9513f-c816-583d-b7da-951e830394fb
-- title:
--   Total transition charge in the vertex count
-- statement:
--   Bound the sparsification, both searches, contraction calls and input polynomial by the single claimed exponential.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 1.2

import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_f6.hex_3c.Def_SscHamGrowth
import Definitions.hex_bd.hex_1d.Def_SscTourGeometry
open Ssc Ssc.HamOriginal Ssc.HamWindow Ssc.CoverGrowth

theorem ssc_ham_total_cost {n : ℕ} (E : Arcs (n+1)) (c p : ℕ) (hn : 2≤n+1) (big : 4096≤H (n+1)) :
    ((((encodeDigraph E).length+2:ℕ):ℝ)^p)*(totalCost E c:ℝ)≤
      (2:ℝ)^(((400+2048*c+64*p:ℕ):ℝ)*hamExponent (n+1)) := by sorry
