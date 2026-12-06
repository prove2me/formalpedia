-- Prove2me | Theorems.hex_f0.hex_a4.Thm_ssc_ham_stream_capacity
-- name    : ssc_ham_stream_capacity
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:39:02.923014+00:00
-- url     : https://prove2.me/theorems/f0a4d770-2888-5592-9179-7d6b1b8c7498
-- title:
--   Capacity of the directed sparsification family
-- statement:
--   For the computed parameters the represented family is downward closed, contains the empty member and has fewer than the allowed number of small edge sets.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1

import Definitions.hex_10.hex_97.Def_SscHamStream
open Ssc Ssc.HamCuts Ssc.HamStream

theorem ssc_ham_stream_capacity {n m : ℕ} (src dst : Fin m→Fin n) (root : Fin n) (G : Finset (Fin m)) :
    let F := family src dst G
    Downward F ∧ (∅:Finset (Fin m))∈F ∧
      (∀S : Finset (Fin m),S∈F ↔ BoundaryMinimum src dst root G S) ∧
      (small F (ell n)).card<(d n m)^(ell n) := by sorry
