-- Prove2me | Theorems.hex_fc.hex_de.Thm_ssc_ham_connected_cover_tour
-- name    : ssc_ham_connected_cover_tour
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:59.463526+00:00
-- url     : https://prove2.me/theorems/fcdec5b3-5de5-5179-9ca8-ead15e0aa30d
-- title:
--   From a connected spanning cycle cover to a Hamiltonian tour
-- statement:
--   A connected indexed edge set with distinct heads, distinct tails and every vertex as a tail induces a single spanning permutation cycle and a Hamiltonian tour of its projected digraph.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 10

import Definitions.hex_18.hex_52.Def_SscArcLabels

open Ssc Ssc.HamCuts

theorem ssc_ham_connected_cover_tour {m n : ℕ} (src dst : Fin m → Fin (n+1)) (root : Fin (n+1)) (G S : Finset (Fin m))
    (valid : Valid src dst G S) (allTails : S.image src=Finset.univ)
    (connected : Connected root (arcRelation src dst S)) : Hamiltonian (graphOf src dst S) := by sorry
