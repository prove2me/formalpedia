-- Prove2me | Theorems.hex_fc.hex_f2.Thm_ssc_ham_boundary_representative
-- name    : ssc_ham_boundary_representative
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:42.355702+00:00
-- url     : https://prove2.me/theorems/fcf2cf56-ee37-528c-984b-47867b50a783
-- title:
--   Minimum representative for every connected extension
-- statement:
--   For each valid partial matching and boundary making its union connected, a minimum representative has the same tail and head sets, remains connected to that boundary, and has no greater weight.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_representative {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G S : Finset (Fin m))
    (R : EdgeRelation (Fin n)) (valid : Valid src dst G S)
    (connected : Connected root (joined (arcRelation src dst S) R)) :
    ∃ T : Finset (Fin m), BoundaryMinimum src dst root G T ∧ T.image src=S.image src ∧
      T.image dst=S.image dst ∧ Connected root (joined (arcRelation src dst T) R) ∧
      T.sum indexWeight ≤ S.sum indexWeight := by sorry
