-- Prove2me | Theorems.hex_e5.hex_17.Thm_ssc_ham_boundary_certificate
-- name    : ssc_ham_boundary_certificate
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:54.814156+00:00
-- url     : https://prove2.me/theorems/e51724a9-38a2-596b-b910-2b007ca8e81f
-- title:
--   Finite color certificates for minimum partial matchings
-- statement:
--   With a fixed active vertex, membership in the full boundary family is equivalent to validity and a single coloring of the active vertices witnessing minimality against every competitor with the same heads and tails.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_52.hex_20.Def_SscHamCompression

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_certificate {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G S : Finset (Fin m))
    (a : terminals src dst S) : BoundaryMinimum src dst root G S ↔
    Valid src dst G S ∧ ∃ c : terminals src dst S → terminals src dst S, boundaryTest src dst G S a c := by sorry
