-- Prove2me | Theorems.hex_e7.hex_49.Thm_ssc_cover_oracle_membership
-- name    : ssc_cover_oracle_membership
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.684484+00:00
-- url     : https://prove2.me/theorems/e7493833-27cd-5cac-b148-50156c3f4a51
-- title:
--   The executable membership test for all canonical covers
-- statement:
--   For every set system and subfamily, the two counting tests return true exactly for the minimum-weight representative of its union, with the manuscript's cardinality and lexicographic priorities.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle

theorem ssc_cover_oracle_membership {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) :
    Ssc.CoverOracle.member sets S=true ↔ Ssc.canonical sets S := by sorry
