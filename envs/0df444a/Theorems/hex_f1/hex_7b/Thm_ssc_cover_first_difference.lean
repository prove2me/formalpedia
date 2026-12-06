-- Prove2me | Theorems.hex_f1.hex_7b.Thm_ssc_cover_first_difference
-- name    : ssc_cover_first_difference
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.97819+00:00
-- url     : https://prove2.me/theorems/f17b1264-0cc1-576d-b6db-cf4740240008
-- title:
--   The query at a fixed first differing index
-- statement:
--   The completion query on the uncovered elements accepts precisely when a competitor of the chosen size and union can select index i and agree on all earlier index decisions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle

theorem ssc_cover_first_difference {n m : ℕ} (sets : Fin m→Finset (Fin n)) (X : Finset (Fin n))
    (S : Finset (Fin m)) (within : Ssc.covered sets S⊆X) (i : Fin m) :
    Ssc.CoverOracle.prefixTest sets X S i=true ↔ ∃ T, Ssc.covered sets T=X ∧ T.card=S.card ∧ Ssc.CoverOracle.earlierAt S T i := by sorry
