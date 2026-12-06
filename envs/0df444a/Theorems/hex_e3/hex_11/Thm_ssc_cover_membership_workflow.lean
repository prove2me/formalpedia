-- Prove2me | Theorems.hex_e3.hex_11.Thm_ssc_cover_membership_workflow
-- name    : ssc_cover_membership_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:39.805404+00:00
-- url     : https://prove2.me/theorems/e311d7f4-c88f-5ae3-8d9c-35693d7f061c
-- title:
--   Canonical membership as a callable subroutine
-- statement:
--   Run the full canonical membership test, including every inclusion–exclusion summand, with one exponential factor in the union size and polynomial workspace.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1, Claim 4.4

import Definitions.hex_39.hex_db.Def_SscCanonicalRun
open Ssc Ssc.D1 Ssc.TapeTask Ssc.CanonicalTask Ssc.CoverQueryTask

theorem ssc_cover_membership_workflow (alu : BinaryMagnitude.Sound) :
    ∃d,∀ {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (B : ℕ),
      2≤B → n≤B → m≤B →
      Executes (test alu) d B (2^(covered sets S).card) (threeWords (context sets) (SetMask.write S) [])
        (threeWords (context sets) [CoverOracle.member sets S] []) := by sorry
