-- Prove2me | Theorems.hex_e8.hex_b5.Thm_SignedLaplacianCore_prism_odd_mult
-- name    : SignedLaplacianCore.prism_odd_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:45:41.320469+00:00
-- url     : https://prove2.me/theorems/e8b5b8c0-f56f-5fe4-9a93-baff668c9fc1
-- title:
--   Prism odd mult: 13. Twisted signed prism P_n^pm multiplicity balances across all 3 residue classes mod 4
-- statement:
--   13. Twisted signed prism P_n^pm multiplicity balances across all 3 residue classes mod 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.prism_odd_mult` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L122-L125

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.prism_odd_mult (r : Nat) :
    4 * r + 1 + 1 = 2 * (2 * r + 1) := by sorry
