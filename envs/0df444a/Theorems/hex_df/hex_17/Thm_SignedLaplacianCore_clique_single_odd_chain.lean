-- Prove2me | Theorems.hex_df.hex_17.Thm_SignedLaplacianCore_clique_single_odd_chain
-- name    : SignedLaplacianCore.clique_single_odd_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:22:21.37816+00:00
-- url     : https://prove2.me/theorems/df17caf1-f50e-5786-b7be-63cf2b376e76
-- title:
--   Clique single odd chain: 5. Single negative edge (K_n, K_2^-): divisibility chains for odd and even n
-- statement:
--   5. Single negative edge (K_n, K_2^-): divisibility chains for odd and even n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.clique_single_odd_chain` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L43-L46

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_single_odd_chain (n : Nat) :
    n ∣ (4 * (n - 2) * n) := by sorry
