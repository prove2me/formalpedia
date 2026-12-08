-- Prove2me | Theorems.hex_dd.hex_41.Thm_SignedLaplacianCore_clique_core_det_even
-- name    : SignedLaplacianCore.clique_core_det_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:27:58.978592+00:00
-- url     : https://prove2.me/theorems/dd4152f8-ee99-5879-a301-12552f9053a3
-- title:
--   Clique core det even: 6. Clique-frustrated determinant parity: 2 divides 2 * m * (m - 1) * n * (n - 2)
-- statement:
--   6. Clique-frustrated determinant parity: 2 divides 2 * m * (m - 1) * n * (n - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.clique_core_det_even` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L56-L60

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_core_det_even (n m : Nat) :
    2 ∣ (2 * m * (m - 1) * n * (n - 2)) := by sorry
