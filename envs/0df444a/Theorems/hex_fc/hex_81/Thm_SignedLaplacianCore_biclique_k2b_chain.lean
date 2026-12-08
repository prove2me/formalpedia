-- Prove2me | Theorems.hex_fc.hex_81.Thm_SignedLaplacianCore_biclique_k2b_chain
-- name    : SignedLaplacianCore.biclique_k2b_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:34:02.543483+00:00
-- url     : https://prove2.me/theorems/fc812822-e07b-5a2c-bc92-9ea1a0cd99a7
-- title:
--   Biclique k2b chain (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.biclique_k2b_chain` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L73-L75

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.biclique_k2b_chain (b : Nat) :
    2 ∣ (2 * (b - 1)) := by sorry
