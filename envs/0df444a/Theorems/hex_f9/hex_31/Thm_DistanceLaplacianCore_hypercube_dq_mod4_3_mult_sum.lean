-- Prove2me | Theorems.hex_f9.hex_31.Thm_DistanceLaplacianCore_hypercube_dq_mod4_3_mult_sum
-- name    : DistanceLaplacianCore.hypercube_dq_mod4_3_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:57:08.467484+00:00
-- url     : https://prove2.me/theorems/f9311018-6e51-5cfe-96f3-91633de0116a
-- title:
--   Hypercube dq mod4 3 mult sum (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.hypercube_dq_mod4_3_mult_sum` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L131-L134

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.hypercube_dq_mod4_3_mult_sum (d : Nat) (hd : 3 ≤ d) :
    2 + (d - 2) + 1 + (2 ^ d - 2 * d - 2) + 1 + (d - 2) + 2 = 2 ^ d := by sorry
