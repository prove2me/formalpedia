-- Prove2me | Theorems.hex_e6.hex_ab.Thm_DistanceLaplacianCore_chebU_mod_step
-- name    : DistanceLaplacianCore.chebU_mod_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:56:44.585471+00:00
-- url     : https://prove2.me/theorems/e6aba9e9-54d0-530a-b8a4-1e1d207026c5
-- title:
--   Cheb U mod step (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.chebU_mod_step` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L175-L178

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.chebU_mod_step (a : Nat) (k : Nat) :
    chebU a (k + 2) + chebU a k = (a : Int) * chebU a (k + 1) := by sorry
