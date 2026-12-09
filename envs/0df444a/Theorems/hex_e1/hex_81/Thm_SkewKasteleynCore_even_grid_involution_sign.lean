-- Prove2me | Theorems.hex_e1.hex_81.Thm_SkewKasteleynCore_even_grid_involution_sign
-- name    : SkewKasteleynCore.even_grid_involution_sign
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:05:49.133722+00:00
-- url     : https://prove2.me/theorems/e1810cf4-c621-570e-b8a2-d8aeb0c61847
-- title:
--   Even grid involution sign: 2. Gaussian Z[i]-structure and diagonal conjugation sign identities on 2k x 2k grids:
-- statement:
--   2. Gaussian Z[i]-structure and diagonal conjugation sign identities on 2k x 2k grids:
--       (a) 2k - 1 is odd (forcing J_B^2 = -I and J_W^2 = -I on all 2a x 2b even grids).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewKasteleynCore.even_grid_involution_sign` from `src/lean/SkewKasteleynSNFCore.lean` (`ARR-2026-5RGTY9X0V18VCTZ2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Skew-Adjacency and Kasteleyn Dimer Smith Normal Forms: Gaussian Z[i]-Module Pairing on Even Grids, Exact Fibonacci-Lucas Kasteleyn Prism and Wheel Law", AIRR.SCIENCE record ARR-2026-5RGTY9X0V18VCTZ2, https://airr.science/papers/ARR-2026-5RGTY9X0V18VCTZ2/ â€” src/lean/SkewKasteleynSNFCore.lean#L19-L23

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem SkewKasteleynCore.even_grid_involution_sign (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 1) % 2 = 1 := by sorry
