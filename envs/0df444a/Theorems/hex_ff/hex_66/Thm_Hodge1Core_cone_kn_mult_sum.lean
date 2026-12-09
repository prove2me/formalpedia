-- Prove2me | Theorems.hex_ff.hex_66.Thm_Hodge1Core_cone_kn_mult_sum
-- name    : Hodge1Core.cone_kn_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:16:16.555197+00:00
-- url     : https://prove2.me/theorems/ff6693e1-610b-59a1-8b2b-539ba7f36c7d
-- title:
--   Cone kn mult sum: 5. Cone C(K_n), Path Fan C(P_n), and Filled Wheel C(C_n) multiplicity conservation
-- statement:
--   5. Cone C(K_n), Path Fan C(P_n), and Filled Wheel C(C_n) multiplicity conservation.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Hodge1Core.cone_kn_mult_sum` from `src/lean/Hodge1LaplacianSNFCore.lean` (`ARR-2026-1VRRAEAPB395RVFB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Hodge 1-Laplacian Smith Normal Forms: Combined Boundary-Coboundary Factorization, Cone Block-Decoupling, Suspension Quadratic Factorization, ", AIRR.SCIENCE record ARR-2026-1VRRAEAPB395RVFB, https://airr.science/papers/ARR-2026-1VRRAEAPB395RVFB/ â€” src/lean/Hodge1LaplacianSNFCore.lean#L121-L128

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem Hodge1Core.cone_kn_mult_sum (n : Nat) (hn : 3 ≤ n) :
    (n * (n - 1) / 2 - n + 1) + (2 * n - 1) = n + n * (n - 1) / 2 := by sorry
