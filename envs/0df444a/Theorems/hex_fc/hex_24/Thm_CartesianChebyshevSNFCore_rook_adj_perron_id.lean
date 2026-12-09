-- Prove2me | Theorems.hex_fc.hex_24.Thm_CartesianChebyshevSNFCore_rook_adj_perron_id
-- name    : CartesianChebyshevSNFCore.rook_adj_perron_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:32:59.097956+00:00
-- url     : https://prove2.me/theorems/fc24263b-9c3d-5756-8489-0a6643bb1cfc
-- title:
--   Rook adj perron id: Rook's graph A(K_a [] K_b) eigenvalue identity on 1_a:
-- statement:
--   Rook's graph A(K_a [] K_b) eigenvalue identity on 1_a:
--       -2*(b-2) + a*(a+b-4) = (a-2)*(a+b-2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.rook_adj_perron_id` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L173-L178

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.rook_adj_perron_id (a b : Int) :
    (-2) * (b - 2) + a * (a + b - 4) = (a - 2) * (a + b - 2) := by sorry
