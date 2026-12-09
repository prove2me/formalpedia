-- Prove2me | Theorems.hex_e7.hex_e7.Thm_SimplicialHodgeSNFCore_cross_k0_factor
-- name    : SimplicialHodgeSNFCore.cross_k0_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:08:13.349048+00:00
-- url     : https://prove2.me/theorems/e7e73713-961d-5028-b376-ca15432a47a9
-- title:
--   Cross k0 factor: Cross-polytope k=0 block factor for c = 2*(r-1): c*(c+2) = 4*r*(r-1)
-- statement:
--   Cross-polytope k=0 block factor for c = 2*(r-1): c*(c+2) = 4*r*(r-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.cross_k0_factor` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L95-L103

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.cross_k0_factor (r : Nat) (hr : 1 <= r) :
    (2 * (r - 1)) * (2 * (r - 1) + 2) = 4 * r * (r - 1) := by sorry
