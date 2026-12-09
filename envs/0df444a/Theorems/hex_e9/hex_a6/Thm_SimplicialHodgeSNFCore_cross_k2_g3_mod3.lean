-- Prove2me | Theorems.hex_e9.hex_a6.Thm_SimplicialHodgeSNFCore_cross_k2_g3_mod3
-- name    : SimplicialHodgeSNFCore.cross_k2_g3_mod3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:08:33.6718+00:00
-- url     : https://prove2.me/theorems/e9a695ce-326b-5b97-ab64-5ba74fdb7a89
-- title:
--   Cross k2 g3 mod3: Cross-polytope k=2 exact gcd(3, 2*(r-3)) = gcd(3, r) for r >= 3
-- statement:
--   Cross-polytope k=2 exact gcd(3, 2*(r-3)) = gcd(3, r) for r >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.cross_k2_g3_mod3` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L126-L139

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.cross_k2_g3_mod3 (r : Nat) (hr : 3 <= r) :
    Nat.gcd 3 (2 * (r - 3)) = Nat.gcd 3 r := by sorry
