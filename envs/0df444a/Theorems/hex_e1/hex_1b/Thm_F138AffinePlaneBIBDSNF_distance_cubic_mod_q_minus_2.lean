-- Prove2me | Theorems.hex_e1.hex_1b.Thm_F138AffinePlaneBIBDSNF_distance_cubic_mod_q_minus_2
-- name    : F138AffinePlaneBIBDSNF.distance_cubic_mod_q_minus_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:28:02.935042+00:00
-- url     : https://prove2.me/theorems/e11b4968-06a3-5c92-ae2f-b150b619c738
-- title:
--   Distance cubic mod q minus 2: 12. Evaluate cubic factor 5q^3 - 16q^2 + 20q - 8 at q=2 giving 8, proving gcd(q-2, cubic) | 8
-- statement:
--   12. Evaluate cubic factor 5q^3 - 16q^2 + 20q - 8 at q=2 giving 8, proving gcd(q-2, cubic) | 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_cubic_mod_q_minus_2` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L138-L140

theorem F138AffinePlaneBIBDSNF.distance_cubic_mod_q_minus_2 :
    5 * (2 : Int) ^ 3 - 16 * 2 ^ 2 + 20 * 2 - 8 = 8 := by sorry
