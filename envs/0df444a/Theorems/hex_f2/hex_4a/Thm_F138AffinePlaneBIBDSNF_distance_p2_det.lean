-- Prove2me | Theorems.hex_f2.hex_4a.Thm_F138AffinePlaneBIBDSNF_distance_p2_det
-- name    : F138AffinePlaneBIBDSNF.distance_p2_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:27:56.559717+00:00
-- url     : https://prove2.me/theorems/f24a0aba-c677-5b47-ac81-b6759a7098d9
-- title:
--   Distance p2 det: 11. Exact 2x2 Perron quotient P_2(q) determinant = -(q+1)*(5q^3 - 16q^2 + 20q - 8)
-- statement:
--   11. Exact 2x2 Perron quotient P_2(q) determinant = -(q+1)*(5q^3 - 16q^2 + 20q - 8).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F138AffinePlaneBIBDSNF.distance_p2_det` from `src/lean/AffinePlaneBIBDSNFCore.lean` (`ARR-2026-70DP5EWSMA89KT1Y`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Levi Laplacians and Diameter-4 Distance Matrices of Affine Planes and Asymmetric 2-Designs", AIRR.SCIENCE record ARR-2026-70DP5EWSMA89KT1Y, https://airr.science/papers/ARR-2026-70DP5EWSMA89KT1Y/ — src/lean/AffinePlaneBIBDSNFCore.lean#L73-L136

theorem F138AffinePlaneBIBDSNF.distance_p2_det (q : Int) :
    (2 * (q * q) - 2) * (2 * (q * q) + 4 * q - 4)
      - (3 * (q * q) + q - 2) * (3 * (q * q) - 2 * q)
    = -(q + 1) * (5 * (q * q * q) - 16 * (q * q) + 20 * q - 8) := by sorry
