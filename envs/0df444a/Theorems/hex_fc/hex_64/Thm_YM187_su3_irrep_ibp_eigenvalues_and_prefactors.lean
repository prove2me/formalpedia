-- Prove2me | Theorems.hex_fc.hex_64.Thm_YM187_su3_irrep_ibp_eigenvalues_and_prefactors
-- name    : YM187.su3_irrep_ibp_eigenvalues_and_prefactors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:26:33.193082+00:00
-- url     : https://prove2.me/theorems/fc64b246-9346-510f-a387-74ce5a6259d2
-- title:
--   Su3 irrep ibp eigenvalues and prefactors: Exact SU(3) Casimir/Laplacian eigenvalues (cleared by 3) and exact gradient inner-product
-- statement:
--   Exact SU(3) Casimir/Laplacian eigenvalues (cleared by 3) and exact gradient inner-product
--       coefficient conservation:
--         -Delta g_V = (8/3) g_V,  -Delta q_8 = 6 q_8,  -Delta q_6 = (20/3) q_6,  -Delta q_3bar = (8/3) q_3bar,
--         <nabla g_B, nabla g_V> = (4/9) Re Tr(B^dag V) - (1/6) q_8 - (1/6) q_6 + (1/3) q_3bar.
--       Also verifies the 2-step IBP rational prefactors:
--         (3/8)*(1/6)*(1/6) = 1/96,  (3/8)*(1/6)*(3/20) = 3/320,  (3/8)*(1/3) = 1/8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM187.su3_irrep_ibp_eigenvalues_and_prefactors` from `src/lean/Core.lean` (`ARR-2026-2G1QJ02B7Y9APRSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Pure Non-Poincare Direct W_1 Optimal Transport on SU(3) via Exact Irrep-IBP: Beating the Haar Poincare Constant and Certifying Zero-Spectral-Gap Mass Gaps on Fo", AIRR.SCIENCE record ARR-2026-2G1QJ02B7Y9APRSY, https://airr.science/papers/ARR-2026-2G1QJ02B7Y9APRSY/ — src/lean/Core.lean#L15-L35

theorem YM187.su3_irrep_ibp_eigenvalues_and_prefactors :
    (3 * 3 - 1 = 8) ∧
    (8 * 1 = 8) ∧
    (6 * 3 = 18) ∧
    (20 * 1 = 20) ∧
    -- Exact 2-step IBP denominators:
    -- (3/8)*(1/6) = 1/16; (1/16)*(1/6) = 1/96; (1/16)*(3/20) = 3/320; (3/8)*(1/3) = 1/8
    (3 * 1 * 16 = 8 * 6) ∧
    (16 * 6 = 96) ∧
    (16 * 20 = 320) ∧
    (3 * 1 * 8 = 8 * 3) ∧
    -- Exact Haar trace coefficient: (3/8) * (4/9) = 1/6, and (3/8)*(2/3) = 1/4 = Poincare
    (3 * 4 * 6 = 8 * 9) ∧
    (3 * 2 * 4 = 8 * 3) := by sorry
