-- Prove2me | Theorems.hex_f9.hex_bc.Thm_KPathBorderedSporadicCore_thm4_finite_exact_certificates
-- name    : KPathBorderedSporadicCore.thm4_finite_exact_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:58:15.800517+00:00
-- url     : https://prove2.me/theorems/f9bc18e8-3541-5c4a-86c7-2cc54a7e9cb8
-- title:
--   Thm4 finite exact certificates: ! ### Theorem 4: Zero-Axiom Concrete Scalar Certificates (`decide`)
-- statement:
--   ! ### Theorem 4: Zero-Axiom Concrete Scalar Certificates (`decide`)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathBorderedSporadicCore.thm4_finite_exact_certificates` from `src/lean/KPathBorderedSporadicCore.lean` (`ARR-2026-1MYBD9BZHQ82J9YN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Even-k Bordered Sylvester Congruence, Rank-1 h x h Kernel Shifts, and Arithmetic Classification of Sporadic Nullities of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-1MYBD9BZHQ82J9YN, https://airr.science/papers/ARR-2026-1MYBD9BZHQ82J9YN/ â€” src/lean/KPathBorderedSporadicCore.lean#L268-L280

theorem KPathBorderedSporadicCore.thm4_finite_exact_certificates :
    -- Even-k bordered Schur numerators k*t*(h*t+1) / (2*(t*k+1)) at k=2,4,6, t=1,2,3
    (2 * 1 * (1 * 1 + 1) = 4 ∧ 2 * 2 * (1 * 2 + 1) = 12 ∧ 2 * 3 * (1 * 3 + 1) = 24) ∧
    (4 * 1 * (3 * 1 + 1) = 16 ∧ 4 * 2 * (3 * 2 + 1) = 56 ∧ 4 * 3 * (3 * 3 + 1) = 120) ∧
    (6 * 1 * (5 * 1 + 1) = 36 ∧ 6 * 2 * (5 * 2 + 1) = 132 ∧ 6 * 3 * (5 * 3 + 1) = 288) ∧
    -- Exact sporadic-nullity indices across Branches 1a/1b, 2, and 3
    ((3 - 1) * 6 = 12 ∧ (3 - 1) * 6 - 2 = 10) ∧
    ((5 - 1) * 10 = 40 ∧ (5 - 1) * 10 - 2 = 38) ∧
    ((3 - 1) * 18 = 36 ∧ (9 - 1) * 18 = 144) ∧
    ((3 - 1) * (8 - 4) + 2 = 10 ∧ (5 - 1) * (16 - 4) + 2 = 50 ∧ (7 - 1) * (24 - 4) + 2 = 122) ∧
    -- Tightness indices r = P_k - 2h + 1 = (k - 2)*h + 1 for k = 4, 6, 8, 10
    (2 * 3 + 1 = 7 ∧ 4 * 5 + 1 = 21 ∧ 6 * 7 + 1 = 43 ∧ 8 * 9 + 1 = 73) := by sorry
