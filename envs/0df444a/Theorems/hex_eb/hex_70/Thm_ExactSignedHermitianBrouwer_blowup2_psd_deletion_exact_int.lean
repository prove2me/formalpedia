-- Prove2me | Theorems.hex_eb.hex_70.Thm_ExactSignedHermitianBrouwer_blowup2_psd_deletion_exact_int
-- name    : ExactSignedHermitianBrouwer.blowup2_psd_deletion_exact_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:16.436711+00:00
-- url     : https://prove2.me/theorems/eb709573-81cf-51f9-b0e9-e7f480b0dbb2
-- title:
--   Blowup2 psd deletion exact int: Exact cleared-denominator identity for the Uniform-Diagonal PSD
-- statement:
--   Exact cleared-denominator identity for the Uniform-Diagonal PSD
--       Vertex-Deletion Lower Bound (Theorem 1.3(b)): for all `q, K', r : Int` with `N' = K' + r`,
--         `2 (K'(N' - 1) + q K' - r(q - 1)) - (N'(N' - 1) + K'(K' + 1))
--           = 2 K'(q - 1) - 2 r(q - 1) - r(r - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.blowup2_psd_deletion_exact_int` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L412-L432

theorem ExactSignedHermitianBrouwer.blowup2_psd_deletion_exact_int (q K' r : Int) :
    let N' := K' + r
    2 * (K' * (N' - 1) + q * K' - r * (q - 1)) - (N' * (N' - 1) + K' * (K' + 1)) =
      2 * K' * (q - 1) - 2 * r * (q - 1) - r * (r - 1) := by sorry
