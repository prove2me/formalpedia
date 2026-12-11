-- Prove2me | Theorems.hex_ed.hex_cf.Thm_ExactSignedHermitianBrouwer_cross_deficit_nonneg
-- name    : ExactSignedHermitianBrouwer.cross_deficit_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:03:46.051308+00:00
-- url     : https://prove2.me/theorems/edcfe66f-9009-5175-8ae2-f5ca94dbe7c2
-- title:
--   Cross deficit nonneg: Non-negativity of the cross-block deficit `min(q, p) - 2 q p / D >= 0`
-- statement:
--   Non-negativity of the cross-block deficit `min(q, p) - 2 q p / D >= 0`
--       cleared of denominator `D > 0`, for all `0 <= 2 q <= D` and `0 <= 2 p <= D`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.cross_deficit_nonneg` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L72-L85

theorem ExactSignedHermitianBrouwer.cross_deficit_nonneg (D q p : Int)
    (hq0 : 0 <= q) (hq : 2 * q <= D) (hp0 : 0 <= p) (hp : 2 * p <= D) :
    2 * q * p <= D * min q p := by sorry
