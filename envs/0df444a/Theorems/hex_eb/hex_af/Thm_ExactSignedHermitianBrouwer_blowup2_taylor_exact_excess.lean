-- Prove2me | Theorems.hex_eb.hex_af.Thm_ExactSignedHermitianBrouwer_blowup2_taylor_exact_excess
-- name    : ExactSignedHermitianBrouwer.blowup2_taylor_exact_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:05:03.47811+00:00
-- url     : https://prove2.me/theorems/ebaf60dc-8d8b-56f4-9387-3e681cbc74ac
-- title:
--   Blowup2 taylor exact excess: Specialization to the optimal `2`-blowup `Gamma_q^(2)`:
-- statement:
--   Specialization to the optimal `2`-blowup `Gamma_q^(2)`:
--       `Delta(Gamma_q^(2); K_q) = (3/2) q (q - 1) (q^2 - q + 1) = 3 Delta(Gamma_q; k_q)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.blowup2_taylor_exact_excess` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L392-L406

theorem ExactSignedHermitianBrouwer.blowup2_taylor_exact_excess (q : Int) :
    let n_q := q * q * q + 1
    let r_q := q * q - q + 1
    let N := 2 * n_q
    let K := N - r_q
    2 * (K * (N - 1) + r_q * (2 * q * q + 1)) =
      N * (N - 1) + K * (K + 1) + 3 * q * (q - 1) * r_q := by sorry
