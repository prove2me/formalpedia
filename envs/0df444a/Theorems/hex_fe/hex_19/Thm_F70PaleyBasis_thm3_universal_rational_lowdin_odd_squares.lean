-- Prove2me | Theorems.hex_fe.hex_19.Thm_F70PaleyBasis_thm3_universal_rational_lowdin_odd_squares
-- name    : F70PaleyBasis.thm3_universal_rational_lowdin_odd_squares
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:30:26.306699+00:00
-- url     : https://prove2.me/theorems/fe192560-fcb4-53e7-bead-250bd7c86151
-- title:
--   Thm3 universal rational lowdin odd squares (ARR-2026-2CJ7TX3JG69BDSTV)
-- statement:
--   Formalized theorem `F70PaleyBasis.thm3_universal_rational_lowdin_odd_squares` from **Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order Paley Graphs** (`ARR-2026-2CJ7TX3JG69BDSTV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyFourierBasisInversionCore.lean` (`ARR-2026-2CJ7TX3JG69BDSTV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean#L142-L203

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem F70PaleyBasis.thm3_universal_rational_lowdin_odd_squares (r : Int) :
    let L : Int := r * r * (r + 1) * (r * r + 1)
    let ev_q : Int := r * (r + 1) * (r * r + 1)
    let ev_1 : Int := r * (r + 1) * (r * r + 1) + r * (r * r + 1) * (r * r - 1)
    let ev_q2 : Int := r * (r + 1) * (r * r + 1) + r * (r * r + 1) * (r * r - 1) - (r + 1) * (r * r * r * r - 1)
    (r * r) * (ev_q * ev_q) = L * L ∧
    1 * (ev_1 * ev_1) = L * L ∧
    (r * r * r * r) * (ev_q2 * ev_q2) = L * L := by sorry
