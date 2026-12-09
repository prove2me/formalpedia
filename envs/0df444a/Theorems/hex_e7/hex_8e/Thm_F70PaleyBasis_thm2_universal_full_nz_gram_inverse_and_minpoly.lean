-- Prove2me | Theorems.hex_e7.hex_8e.Thm_F70PaleyBasis_thm2_universal_full_nz_gram_inverse_and_minpoly
-- name    : F70PaleyBasis.thm2_universal_full_nz_gram_inverse_and_minpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:29:50.322227+00:00
-- url     : https://prove2.me/theorems/e78ee7a7-3c4b-5747-99b2-a0e169dcd806
-- title:
--   Thm2 universal full nz gram inverse and minpoly (ARR-2026-2CJ7TX3JG69BDSTV)
-- statement:
--   Formalized theorem `F70PaleyBasis.thm2_universal_full_nz_gram_inverse_and_minpoly` from **Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order Paley Graphs** (`ARR-2026-2CJ7TX3JG69BDSTV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyFourierBasisInversionCore.lean` (`ARR-2026-2CJ7TX3JG69BDSTV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean#L105-L140

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem F70PaleyBasis.thm2_universal_full_nz_gram_inverse_and_minpoly (q : Int) :
    let m : Int := q * q - 1
    let G : BM := ⟨q, -1, 1⟩
    let Ginv : BM := ⟨q, q, -1⟩
    bmMul q m G Ginv = bmI (q * q) ∧
    bmMul q m (bmMul q m (bmSub G (bmI 1)) (bmSub G (bmI q))) (bmSub G (bmI (q * q))) = ⟨0, 0, 0⟩ := by sorry
