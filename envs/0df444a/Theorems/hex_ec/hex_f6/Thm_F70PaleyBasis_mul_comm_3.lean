-- Prove2me | Theorems.hex_ec.hex_f6.Thm_F70PaleyBasis_mul_comm_3
-- name    : F70PaleyBasis.mul_comm_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:29:30.343679+00:00
-- url     : https://prove2.me/theorems/ecf67d8d-cf1e-5bd5-9022-9203d1e6fa8b
-- title:
--   Mul comm 3: Helper for universal Int polynomial cancellation via elementary Int distributivity
-- statement:
--   Helper for universal Int polynomial cancellation via elementary Int distributivity
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F70PaleyBasis.mul_comm_3` from `src/lean/PaleyFourierBasisInversionCore.lean` (`ARR-2026-2CJ7TX3JG69BDSTV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean#L38-L39

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem F70PaleyBasis.mul_comm_3 (x y z : Int) : x * y * z = x * z * y := by sorry
