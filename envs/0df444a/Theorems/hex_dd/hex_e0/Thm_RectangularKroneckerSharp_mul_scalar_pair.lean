-- Prove2me | Theorems.hex_dd.hex_e0.Thm_RectangularKroneckerSharp_mul_scalar_pair
-- name    : RectangularKroneckerSharp.mul_scalar_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:54:45.483308+00:00
-- url     : https://prove2.me/theorems/dde0c59e-1380-513b-9cdc-3c581ade6b95
-- title:
--   Mul scalar pair (ARR-2026-33WGXHVSNW9TRRGK)
-- statement:
--   Formalized theorem `RectangularKroneckerSharp.mul_scalar_pair` from **Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exact m = 3 Two-Class Decomposition, and Complete Zero-Holes Resolution for m = 4** (`ARR-2026-33WGXHVSNW9TRRGK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L57-L59

theorem RectangularKroneckerSharp.mul_scalar_pair (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by sorry
