-- Prove2me | Theorems.hex_ec.hex_83.Thm_ExtremalPolynomialGeometry_cheb_pell
-- name    : ExtremalPolynomialGeometry.cheb_pell
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:58.043511+00:00
-- url     : https://prove2.me/theorems/ec8327f7-073f-5f0c-8e2c-bc62a8676f30
-- title:
--   Cheb pell (ARR-2026-5R5PWZ7K2Y8ATAFT)
-- statement:
--   Formalized theorem `ExtremalPolynomialGeometry.cheb_pell` from **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L875-L882

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.cheb_pell (x : Int) :
    ∀ a : Nat, chebT a x ^ 2 + (1 - x ^ 2) * chebU0 a x ^ 2 = 1 := by sorry
