-- Prove2me | Theorems.hex_e3.hex_66.Thm_SquareMaximality_GramCauchyBinet_polynomial_gram_identity
-- name    : SquareMaximality.GramCauchyBinet.polynomial_gram_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:23.234177+00:00
-- url     : https://prove2.me/theorems/e36667e2-d88d-5919-8bc7-d5749b8ab0c8
-- title:
--   Gram Cauchy Binet: polynomial gram identity
-- statement:
--   The polynomial Gram identity underlying Cauchy--Binet.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L27-L36
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L27-L36

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]

theorem SquareMaximality.GramCauchyBinet.polynomial_gram_identity
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) :
    Matrix.det (1 + (Polynomial.X : R[X]) • (B * Bᵀ).map Polynomial.C) =
      Matrix.det (1 + (Polynomial.X : R[X]) • (Bᵀ * B).map Polynomial.C) := by sorry
