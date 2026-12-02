-- Prove2me | Theorems.hex_ee.hex_c4.Thm_SquareMaximality_GramCauchyBinet_det_principal_gram_eq_sq_maximalMinor
-- name    : SquareMaximality.GramCauchyBinet.det_principal_gram_eq_sq_maximalMinor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:23.240522+00:00
-- url     : https://prove2.me/theorems/eec44f15-6119-5f6f-bbdc-fab4cbd0c997
-- title:
--   Gram Cauchy Binet: det principal gram eq sq maximal Minor
-- statement:
--   The Gram Cauchy Binet construction uses the det principal gram eq sq maximal Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L97-L107
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L97-L107

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]

theorem SquareMaximality.GramCauchyBinet.det_principal_gram_eq_sq_maximalMinor
    [Fintype I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) (s : Finset E)
    (hs : s.card = Fintype.card I) :
    Matrix.det ((Bᵀ * B).submatrix
      (Subtype.val : s → E) (Subtype.val : s → E)) =
      maximalMinor B s ^ 2 := by sorry
