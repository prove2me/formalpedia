-- Prove2me | Theorems.hex_e5.hex_7b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_deviationPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_deviationPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:52.579837+00:00
-- url     : https://prove2.me/theorems/e57b8097-8e01-5ad6-9726-601a7a077f81
-- title:
--   Equivariant Prism Genericity Polynomials: eval deviation Polynomial
-- statement:
--   The Equivariant Prism Genericity Polynomials construction uses the eval deviation Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L112-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L112-L119

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
set_option autoImplicit true
open NRR
open scoped BigOperators
open MvPolynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
open EquivariantPrismVertexParameters
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_deviationPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L)
    (y : Fin p → PolynomialRing hp N L) (r : Fin (p - 1)) :
    MvPolynomial.eval a (deviationPolynomial hp y r) =
      AffinePositiveRayBoundary.VertexMap.deviation hp
        (fun j => MvPolynomial.eval a (y j)) r := by sorry
