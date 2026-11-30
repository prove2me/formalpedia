-- Prove2me | Theorems.hex_f1.hex_c9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_codimTwoVertex_ne_first
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.codimTwoVertex_ne_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:52.535318+00:00
-- url     : https://prove2.me/theorems/f1c90230-c14d-5d3d-a777-4340c7ceeca4
-- title:
--   Equivariant Prism Genericity Polynomials: codim Two Vertex ne first
-- statement:
--   The Equivariant Prism Genericity Polynomials construction uses the codim Two Vertex ne first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L194-L197
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L194-L197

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.codimTwoVertex_ne_first
    (hp : Nat.Prime p) (f : CodimTwoFace p) (i : Fin (p - 1)) :
    codimTwoVertex hp f i ≠ f.1 := by sorry
