-- Prove2me | Theorems.hex_f8.hex_73.Thm_DirichletTransform_carlsonRPolynomialNumerator_transform
-- name    : DirichletTransform.carlsonRPolynomialNumerator_transform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:50:13.278824+00:00
-- url     : https://prove2.me/theorems/f8738cee-eab1-5254-8836-84639821ca3f
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator transform
-- statement:
--   Division-free form of Carlson's multivariate linear transformation 6.5-3.
--
--   Using the Pochhammer numerator avoids hypotheses excluding exceptional parameters.  Carlson's
--   usual identity follows after division by the relevant total-parameter Pochhammer symbols.
--
--   Induction on the degree shows that the difference has zero derivative in every node except
--   the distinguished one.  At a constant node vector, Pochhammer reflection makes it zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L170-L228
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L170-L228

module
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRPolynomialNumerator_transform (n : ℕ) (i : ι) (b z : ι → ℂ) :
    carlsonRPolynomialNumerator n b z =
      (-1 : ℂ) ^ n * carlsonRPolynomialNumerator n
        (carlsonRTransformParameters n i b) (carlsonRTransformVariables i z) := by sorry
