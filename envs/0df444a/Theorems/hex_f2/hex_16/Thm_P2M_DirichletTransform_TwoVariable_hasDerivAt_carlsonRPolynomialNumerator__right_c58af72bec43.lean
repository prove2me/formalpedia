-- Prove2me | Theorems.hex_f2.hex_16.Thm_P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__right_c58af72bec43
-- name    : P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__right_c58af72bec43
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:59.095511+00:00
-- url     : https://prove2.me/theorems/f2160c8e-471a-4544-ad14-8e9fe4876ad8
-- title:
--   P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  right c58af72bec43: P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  right c58af72bec
-- statement:
--   The P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  right c58af72bec43 construction uses the P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  right c58af72bec43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L73-L78
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L73-L78

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
set_option autoImplicit true
@[expose] public section
open Complex Polynomial Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__right_c58af72bec43 (n : ℕ) (p q x y : ℂ) :
    HasDerivAt (fun w => carlsonRPolynomialNumerator₂ (n + 1) p q x w)
      ((n + 1 : ℂ) * q * carlsonRPolynomialNumerator₂ n p (q + 1) x y) y := by sorry

alias «DirichletTransform».«TwoVariable».«hasDerivAt_carlsonRPolynomialNumerator₂_right» := P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__right_c58af72bec43
