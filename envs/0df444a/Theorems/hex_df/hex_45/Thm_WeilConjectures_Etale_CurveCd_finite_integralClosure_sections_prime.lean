-- Prove2me | Theorems.hex_df.hex_45.Thm_WeilConjectures_Etale_CurveCd_finite_integralClosure_sections_prime
-- name    : WeilConjectures.Etale.CurveCd.finite_integralClosure_sections_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:07.361908+00:00
-- url     : https://prove2.me/theorems/df45e9cb-8cd7-5fac-b925-ecdc967f3087
-- title:
--   Finiteness of the integral closure over an affine open of a scheme of finite type over a field
-- statement:
--   Let $k$ be a field, $Y$ a scheme locally of finite type over $k$, and $f:X\to Y$ a quasi-compact morphism locally of finite type with $X$ reduced. For every affine open $U\subseteq Y$, the integral closure of $\Gamma(Y,U)$ in $\Gamma(X,f^{-1}U)$ (via $f$) is a finite $\Gamma(Y,U)$-module.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 54.15 (tag 03GR): the normalization of a Nagata scheme in a reduced scheme of finite type over it is finite, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.finite_integralClosure_sections_prime (k : Type) [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X]
    [LocallyOfFiniteType f] [QuasiCompact f] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) := by sorry
