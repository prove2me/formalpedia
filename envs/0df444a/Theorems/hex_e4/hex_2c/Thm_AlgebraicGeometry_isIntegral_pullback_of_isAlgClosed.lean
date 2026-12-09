-- Prove2me | Theorems.hex_e4.hex_2c.Thm_AlgebraicGeometry_isIntegral_pullback_of_isAlgClosed
-- name    : AlgebraicGeometry.isIntegral_pullback_of_isAlgClosed
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:40:15.671171+00:00
-- url     : https://prove2.me/theorems/e42c2b07-117b-5abe-9f9b-ff4aea03f2fe
-- title:
--   Over an algebraically closed field, the fibre product of two integral schemes, one locally of finite type, is integral
-- statement:
--   Let $k$ be an algebraically closed field. Let $X$ and $S$ be schemes over $k$, with structure morphisms $f\colon X\to\operatorname{Spec}k$ and $g\colon S\to\operatorname{Spec}k$, and assume that $X$ and $S$ are integral (their underlying spaces are irreducible, in particular nonempty, and their structure sheaves are reduced) and that $f$ is locally of finite type.
--
--   Then the fibre product $X\times_kS=X\times_{\operatorname{Spec}k}S$ is again an integral scheme.
--
--   This is the classical fact that over an algebraically closed field products of varieties are varieties: an integral scheme locally of finite type over $k=\bar k$ is geometrically integral, and a geometrically integral $k$-scheme stays integral after base change to any integral $k$-scheme. On affine charts it is the statement that $A\otimes_kC$ is an integral domain when $A$ is a finitely generated $k$-algebra that is a domain and $C$ is any $k$-algebra that is a domain. Only $X$ needs to be locally of finite type; $S$ is an arbitrary integral $k$-scheme, and no noetherian hypothesis is made. It is used, for example, to see that products $J\times_kJ$ of Jacobians and powers of curves are integral.
--
--   **Formalization Note**: $X$ and $S$ are `Scheme.{u}` with the same universe as $k$; $\operatorname{Spec}k$ is `Spec (CommRingCat.of k)`. Integrality is Mathlib's `AlgebraicGeometry.IsIntegral`, "locally of finite type" is `LocallyOfFiniteType f`, and $X\times_kS$ is the categorical pullback `pullback f g` in the category of schemes. The hypotheses are satisfiable and the conclusion is not vacuous: for example $X=S=\mathbb A^1_k$ (`Spec (CommRingCat.of (Polynomial k))` with the morphism induced by `Polynomial.C`), where the statement says that $\mathbb A^2_k$ is integral; with $S=\operatorname{Spec}K$ for a field extension $K/k$ it says that $X\times_kK$ is integral, i.e. that $X$ is geometrically integral over $k$.
-- source:
--   A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV (Seconde partie), Publ. Math. IHÉS 24 (1965), §4.5-4.6 (geometrically irreducible and geometrically integral schemes); The Stacks Project, Chapter Varieties, Section Geometrically integral schemes; R. Hartshorne, Algebraic Geometry, Springer GTM 52 (1977), Chapters I.3 and II.3 (products of varieties; geometrically irreducible schemes)

import Mathlib

set_option autoImplicit false

universe u

open CategoryTheory Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIntegral_pullback_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {X S : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (g : S ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [LocallyOfFiniteType f] [IsIntegral S] :
    IsIntegral (pullback f g) := by
  sorry
