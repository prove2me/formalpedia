-- Prove2me | Theorems.hex_fa.hex_6a.Thm_WeilConjectures_Etale_bijective_pullbackH_algebraicClosure
-- name    : WeilConjectures.Etale.bijective_pullbackH_algebraicClosure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:50.150271+00:00
-- url     : https://prove2.me/theorems/fa6acbb6-50a7-59b1-9561-591b1e46fdcf
-- title:
--   Étale cohomology does not change under extension from a separably closed field to its algebraic closure
-- statement:
--   Let $K$ be a separably closed field, $X$ a scheme over $K$, $A$ an abelian group and $q\in\mathbb N$. Pullback along $X_{\bar K}=X\times_K\bar K\to X$ ($\bar K$ an algebraic closure) is a bijection $H^q(X,A)\to H^q(X_{\bar K},A)$ on étale cohomology with constant coefficients $A$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ): a universal homeomorphism induces an equivalence of étale sites, p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.bijective_pullbackH_algebraicClosure (K : Type) [Field K]
    [IsSepClosed K] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of K)) (A : Ab.{1}) (q : ℕ) :
    Function.Bijective (pullbackH (pullback.fst c
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) A q) := by sorry
