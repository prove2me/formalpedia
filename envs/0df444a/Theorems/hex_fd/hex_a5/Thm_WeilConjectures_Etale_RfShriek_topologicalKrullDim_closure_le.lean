-- Prove2me | Theorems.hex_fd.hex_a5.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_closure_le
-- name    : WeilConjectures.Etale.RfShriek.topologicalKrullDim_closure_le
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:19.952984+00:00
-- url     : https://prove2.me/theorems/fda58dcf-bf45-5438-901d-a8cd61276770
-- title:
--   The closure of an open subscheme has no larger dimension
-- statement:
--   For an open immersion $j:U\to P$ with $P$ locally of finite type over a field $K$ (universe $0$), the closure of $j(U)$ has Krull dimension at most that of $U$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.topologicalKrullDim_closure_le {K : Type} [Field K] {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    topologicalKrullDim ↥(closure (Set.range j.base)) ≤ topologicalKrullDim U := by sorry
