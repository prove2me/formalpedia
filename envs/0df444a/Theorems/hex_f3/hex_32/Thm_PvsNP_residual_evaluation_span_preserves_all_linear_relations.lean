-- Prove2me | Theorems.hex_f3.hex_32.Thm_PvsNP_residual_evaluation_span_preserves_all_linear_relations
-- name    : PvsNP.residual_evaluation_span_preserves_all_linear_relations
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:01.314683+00:00
-- url     : https://prove2.me/theorems/f33228fb-f89c-5efb-9a82-8218c8b6e9cc
-- title:
--   A basis of simultaneous evaluation rows preserves every residual relation
-- statement:
--   For a finite family of functions, take the vector of their values on each input. A vector collection with the same linear span as all such evaluation rows imposes exactly the same linear-dependence tests on the family as the full set of inputs.
-- source:
--   Residual-basis extraction for reordering weighted digit programs.

import Mathlib

open scoped BigOperators

theorem PvsNP.residual_evaluation_span_preserves_all_linear_relations {K I X : Type} [Field K] [Fintype I] (residual : I → X → K)
    (basis : Set (I → K))
    (represents : Submodule.span K (Set.range fun x i => residual i x) = Submodule.span K basis)
    (coefficients : I → K) :
    (∀ x, (∑ i, coefficients i * residual i x) = 0) ↔
      ∀ row ∈ basis, (∑ i, coefficients i * row i) = 0 := by sorry
