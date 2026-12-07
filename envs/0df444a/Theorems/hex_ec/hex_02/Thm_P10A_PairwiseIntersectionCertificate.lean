-- Prove2me | Theorems.hex_ec.hex_02.Thm_P10A_PairwiseIntersectionCertificate
-- name    : P10A_PairwiseIntersectionCertificate
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:07:52.759903+00:00
-- url     : https://prove2.me/theorems/ec029072-5962-567e-b5fd-2e227d54e3c1
-- title:
--   Weighted pairwise intersections give an exact zero-error certificate
-- statement:
--   On any finite set of inputs, let a rational weighted sum of Boolean features approximate a Boolean target. Its squared error equals a score computed from feature-feature intersections, feature-target intersections, and the target count. The score is zero exactly when the weighted sum agrees pointwise with the target. The features may overlap and their coefficients may be negative. This is the algebraic certificate subresult only; it does not claim an FBDD algorithm or complexity bound.
-- source:
--   Scoped algebraic certificate component of the P10-A weighted-subcube analysis.

import Definitions.hex_b4.hex_29.Def_P10A_PairwiseIntersectionModel

theorem P10A_PairwiseIntersectionCertificate {ι α : Type*} [DecidableEq α] (I : Finset ι) (S : Finset α) (a : ι → ℚ) (C : ι → α → Bool) (F : α → Bool) : P10AExpansion.score I S a C F = (∑ x ∈ S, (P10AExpansion.approx I a C x - P10AExpansion.indicator (F x)) ^ 2) ∧ (P10AExpansion.score I S a C F = 0 ↔ ∀ x ∈ S, P10AExpansion.approx I a C x = P10AExpansion.indicator (F x)) := by sorry
