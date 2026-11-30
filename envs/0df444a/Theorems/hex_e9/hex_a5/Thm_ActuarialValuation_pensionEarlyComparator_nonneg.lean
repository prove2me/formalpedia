-- Prove2me | Theorems.hex_e9.hex_a5.Thm_ActuarialValuation_pensionEarlyComparator_nonneg
-- name    : ActuarialValuation.pensionEarlyComparator_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T19:22:36.627048+00:00
-- url     : https://prove2.me/theorems/e9a55179-f9fa-4f5c-a1b5-22d624a99bad
-- title:
--   pensionEarlyComparator nonneg
-- statement:
--   Original derived theorem for UK DB pension valuation. Nonnegative disjoint death and surviving deferred-annuity route values yield a nonnegative comparator. In the published mission the exact Lean binders and all positivity conditions determine the actuarial model. This proposition is a new derived finite or real-algebraic statement and is not asserted to be a numbered theorem in a pension statute.
--
--   Mathematical relation:
--
--   $$
--   D_E\ge0
--   $$
-- source:
--   Original derived result. Per-tranche early retirement and late postponement value routes, early and late factor derivation, pure versus total LRF. UK DB Retirement Factors Mathematical Framework, controlled version 5.3.0 (13 July 2026), Chapters 8-11 and 18, early/late route equations; Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 9, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/contents/9EAA5D04EA64E67BC84F7555AC82B4D1. Specific Lean statement is a new formal derivation, not a verbatim source theorem. Supporting exact source-page context: UK_DB_Retirement_Factors_Mathematical_Framework_v5_3_0.pdf, Chapters 9-11 including printed page 68, cashflow reconciliation.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_1f.hex_1d.Def_actuarial_pensionEarlyComparator

namespace ActuarialValuation

theorem pensionEarlyComparator_nonneg (D p v A : ℝ)
  (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hA : 0 ≤ A) :
  0 ≤ pensionEarlyComparator D p v A := by sorry

end ActuarialValuation
