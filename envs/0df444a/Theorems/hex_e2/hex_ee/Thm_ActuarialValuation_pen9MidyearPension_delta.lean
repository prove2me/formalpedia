-- Prove2me | Theorems.hex_e2.hex_ee.Thm_ActuarialValuation_pen9MidyearPension_delta
-- name    : ActuarialValuation.pen9MidyearPension_delta
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:33:56.404363+00:00
-- url     : https://prove2.me/theorems/e2eeac28-3c42-4fa6-b08f-25f463313db5
-- title:
--   Salary scales, average pay and fractional service: pen9MidyearPension_delta
-- statement:
--   Within-year exits credit one half-year under the stated service convention. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_{n+1/2}-B_n=\alpha S/2
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_af.hex_f5.Def_actuarial_pen9FinalSalaryPension
import Definitions.hex_76.hex_c9.Def_actuarial_pen9MidyearPension

namespace ActuarialValuation

theorem pen9MidyearPension_delta (a s : ℝ) (n : ℕ) : pen9MidyearPension a s n - pen9FinalSalaryPension a s n = a*s/2 := by sorry

end ActuarialValuation
