-- Prove2me | Theorems.hex_e7.hex_e7.Thm_ActuarialValuation_cm1FinalSalaryPension_zero
-- name    : ActuarialValuation.cm1FinalSalaryPension_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:49:26.79042+00:00
-- url     : https://prove2.me/theorems/e7e7e83d-108a-4d1b-a137-184b40b4e412
-- title:
--   Salary scales and cumulative service: cm1FinalSalaryPension_zero
-- statement:
--   No service means no final-salary accrued pension. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_{\rm FS}(0)=0
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a4.hex_d4.Def_actuarial_cm1FinalSalaryPension

namespace ActuarialValuation

theorem cm1FinalSalaryPension_zero (salary : ℕ → ℝ) (accrual : ℝ) : cm1FinalSalaryPension salary 0 accrual = 0 := by sorry

end ActuarialValuation
