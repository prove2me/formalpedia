-- Prove2me | Theorems.hex_eb.hex_72.Thm_ActuarialValuation_cm1SalaryProjection_mono
-- name    : ActuarialValuation.cm1SalaryProjection_mono
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:47:55.663857+00:00
-- url     : https://prove2.me/theorems/eb72a080-c0ca-4609-b4ee-a3f29f52b2aa
-- title:
--   Salary scales and cumulative service: cm1SalaryProjection_mono
-- statement:
--   Nonnegative salary escalation cannot reduce a nonnegative projected salary. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   g\ge0\Rightarrow S_{t+1}\ge S_t
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_78.hex_27.Def_actuarial_cm1SalaryProjection

namespace ActuarialValuation

theorem cm1SalaryProjection_mono (base growth : ℝ) (t : ℕ) (hb : 0 ≤ base) (hg : 0 ≤ growth) : cm1SalaryProjection base growth t ≤ cm1SalaryProjection base growth (t+1) := by sorry

end ActuarialValuation
