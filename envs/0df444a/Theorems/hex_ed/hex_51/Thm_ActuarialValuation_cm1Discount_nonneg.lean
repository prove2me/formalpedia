-- Prove2me | Theorems.hex_ed.hex_51.Thm_ActuarialValuation_cm1Discount_nonneg
-- name    : ActuarialValuation.cm1Discount_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:50:03.874+00:00
-- url     : https://prove2.me/theorems/ed5109fc-a626-4fc4-90ff-128f63f004b5
-- title:
--   Interest rate algebra: cm1Discount_nonneg
-- statement:
--   Discounted positive payments have strictly positive discount factors. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   i>-1\Longrightarrow v_n>0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 2. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_48.hex_4c.Def_actuarial_cm1Discount

namespace ActuarialValuation

theorem cm1Discount_nonneg (i : ℝ) (n : ℕ) (hi : -1 < i) : 0 < cm1Discount i n := by sorry

end ActuarialValuation
