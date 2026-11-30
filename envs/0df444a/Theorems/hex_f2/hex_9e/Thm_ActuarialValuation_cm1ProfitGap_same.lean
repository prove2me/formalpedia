-- Prove2me | Theorems.hex_f2.hex_9e.Thm_ActuarialValuation_cm1ProfitGap_same
-- name    : ActuarialValuation.cm1ProfitGap_same
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:58:21.420175+00:00
-- url     : https://prove2.me/theorems/f29e1343-a048-46de-85ce-cf559ab23edb
-- title:
--   Bond pricing and immunisation: cm1ProfitGap_same
-- statement:
--   Identical asset and liability cashflow streams match on every yield. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V_c(i)-V_c(i)=0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 4. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_cf.hex_8b.Def_actuarial_cm1ProfitGap

namespace ActuarialValuation

theorem cm1ProfitGap_same (c : ℕ → ℝ) (n : ℕ) (i : ℝ) : cm1ProfitGap c c n i = 0 := by sorry

end ActuarialValuation
