-- Prove2me | Theorems.hex_f8.hex_53.Thm_ActuarialValuation_ruRuinAtHorizon_monotone
-- name    : ActuarialValuation.ruRuinAtHorizon_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:39:15.964465+00:00
-- url     : https://prove2.me/theorems/f8536de1-e9fe-4b17-aa5e-c6c328d6b081
-- title:
--   Ruin events and finite-horizon Lundberg bound: ruRuinAtHorizon_monotone
-- statement:
--   Once ruin has occurred, a longer time horizon retains that historical event.
--
--   Mathematical relation:
--
--   $$
--   ruRuinAtHorizon\_monotone
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 18 and 23, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://ocw.mit.edu/courses/18-440-probability-and-random-variables-spring-2014/resources/mit18_440s14_lecture35/. The proposed model is rooted in Promislow chapter 18 and 23. The target Lean identity is an original derivation, not a verbatim published result. Published source page 426 gives the thematic chapter context, rather than an exact statement of this new formal theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_04.hex_65.Def_actuarial_ruRuinAtHorizon

namespace ActuarialValuation

theorem ruRuinAtHorizon_monotone {m : ℕ} (u : ℝ) (G : ℕ → Fin m → ℝ) (N K : ℕ) (hNK : N≤K) (ω : Fin m) : ruRuinAtHorizon u G N ω → ruRuinAtHorizon u G K ω := by sorry

end ActuarialValuation
