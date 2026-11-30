-- Prove2me | Theorems.hex_ed.hex_1a.Thm_ActuarialValuation_gmObservedRate_reconstruct
-- name    : ActuarialValuation.gmObservedRate_reconstruct
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:03:11.671211+00:00
-- url     : https://prove2.me/theorems/ed1a82f9-17ad-49b1-869a-31d0ac7a551e
-- title:
--   Positive claim rates, log links and exposure offsets: gmObservedRate_reconstruct
-- statement:
--   Exposure-adjusted observed frequency recovers the raw claims. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \mu=E e^\eta,\quad \log \mu=\log E+\eta
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 373. J. A. Nelder and R. W. M. Wedderburn (1972), Generalized Linear Models, JRSS A 135:370–384, https://doi.org/10.2307/2344614; actuarial practice in casualty generalized linear models https://www.casact.org/sites/default/files/2021-03/05-Goldburd-Khare-Tevet.pdf. Parent topic: Positive insurance exposure offsets, Poisson log-link likelihood and score, Fisher information, deviance and multiplicative premium relativities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/2344614

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ce.hex_d0.Def_actuarial_gmObservedRate

namespace ActuarialValuation

theorem gmObservedRate_reconstruct (claims exposure : ℝ) (hE : exposure≠0) : gmObservedRate claims exposure*exposure=claims := by sorry

end ActuarialValuation
