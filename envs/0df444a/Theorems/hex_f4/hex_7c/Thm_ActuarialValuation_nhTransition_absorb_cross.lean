-- Prove2me | Theorems.hex_f4.hex_7c.Thm_ActuarialValuation_nhTransition_absorb_cross
-- name    : ActuarialValuation.nhTransition_absorb_cross
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:08:09.364041+00:00
-- url     : https://prove2.me/theorems/f47c7195-c6c0-4b76-8128-5b8cd02e93ac
-- title:
--   Three-state transition probabilities and Chapman–Kolmogorov: nhTransition_absorb_cross
-- statement:
--   The two exit causes do not cross after exit. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   P_{00}(s,t)=e^{-(H(t)-H(s))},\quad P_{01}(s,t)=p(1-P_{00}(s,t))
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 30. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Frederik Møller and colleagues, Multi-state modeling in the mathematics of life insurance, https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Nonstationary linear hazard, competing exits, absorbing three-state transition laws and differentiable integral prospective reserves. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd20cf.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_d5.hex_b1.Def_actuarial_nhTransition

namespace ActuarialValuation

theorem nhTransition_absorb_cross (a b p s t : ℝ) : nhTransition a b p s t 1 2=0 ∧ nhTransition a b p s t 2 1=0 := by sorry

end ActuarialValuation
