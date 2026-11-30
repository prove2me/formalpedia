-- Prove2me | Theorems.hex_f0.hex_1f.Thm_ActuarialValuation_cxLogPartial_empty
-- name    : ActuarialValuation.cxLogPartial_empty
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:18:03.245991+00:00
-- url     : https://prove2.me/theorems/f01f23b5-a3e7-41c4-801f-96b94e61925d
-- title:
--   Log-partial likelihood, weighted risk scores and inference: cxLogPartial_empty
-- statement:
--   With no events the log partial likelihood is zero. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U(\beta)=\sum_{i\in D}\left(z_i-\frac{\sum_{j\in R_i}z_je^{\beta z_j}}{\sum_{j\in R_i}e^{\beta z_j}}\right)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 190. D. R. Cox (1972), Regression Models and Life-Tables, Journal of the Royal Statistical Society B 34:187–202, https://doi.org/10.1111/j.2517-6161.1972.tb00899.x; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, lifetime failure-time models. Parent topic: Multiplicative baseline hazard, finite at-risk sets, partial likelihood, censored selection, score derivatives and survival prediction. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.2517-6161.1972.tb00899.x

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_21.hex_b1.Def_actuarial_cxLogPartial

namespace ActuarialValuation

theorem cxLogPartial_empty {n : ℕ} (beta : ℝ) (risks : Fin n → Finset (Fin n)) (z : Fin n → ℝ) : cxLogPartial beta ∅ risks z=0 := by sorry

end ActuarialValuation
