-- Prove2me | Theorems.hex_e1.hex_f8.Thm_ActuarialValuation_crBondPrice_full_repayment
-- name    : ActuarialValuation.crBondPrice_full_repayment
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:08:51.031006+00:00
-- url     : https://prove2.me/theorems/e1f876cf-45fd-408a-ab72-faa2d0826f9a
-- title:
--   Finite default risk premiums and risk-neutral debt pricing: crBondPrice_full_repayment
-- statement:
--   A portfolio solvent in every terminal scenario is priced as risk free. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   B_0=e^{-rT}\mathbb E^{\mathbb Q}[\min(V_T,D)]
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 451. Robert C. Merton (1974), On the Pricing of Corporate Debt, Journal of Finance 29(2), 449–470, https://doi.org/10.1111/j.1540-6261.1974.tb03058.x; Jarrow, Lando and Turnbull (1997), Markov Model for the Term Structure of Credit Risk Spreads, https://doi.org/10.1093/rfs/10.2.481. Parent topic: Merton-style terminal firm assets, debt/equity limited liability, credit spread and absorbing finite-state rating transition and default-recovery bond cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1111/j.1540-6261.1974.tb03058.x

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_92.hex_d7.Def_actuarial_crBondPrice
import Definitions.hex_e9.hex_84.Def_actuarial_crRiskfreeBond

namespace ActuarialValuation

theorem crBondPrice_full_repayment {m : ℕ} (p : Fin m → ℝ) (assets : Fin m → ℝ) (debt discount : ℝ) (hsolvent : ∀ i, debt≤assets i) (hn : (∑ i : Fin m, p i)=1) : crBondPrice p assets debt discount=crRiskfreeBond debt discount := by sorry

end ActuarialValuation
