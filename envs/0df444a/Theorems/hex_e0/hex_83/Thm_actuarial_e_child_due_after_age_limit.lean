-- Prove2me | Theorems.hex_e0.hex_83.Thm_actuarial_e_child_due_after_age_limit
-- name    : actuarial_e_child_due_after_age_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T20:28:46.930985+00:00
-- url     : https://prove2.me/theorems/e0831cc6-f10e-4176-a788-65fb6051769e
-- title:
--   Dependent child pension ceases at contractual age
-- statement:
--   Dependent child pension ceases at contractual age. No age-limited child instalment is payable once the child reaches its defined age endpoint. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   a_0+t\geq a_{\max}\ \Rightarrow\ C_{\text{child}}=0
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 9, p. 359, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_33.hex_ee.Def_actuarial_e_childDue

open ActuarialDeathE

theorem actuarial_e_child_due_after_age_limit (i j t childAge maximumAge : ℕ) (hx : maximumAge ≤ childAge + t) : childDue i j t childAge maximumAge = 0 := by sorry
