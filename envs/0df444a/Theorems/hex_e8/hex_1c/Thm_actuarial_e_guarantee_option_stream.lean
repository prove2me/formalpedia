-- Prove2me | Theorems.hex_e8.hex_1c.Thm_actuarial_e_guarantee_option_stream
-- name    : actuarial_e_guarantee_option_stream
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-18T20:45:05.235874+00:00
-- url     : https://prove2.me/theorems/e81c4677-641d-4d42-9725-ef63ad360548
-- title:
--   Non-commuted estate guarantee uses instalments only
-- statement:
--   Non-commuted estate guarantee uses instalments only. If the plan pays the continuing guaranteed pension, no capital commutation is simultaneously added. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   \kappa=0\Rightarrow G_{\text{option}}=G_{\text{stream}}
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 10, p. 388, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_f8.hex_25.Def_actuarial_e_guaranteeStreamPV
import Definitions.hex_a7.hex_24.Def_actuarial_e_guaranteeOptionPV

open ActuarialDeathE

theorem actuarial_e_guarantee_option_stream (n h r g i : ℕ) (disc : ℕ → ℝ) (forward : ℕ → ℕ → ℝ) (base : ℕ → ℝ) : guaranteeOptionPV n h r g i disc forward base false = guaranteeStreamPV n h r g i disc base := by sorry
