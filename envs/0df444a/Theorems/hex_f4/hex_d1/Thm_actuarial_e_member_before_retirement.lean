-- Prove2me | Theorems.hex_f4.hex_d1.Thm_actuarial_e_member_before_retirement
-- name    : actuarial_e_member_before_retirement
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-16T22:41:54.291976+00:00
-- url     : https://prove2.me/theorems/f4d1f734-1d23-44d0-a051-700e1fbaae39
-- title:
--   No member pension before commencement
-- statement:
--   No member pension before commencement. An anniversary before retirement cannot attract the retirement pension. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   t<r\quad\Rightarrow\quad M_t(i)=0
--   $$
--
--   This is an open theorem statement; no formal proof is claimed. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 11, p. 423, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_33.hex_8a.Def_actuarial_e_memberPayment

open ActuarialDeathE

theorem actuarial_e_member_before_retirement (r i t : ℕ) (base : ℕ → ℝ) (ht : t < r) : memberPayment r i t base = 0 := by sorry
