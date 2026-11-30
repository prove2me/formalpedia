-- Prove2me | Theorems.hex_e3.hex_d8.Thm_actuarial_e_guarantee_during_term
-- name    : actuarial_e_guarantee_during_term
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-17T05:13:52.597982+00:00
-- url     : https://prove2.me/theorems/e3d8f9af-703e-411a-a99e-96ae404f1aa1
-- title:
--   Unpaid guaranteed instalment following death
-- statement:
--   Unpaid guaranteed instalment following death. Each remaining pension instalment falls due even if the spouse later dies. All event-year endpoints follow the contract's strict and weak inequalities. Rates and cash amounts are parameterised; this remains an open formal theorem.
--
--   The contractual and mortality relation is:
--
--   $$
--   r\leq i<h,\ i<t<r+g\quad\Rightarrow\quad G_t(i)=b_t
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
import Definitions.hex_09.hex_9f.Def_actuarial_e_guaranteePayment

open ActuarialDeathE

theorem actuarial_e_guarantee_during_term (h r g i t : ℕ) (base : ℕ → ℝ) (hi : r ≤ i) (hc : i < h) (hd : i < t) (hr : r ≤ t) (hg : t < r + g) : guaranteePayment h r g i t base = base t := by sorry
