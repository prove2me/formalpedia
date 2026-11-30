-- Prove2me | Theorems.hex_e5.hex_0b.Thm_actuarial_f_member_after_terminal_year
-- name    : actuarial_f_member_after_terminal_year
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:03:59.324903+00:00
-- url     : https://prove2.me/theorems/e50bfe85-f557-4c1b-be31-6af2416dfc2d
-- title:
--   Member after terminal year
-- statement:
--   A member pension instalment is absent after that member's final eligible life-table year.
--
--   The defining or asserted relationship is:
--
--   $$
--   t>i\Longrightarrow m_i(t)=0
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §13.3.1, defined benefit pension plans begins at p. 204; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ff.hex_52.Def_actuarial_f_memberDue

open ActuarialUnderpinsF

theorem actuarial_f_member_after_terminal_year (r i t : ℕ) (hi : i < t) :
    memberDue r i t = 0 := by sorry
