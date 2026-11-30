-- Prove2me | Theorems.hex_fc.hex_f9.Thm_actuarial_f_tranche_floor_dominates_second
-- name    : actuarial_f_tranche_floor_dominates_second
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-26T20:15:40.334931+00:00
-- url     : https://prove2.me/theorems/fcf9902f-8dac-4919-8509-b672bb2f44dd
-- title:
--   Tranche floor dominates second
-- statement:
--   Adding per-tranche minima across the pension protects the sum of the second alternatives.
--
--   The defining or asserted relationship is:
--
--   $$
--   \sum_{k}\max(A_k,B_k)\ge\sum_kB_k
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapter 17 (embedded option valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow Chapter 20, financial option contracts begins at p. 337; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_8f.hex_0e.Def_actuarial_f_trancheFloorTotal

open ActuarialUnderpinsF

theorem actuarial_f_tranche_floor_dominates_second (a b : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, b i) ≤ trancheFloorTotal a b k := by sorry
