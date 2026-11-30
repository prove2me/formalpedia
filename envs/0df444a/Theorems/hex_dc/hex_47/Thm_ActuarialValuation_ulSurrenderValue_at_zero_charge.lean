-- Prove2me | Theorems.hex_dc.hex_47.Thm_ActuarialValuation_ulSurrenderValue_at_zero_charge
-- name    : ActuarialValuation.ulSurrenderValue_at_zero_charge
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:07:49.105103+00:00
-- url     : https://prove2.me/theorems/dc47e388-8106-4c16-9f4b-92e84b8fe21d
-- title:
--   Risk guarantees, surrender payments and reserve strain: ulSurrenderValue_at_zero_charge
-- statement:
--   No surrender deduction returns the positive bid fund. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   B_t^{\text{death}}=\max(F_t,G_t),\quad R_t=(G_t-F_t)^+
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 16. FCA, Unit-linked pensions and savings price and value practices, https://www.fca.org.uk/publications/multi-firm-reviews/unit-linked-pensions-and-savings-multi-firm-review-consumer-duty-price-and-value-practices; FCA TR16/2 Fair treatment of long-standing customers, https://www.fca.org.uk/your-fca/documents/thematic-reviews/tr16-02. Parent topic: Allocated premium, offer and bid unit prices, cost of allocation spread, fund charges, net amount at risk, policy expenses and discounted expected non-unit profit. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.fca.org.uk/your-fca/documents/thematic-reviews/tr16-02

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_0e.hex_1a.Def_actuarial_ulSurrenderValue

namespace ActuarialValuation

theorem ulSurrenderValue_at_zero_charge (fund : ℝ) (hf : 0≤fund) : ulSurrenderValue fund 0=fund := by sorry

end ActuarialValuation
