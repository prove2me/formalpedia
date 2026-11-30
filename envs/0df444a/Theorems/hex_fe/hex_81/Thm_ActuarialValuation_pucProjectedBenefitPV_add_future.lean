-- Prove2me | Theorems.hex_fe.hex_81.Thm_ActuarialValuation_pucProjectedBenefitPV_add_future
-- name    : ActuarialValuation.pucProjectedBenefitPV_add_future
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T06:07:12.910827+00:00
-- url     : https://prove2.me/theorems/fe8168ed-935d-4e6f-9cba-bcf69e22c59a
-- title:
--   Actuarial liability and normal cost: pucProjectedBenefitPV_add_future
-- statement:
--   Projected PV of benefits increases by the normal cost of the added service year. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   PVFB_{m+1}=PVFB_m+NC_{n+m}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 5. American Academy of Actuaries, Fundamentals of Pension Accounting and Funding (2004), https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf; IFoA GN26 Pension Fund Terminology (2006), https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-1.pdf; IMF, Conducting Stress Tests of Defined Benefit Pension Plans (2014), https://www.elibrary.imf.org/display/book/9781484368589/ch012.xml. Parent topic: Projected unit credit pension funding, service attribution, normal cost, actuarial liability and amortisation of unfunded pension liabilities. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuary.org/sites/default/files/pdf/pension/fundamentals_0704.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_db.hex_b3.Def_actuarial_pucNormalCost
import Definitions.hex_09.hex_18.Def_actuarial_pucProjectedBenefitPV

namespace ActuarialValuation

theorem pucProjectedBenefitPV_add_future (u : ℕ → ℝ) (n m : ℕ) (f : ℝ) : pucProjectedBenefitPV u n (m+1) f = pucProjectedBenefitPV u n m f + pucNormalCost u (n+m) f := by sorry

end ActuarialValuation
