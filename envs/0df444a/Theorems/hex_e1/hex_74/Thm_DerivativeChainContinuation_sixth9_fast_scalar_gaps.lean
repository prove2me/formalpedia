-- Prove2me | Theorems.hex_e1.hex_74.Thm_DerivativeChainContinuation_sixth9_fast_scalar_gaps
-- name    : DerivativeChainContinuation.sixth9_fast_scalar_gaps
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T14:17:15.107874+00:00
-- url     : https://prove2.me/theorems/e1748004-efb2-4618-8986-771cb90cdc37
-- title:
--   Scalar gaps between adjacent rows for sixth-power row 9
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(i \ne 0\right)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\left(0 \le \operatorname{sixth9Alpha}\!\left(i\right)\right) \land \left(\left(\operatorname{sixthUnitOcticAlpha} < \operatorname{sixth9Alpha}\!\left(i\right)\right) \land \left(\left(\left(3 \, \operatorname{sixthUnitOcticAlpha}\right) < \frac{\left(8 \, \operatorname{sixth9Alpha}\!\left(i\right)\right)}{3}\right) \land \left(\left(\left(\left(\left(\operatorname{sixth9Slope}\!\left(i\right) - \operatorname{sixthUnitOcticSlope}\right) + \frac{18}{125}\right) + \operatorname{sixth9CorrectionBudget}\!\left(i\right)\right) < \left(\left(\operatorname{sixth9Alpha}\!\left(i\right) - \operatorname{sixthUnitOcticAlpha}\right) \, \frac{3}{5}\right)\right) \land \left(\left(\left(\frac{\left(2 \, \operatorname{sixth9Slope}\!\left(i\right)\right)}{3} - \operatorname{sixthUnitOcticSlope}\right) + \frac{\left(4 \, \operatorname{sixth9CorrectionBudget}\!\left(i\right)\right)}{3}\right) < \left(\left(\frac{\left(8 \, \operatorname{sixth9Alpha}\!\left(i\right)\right)}{3} - \left(3 \, \operatorname{sixthUnitOcticAlpha}\right)\right) \, \frac{3}{5}\right)\right)\right)\right)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth9Alpha`, `DerivativeChainContinuation.sixth9CorrectionBudget`, `DerivativeChainContinuation.sixth9Slope`, `DerivativeChainContinuation.sixthUnitOcticAlpha`, `DerivativeChainContinuation.sixthUnitOcticSlope` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9Scalars.lean, lines 25-53, SHA-256 031bf92d9cb15d5f33062020d26c58dec2e466ecf193c8e70bfe0c8cbac4891e. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_76.hex_32.Def_DerivativeChainContinuation_Sixth9Scalars
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth9_fast_scalar_gaps (i : Fin 3) (hi : i≠0) :
    0≤ sixth9Alpha i ∧ sixthUnitOcticAlpha<sixth9Alpha i ∧
    3*sixthUnitOcticAlpha<8*sixth9Alpha i/3 ∧
    sixth9Slope i-sixthUnitOcticSlope+18/125+sixth9CorrectionBudget i<
      (sixth9Alpha i-sixthUnitOcticAlpha)*(3/5) ∧
    2*sixth9Slope i/3-sixthUnitOcticSlope+4*sixth9CorrectionBudget i/3<
      (8*sixth9Alpha i/3-3*sixthUnitOcticAlpha)*(3/5) := by sorry
