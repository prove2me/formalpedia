-- Prove2me | Theorems.hex_e1.hex_1c.Thm_FinancialDerivatives_FD05_barrier_claim_replicating_hedge
-- name    : FinancialDerivatives.FD05.barrier_claim_replicating_hedge
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-27T19:46:04.391739+00:00
-- url     : https://prove2.me/theorems/e11c74dc-f114-413f-a0eb-8bfeca38b73f
-- title:
--   Self-financing hedge attaining upper barrier first-hit value
-- statement:
--   A full-history upper knock-out claim can be replicated by a self-financing stock-bank hedge whose initial capital is the explicit discounted first-hit valuation.
-- source:
--   Wilmott, Howison and Dewynne (1995), The Mathematics of Financial Derivatives, Chapter 12, pp. 206–212. Rigorous finite-binomial first-hit analogue.

import Mathlib.Data.Real.Basic
import Definitions.hex_28.hex_d8.Def_fd03_HedgeTree
import Definitions.hex_5f.hex_29.Def_fd03_SelfFinancing
import Definitions.hex_eb.hex_55.Def_fd03_hedgeTerminalPays
import Definitions.hex_68.hex_91.Def_fd03_hedgeWealth
import Definitions.hex_91.hex_4c.Def_fd05_upperKnockOutTree
import Definitions.hex_62.hex_91.Def_fd05_discountedSurvivalPathPrice

namespace FinancialDerivatives.FD05
open FinancialDerivatives.FD03

theorem barrier_claim_replicating_hedge (m : BinomialMarket)
    (N : ℕ) (B : ℝ) (monitor : ℕ → Bool) (g : ℝ → ℝ) :
    ∃ hedge : HedgeTree N,
      SelfFinancing m N m.initialSpot hedge ∧
      hedgeTerminalPays N hedge (upperKnockOutTree m B monitor g N 0 m.initialSpot false) ∧
      hedgeWealth m N m.initialSpot hedge =
        discountedSurvivalPathPrice m N B monitor g := by sorry

end FinancialDerivatives.FD05
