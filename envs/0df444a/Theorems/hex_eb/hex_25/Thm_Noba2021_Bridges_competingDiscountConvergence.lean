-- Prove2me | Theorems.hex_eb.hex_25.Thm_Noba2021_Bridges_competingDiscountConvergence
-- name    : Noba2021.Bridges.competingDiscountConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:07:21.34101+00:00
-- url     : https://prove2.me/theorems/eb256060-d622-55b9-a8ab-7882de55b431
-- title:
--   Continuity of competing discounted exit payoffs
-- statement:
--   When a tie is possible only at infinity, the discounted tie payoff converges to zero.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.competingDiscountConvergence {ι : Type} (l : Filter ι) (q : ℝ) (hq : 0 < q)
    (A B : ι → ℝ≥0∞) (a b : ℝ≥0∞)
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (ht : a = b → a = ⊤) :
    Tendsto (fun n => if A n < B n then disc q (A n) else 0) l
      (𝓝 (if a < b then disc q a else 0)) := by sorry
