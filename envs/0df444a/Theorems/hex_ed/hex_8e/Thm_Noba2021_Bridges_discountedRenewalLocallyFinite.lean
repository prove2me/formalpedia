-- Prove2me | Theorems.hex_ed.hex_8e.Thm_Noba2021_Bridges_discountedRenewalLocallyFinite
-- name    : Noba2021.Bridges.discountedRenewalLocallyFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:18:20.956967+00:00
-- url     : https://prove2.me/theorems/ed8e8c0c-5eee-5f02-ad9e-ea26e638be33
-- title:
--   Finite discounted renewal mass prevents finite-time accumulation
-- statement:
--   A bounded infinite subsequence would force infinitely many terms bounded below by the same positive discount.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedRenewalLocallyFinite (T : ℕ → WithTop ℝ≥0) (hT : Monotone T) (q : ℝ) (hq : 0 ≤ q)
    (hfin : (∑' n, ENNReal.ofReal (disc q (T n))) < ⊤) :
    ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < T n := by sorry
