-- Prove2me | Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
-- name    : Noba2021.Bridges.strictPassageOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:07:50.63612+00:00
-- url     : https://prove2.me/theorems/f1e41821-0c71-5958-a301-9c2f78c125e1
-- title:
--   Strict first-passage ordering for ordered paths
-- statement:
--   Pointwise ordering of paths and levels orders the strict passage times in the corresponding directions, including infinite passage times.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.strictPassageOrder {Ω : Type} (Y Z : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (a b : ℝ) (hab : a ≤ b) (h : ∀ t, Y t ω ≤ Z t ω) :
    firstAbove Z a ω ≤ firstAbove Y b ω ∧
    firstBelow Y b ω ≤ firstBelow Z a ω := by sorry
