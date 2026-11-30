-- Prove2me | Theorems.hex_de.hex_87.Thm_BN_isCompletelyPositive_MX_extend
-- name    : BN.isCompletelyPositive_MX_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:46.773082+00:00
-- url     : https://prove2.me/theorems/de8708c3-f535-5799-91bc-7579d2fc8f1e
-- title:
--   BN: is Completely Positive MX extend
-- statement:
--   The BN construction uses the is Completely Positive MX extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L433-L444
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L433-L444

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.isCompletelyPositive_MX_extend [NeZero k] (s t : Fin k → ℝ)
    (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    {ε : ℝ} (hε : 0 < ε) :
    IsCompletelyPositive
      (M (Xconfig s t (configExtendρ ρ ε)
          (configExtendx x (configXstar t)))) := by sorry
