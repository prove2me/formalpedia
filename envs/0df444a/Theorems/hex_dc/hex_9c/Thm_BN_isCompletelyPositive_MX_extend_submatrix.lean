-- Prove2me | Theorems.hex_dc.hex_9c.Thm_BN_isCompletelyPositive_MX_extend_submatrix
-- name    : BN.isCompletelyPositive_MX_extend_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:00.809513+00:00
-- url     : https://prove2.me/theorems/dc9c2b48-5b1e-5e15-a437-89651f11b7fb
-- title:
--   BN: is Completely Positive MX extend submatrix
-- statement:
--   The BN construction uses the is Completely Positive MX extend submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L446-L455
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L446-L455

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.isCompletelyPositive_MX_extend_submatrix [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) {ε : ℝ} (hε : 0 < ε) :
    IsCompletelyPositive
      ((M (Xconfig s t (configExtendρ ρ ε)
          (configExtendx x (configXstar t)))).submatrix
        configIdxEmbed configIdxEmbed) := by sorry
