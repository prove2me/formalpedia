-- Prove2me | Theorems.hex_f7.hex_0b.Thm_BN_MX_y_z
-- name    : BN.MX_y_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:02:34.321275+00:00
-- url     : https://prove2.me/theorems/f70b5b2f-b8ce-5ba5-9dee-801d4b22a75e
-- title:
--   BN: MX y z
-- statement:
--   The opposite `y`-`z` block equals the `z`-`y` formula.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L575-L582
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L575-L582

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.MX_y_z (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) (i : Fin k) (j : Fin p) :
    M (Xconfig s t ρ x) (idxY j) (idxZ i) =
      s i * ρ j * (max (t i - x j) 0) ^ 2 := by sorry
