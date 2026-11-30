-- Prove2me | Theorems.hex_df.hex_66.Thm_BN_lem_elimination
-- name    : BN.lem_elimination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:18:04.903185+00:00
-- url     : https://prove2.me/theorems/df66410d-4d74-52af-b1ef-a2cabb6d794f
-- title:
--   BN: lem elimination
-- statement:
--   EL14 — `lem:elimination`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2256-L2267
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2256-L2267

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

theorem BN.lem_elimination (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) :
    ∃ C₀ : Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ,
      IsCompletelyPositive C₀ ∧
        M (Xconfig s t ρ x) =
            C₀ + extendByZeroT (k := k) (elimSchurR s t ρ x) ∧
          (elimSchurR s t ρ x).PosSemidef := by sorry
