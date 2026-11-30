-- Prove2me | Theorems.hex_e5.hex_b6.Thm_BN_schurComplementEntry_y_later_nonneg
-- name    : BN.schurComplementEntry_y_later_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:20:50.041432+00:00
-- url     : https://prove2.me/theorems/e5b64db6-ee45-5eaf-9663-4a962f3ad179
-- title:
--   BN: schur Complement Entry y later nonneg
-- statement:
--   EL11: residual of a `y`-index against a leading `z`-pivot is `≥ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1166-L1197
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1166-L1197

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

theorem BN.schurComplementEntry_y_later_nonneg (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    {m : ℕ} (hm : m ≤ k) {j : Fin k} (hj : m ≤ j.val) (ℓ : Fin p) :
    0 ≤ schurComplementEntry (M (Xconfig s t ρ x))
      (idxZ (p := p) ∘ Fin.castLE hm) (idxY ℓ) (idxZ j) := by sorry
