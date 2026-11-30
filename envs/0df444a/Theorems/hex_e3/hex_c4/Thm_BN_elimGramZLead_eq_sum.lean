-- Prove2me | Theorems.hex_e3.hex_c4.Thm_BN_elimGramZLead_eq_sum
-- name    : BN.elimGramZLead_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:15:36.713723+00:00
-- url     : https://prove2.me/theorems/e3c4b4cb-b709-5595-9340-72f839858aaa
-- title:
--   BN: elim Gram ZLead eq sum
-- statement:
--   The BN construction uses the elim Gram ZLead eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1952-L1974
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1952-L1974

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

theorem BN.elimGramZLead_eq_sum (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) :
    ∀ (m : ℕ) (hm : m ≤ k),
      elimGramZLead s t ρ x hm =
        ∑ j : Fin m,
          (1 / elimPivot s t ρ x (Fin.castLE hm j)) •
            vecMulVec (elimRes s t ρ x (Fin.castLE hm j))
              (elimRes s t ρ x (Fin.castLE hm j)) := by sorry
