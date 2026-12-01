-- Prove2me | Theorems.hex_f7.hex_eb.Thm_SmithLCM_det_diagId
-- name    : SmithLCM.det_diagId
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:16.766355+00:00
-- url     : https://prove2.me/theorems/f7eb054d-8a3a-5562-b26e-dd0cd599d4ef
-- title:
--   Smith LCM: det diag Id
-- statement:
--   The Smith LCM construction uses the det diag Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L192-L194
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L192-L194

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.det_diagId (N : ℕ) :
    (diagId N).det = ∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ) := by sorry
