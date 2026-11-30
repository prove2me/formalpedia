-- Prove2me | Theorems.hex_e1.hex_d0.Thm_NUS_exists_succAbove_det_ne_zero
-- name    : NUS.exists_succAbove_det_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:09.210645+00:00
-- url     : https://prove2.me/theorems/e1d03967-5a43-5515-95b0-26473eeab33f
-- title:
--   NUS: exists succ Above det ne zero
-- statement:
--   A `m × (m+1)` matrix with linearly independent rows has a nonvanishing maximal
--   minor obtained by deleting a single column.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L114-L178
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L114-L178

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.exists_succAbove_det_ne_zero {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) F) (hA : LinearIndependent F (fun i => A i)) :
    ∃ c : Fin (m + 1), (A.submatrix id c.succAbove).det ≠ 0 := by sorry
