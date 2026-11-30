-- Prove2me | Theorems.hex_fd.hex_99.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_diagonal_outside
-- name    : ColomboGeneralK2.Odd.matrixMinor_eq_zero_of_diagonal_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:34.735893+00:00
-- url     : https://prove2.me/theorems/fd993637-3ffb-4ffb-b97f-bb54ec9abe09
-- title:
--   Odd: matrix Minor eq zero of diagonal outside
-- statement:
--   One unsupported entry on the increasing diagonal forces the selected
--   minor to vanish.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L309-L332
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L309-L332

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_eq_zero_of_diagonal_outside
    {r c k : Nat} {M : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport M)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (t : Fin k)
    (hout : rows t < S.lo (cols t) ∨ S.hi (cols t) < rows t) :
    matrixMinor M rows cols = 0 := by sorry
