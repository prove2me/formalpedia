-- Prove2me | Theorems.hex_f2.hex_3b.Thm_ColomboGeneralK2_OddPlucker_plucker_frame_field
-- name    : ColomboGeneralK2.OddPlucker.plucker_frame_field
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:08.055006+00:00
-- url     : https://prove2.me/theorems/f23b01b8-9adf-4b2c-8aed-dae9783ea648
-- title:
--   Odd Plucker: plucker frame field
-- statement:
--   Field-valued interface for staircase applications: a nonzero determinant
--   of the common frame supplies the matrix-invertibility instance used above.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L95-L105
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L95-L105

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.plucker_frame_field {K : Type*} [Field K] {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) K)
    (B : Matrix (Fin 2) (Fin n) K)
    (C : Matrix (Fin n) (Fin 3) K)
    (D : Matrix (Fin n) (Fin n) K) (hD : D.det ≠ 0) :
    (singletonFrame A B C D 1).det * (pairFrame A B C D 0 2).det =
      (singletonFrame A B C D 0).det * (pairFrame A B C D 1 2).det +
        (singletonFrame A B C D 2).det * (pairFrame A B C D 0 1).det := by sorry
