-- Prove2me | Theorems.hex_f9.hex_21.Thm_ColomboGeneralK2_normalized_complementary_minor
-- name    : ColomboGeneralK2.normalized_complementary_minor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:57.912198+00:00
-- url     : https://prove2.me/theorems/f9217c9d-55f1-56fb-99ea-ba90646b7e55
-- title:
--   Colombo General K2: normalized complementary minor
-- statement:
--   Normalized complementary maximal minors, with the shuffle sign explicit.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L147-L182
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L147-L182

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.normalized_complementary_minor
    {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    ((normalizedTop C).submatrix id (e ∘ Sum.inl)).det =
      (Equiv.Perm.sign e : R) *
        ((normalizedKernel C).submatrix id (e ∘ Sum.inr)).det := by sorry
