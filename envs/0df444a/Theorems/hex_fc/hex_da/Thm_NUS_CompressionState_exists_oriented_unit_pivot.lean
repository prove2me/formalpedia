-- Prove2me | Theorems.hex_fc.hex_da.Thm_NUS_CompressionState_exists_oriented_unit_pivot
-- name    : NUS.CompressionState.exists_oriented_unit_pivot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:17:37.107259+00:00
-- url     : https://prove2.me/theorems/fcda01e8-3a46-43b6-9d02-f1a878ac3dfe
-- title:
--   Compression State: exists oriented unit pivot
-- statement:
--   Every abstract unit row can be oriented as a pivot `x_v` or `x_v-x_parent`.
--   Negating the underlying lattice row handles the two negative cases without changing
--   its core norm.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1437-L1513
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1437-L1513

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_oriented_unit_pivot {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) (r : Fin n → ℤ) (hr : r ∈ S.colLat P)
    (hu : IsUnitRelation
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u))) :
    ∃ (r' : Fin n → ℤ) (_ : r' ∈ S.colLat P) (v : V)
        (parent : Option {u : V // u ≠ v}),
      st.basis.equivFun (Submodule.Quotient.mk r') (Sum.inr v) = 1 ∧
      (∀ u : {u : V // u ≠ v},
        st.basis.equivFun (Submodule.Quotient.mk r') (Sum.inr u.1) =
          if parent = some u then -1 else 0) ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r') (Sum.inl c)|) =
        ∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)| := by sorry
