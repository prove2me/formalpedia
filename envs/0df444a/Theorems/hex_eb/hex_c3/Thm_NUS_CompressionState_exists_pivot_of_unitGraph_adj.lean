-- Prove2me | Theorems.hex_eb.hex_c3.Thm_NUS_CompressionState_exists_pivot_of_unitGraph_adj
-- name    : NUS.CompressionState.exists_pivot_of_unitGraph_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:27.045766+00:00
-- url     : https://prove2.me/theorems/ebc3306c-f51c-447c-9b40-4acabf717856
-- title:
--   Compression State: exists pivot of unit Graph adj
-- statement:
--   An edge directed from a live child supplies exactly the oriented integral pivot
--   data expected by `CompressionState.pivot`.  A root edge is negated when necessary;
--   a live edge is directed toward its parent.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2147-L2193
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2147-L2193

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_pivot_of_unitGraph_adj {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {R : ℤ} (v : V) (y : Option V)
    (hvy : (st.unitGraph R).Adj (some v) y) :
    ∃ (r : Fin n → ℤ) (_hr : r ∈ S.colLat P)
        (parent : Option {u : V // u ≠ v}),
      st.basis.repr (Submodule.Quotient.mk r) (Sum.inr v) = 1 ∧
      (∀ u : {u : V // u ≠ v},
        st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u.1) =
          if parent = some u then -1 else 0) ∧
      Option.map Subtype.val parent = y ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R := by sorry
