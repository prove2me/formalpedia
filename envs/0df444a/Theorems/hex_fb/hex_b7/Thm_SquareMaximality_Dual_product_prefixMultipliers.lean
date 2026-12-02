-- Prove2me | Theorems.hex_fb.hex_b7.Thm_SquareMaximality_Dual_product_prefixMultipliers
-- name    : SquareMaximality.Dual.product_prefixMultipliers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:12:33.832156+00:00
-- url     : https://prove2.me/theorems/fbb771f1-f130-5d4b-915e-eb6d272094ad
-- title:
--   Dual: product prefix Multipliers
-- statement:
--   The Dual construction uses the product prefix Multipliers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L334-L354
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L334-L354

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.product_prefixMultipliers
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) :
    ∏ k ∈ Finset.range (Fintype.card V), wordsPrefixMultiplier G coord k =
      spanningForestCount G := by sorry
