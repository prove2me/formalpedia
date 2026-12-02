-- Prove2me | Theorems.hex_f6.hex_38.Thm_SquareMaximality_Dual_wordsPrefixGraph_zero
-- name    : SquareMaximality.Dual.wordsPrefixGraph_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:13.404143+00:00
-- url     : https://prove2.me/theorems/f6388711-a4ed-51c0-ad26-158f212618e6
-- title:
--   Dual: words Prefix Graph zero
-- statement:
--   The Dual construction uses the words Prefix Graph zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L237-L242
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L237-L242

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

theorem SquareMaximality.Dual.wordsPrefixGraph_zero
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) :
    wordsPrefixGraph G coord 0 = ⊥ := by sorry
