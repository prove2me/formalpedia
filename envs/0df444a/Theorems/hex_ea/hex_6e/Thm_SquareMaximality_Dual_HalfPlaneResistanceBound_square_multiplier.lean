-- Prove2me | Theorems.hex_ea.hex_6e.Thm_SquareMaximality_Dual_HalfPlaneResistanceBound_square_multiplier
-- name    : SquareMaximality.Dual.HalfPlaneResistanceBound.square_multiplier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:11:18.699188+00:00
-- url     : https://prove2.me/theorems/ea6e9376-9748-568b-ad89-89dba1232958
-- title:
--   Half Plane Resistance Bound: square multiplier
-- statement:
--   The Half Plane Resistance Bound construction uses the square multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L318-L330
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappResistance.lean#L318-L330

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

theorem SquareMaximality.Dual.HalfPlaneResistanceBound.square_multiplier
    { κ : ℝ} (h : HalfPlaneResistanceBound κ)
    {V : Type} [Fintype V]
    (G : SimpleGraph V) (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    Real.exp κ ≤ wordsPrefixMultiplier G coord k := by sorry
