-- Prove2me | Theorems.hex_f5.hex_f0.Thm_DeciSigma1_Holes_Fresh_totalLength_le_freshTupleBound
-- name    : DeciSigma1.Holes.Fresh.totalLength_le_freshTupleBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:06:49.382155+00:00
-- url     : https://prove2.me/theorems/f5f01704-a237-48e5-be05-4d7d96f1d80a
-- title:
--   Fresh: total Length le fresh Tuple Bound
-- statement:
--   Minimal fresh tuples are short: a minimal fresh tuple of a table with `k` starts and `N`
--   states has total length at most `freshTupleBound k N`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Bound.lean#L966-L982
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Fresh/Bound.lean#L966-L982

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Definitions.hex_06.hex_4d.Def_LeanPool_DeciSigma1_Holes_Fresh_Bound
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α}
variable {S : Type} [Fintype S] [DecidableEq S] {T : Table α S k}

theorem DeciSigma1.Holes.Fresh.totalLength_le_freshTupleBound (hsl : IsMinimalFresh T W) :
    totalLength W ≤ freshTupleBound k (Fintype.card S) := by sorry
