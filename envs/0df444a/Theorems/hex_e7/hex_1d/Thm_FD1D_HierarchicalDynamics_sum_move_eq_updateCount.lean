-- Prove2me | Theorems.hex_e7.hex_1d.Thm_FD1D_HierarchicalDynamics_sum_move_eq_updateCount
-- name    : FD1D.HierarchicalDynamics.sum_move_eq_updateCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:46:02.357053+00:00
-- url     : https://prove2.me/theorems/e71d0aee-01aa-4047-aa5c-9e1817485834
-- title:
--   Hierarchical Dynamics: sum move eq update Count
-- statement:
--   The count in any finite block after an occupied deletion and an arrival is
--   the four-case `updateCount` used by the potential calculation.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L384-L409
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L384-L409

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.sum_move_eq_updateCount
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (x : InventoryState ι m) (S : Finset ι)
    {deleted arrived : ι} (hdeleted : 0 < x.1 deleted) :
    ∑ i ∈ S, (InventoryState.move x deleted arrived).1 i =
      updateCount (∑ i ∈ S, x.1 i)
        (inBlock S deleted) (inBlock S arrived) := by sorry
