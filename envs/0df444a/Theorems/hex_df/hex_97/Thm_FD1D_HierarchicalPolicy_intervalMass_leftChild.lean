-- Prove2me | Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
-- name    : FD1D.HierarchicalPolicy.intervalMass_leftChild
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:27:58.151901+00:00
-- url     : https://prove2.me/theorems/df97627e-03d1-552e-8a8c-ea98616900d0
-- title:
--   Hierarchical Policy: interval Mass left Child
-- statement:
--   The Hierarchical Policy construction uses the interval Mass left Child property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L118-L120
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L118-L120

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.intervalMass_leftChild (d : ℕ) (v : DyadicNode d) :
    intervalMass (d + 1) (leftChild v) = intervalMass d v / 2 := by sorry
