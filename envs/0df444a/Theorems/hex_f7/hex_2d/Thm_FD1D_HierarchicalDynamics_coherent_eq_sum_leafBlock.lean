-- Prove2me | Theorems.hex_f7.hex_2d.Thm_FD1D_HierarchicalDynamics_coherent_eq_sum_leafBlock
-- name    : FD1D.HierarchicalDynamics.coherent_eq_sum_leafBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:00:11.068607+00:00
-- url     : https://prove2.me/theorems/f72da9dc-fafb-54cc-87ab-5ba0f601c748
-- title:
--   Hierarchical Dynamics: coherent eq sum leaf Block
-- statement:
--   A coherent tree label equals the sum of its leaf labels over the corresponding
--   descendant block.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L266-L286
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L266-L286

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

theorem FD1D.HierarchicalDynamics.coherent_eq_sum_leafBlock
    {A : Type*} [AddCommMonoid A]
    (q : CoherentTreeLabel L A)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    q.value d v = ∑ w ∈ leafBlock hdL v, q.value L w := by sorry
