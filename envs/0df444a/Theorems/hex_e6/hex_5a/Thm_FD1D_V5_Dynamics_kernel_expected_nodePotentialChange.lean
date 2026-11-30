-- Prove2me | Theorems.hex_e6.hex_5a.Thm_FD1D_V5_Dynamics_kernel_expected_nodePotentialChange
-- name    : FD1D.V5.Dynamics.kernel_expected_nodePotentialChange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:55.614242+00:00
-- url     : https://prove2.me/theorems/e65a8f49-ac38-562e-ac06-4e6e6a80102b
-- title:
--   Dynamics: kernel expected node Potential Change
-- statement:
--   The Dynamics construction uses the kernel expected node Potential Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L171-L241
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L171-L241

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_06.hex_2e.Thm_FD1D_HierarchicalDynamics_kernel_expected_nodePotentialChange

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.kernel_expected_nodePotentialChange
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    ∑ y, kernel a ha hm x y *
        (harmonicPotential (a / 2)
            ((aggregatedInventory y).count d v) -
          harmonicPotential (a / 2)
            ((aggregatedInventory x).count d v)) =
      expectedNodePotentialChange (a / 2)
        ((aggregatedInventory x).count d v)
        (nodeMass d v)
        (TreePolicy.deletionMass
          (aggregatedInventory x) a d v) := by sorry
