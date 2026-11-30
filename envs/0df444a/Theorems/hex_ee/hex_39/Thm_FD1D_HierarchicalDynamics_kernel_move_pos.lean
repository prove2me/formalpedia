-- Prove2me | Theorems.hex_ee.hex_39.Thm_FD1D_HierarchicalDynamics_kernel_move_pos
-- name    : FD1D.HierarchicalDynamics.kernel_move_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:00:28.650057+00:00
-- url     : https://prove2.me/theorems/ee396058-e944-48dd-8786-d8586b3fe9bb
-- title:
--   Hierarchical Dynamics: kernel move pos
-- statement:
--   The Hierarchical Dynamics construction uses the kernel move pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L236-L242
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L236-L242

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_ca.hex_93.Thm_FD1D_DeletionRule_kernel_move_pos

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.kernel_move_pos
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted) :
    0 < kernel a ha hm x
      (InventoryState.move x deleted arrived) := by sorry
