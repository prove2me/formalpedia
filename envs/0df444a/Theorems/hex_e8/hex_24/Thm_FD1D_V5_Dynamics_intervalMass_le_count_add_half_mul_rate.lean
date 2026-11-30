-- Prove2me | Theorems.hex_e8.hex_24.Thm_FD1D_V5_Dynamics_intervalMass_le_count_add_half_mul_rate
-- name    : FD1D.V5.Dynamics.intervalMass_le_count_add_half_mul_rate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:16.376286+00:00
-- url     : https://prove2.me/theorems/e824cfca-bb3d-4246-9fdd-984d8cfb2e0c
-- title:
--   Dynamics: interval Mass le count add half mul rate
-- statement:
--   The Dynamics construction uses the interval Mass le count add half mul rate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L386-L393
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L386-L393

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_59.hex_f3.Thm_FD1D_V5_TreePolicy_intervalMass_le_count_add_half_mul_rate

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.intervalMass_le_count_add_half_mul_rate
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    nodeMass d v ≤
      ((countLabel x d v : ℝ) + a / 2) * rateLabel a x d v := by sorry
