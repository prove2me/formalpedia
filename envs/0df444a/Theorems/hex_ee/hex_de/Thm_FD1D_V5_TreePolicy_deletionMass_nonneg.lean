-- Prove2me | Theorems.hex_ee.hex_de.Thm_FD1D_V5_TreePolicy_deletionMass_nonneg
-- name    : FD1D.V5.TreePolicy.deletionMass_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:51:51.645009+00:00
-- url     : https://prove2.me/theorems/eede4129-fa5d-4368-9b0e-7ea70ccf844b
-- title:
--   Tree Policy: deletion Mass nonneg
-- statement:
--   The Tree Policy construction uses the deletion Mass nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TreePolicy.lean#L331-L336
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TreePolicy.lean#L331-L336

import Definitions.hex_a0.hex_65.Def_FD1D_V5_LocalBellman
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreePolicy
noncomputable section
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreePolicy.deletionMass_nonneg (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    0 ≤ deletionMass I a d v := by sorry
