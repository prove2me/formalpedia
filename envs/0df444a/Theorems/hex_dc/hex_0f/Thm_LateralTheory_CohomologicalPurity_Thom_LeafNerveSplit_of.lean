-- Prove2me | Theorems.hex_dc.hex_0f.Thm_LateralTheory_CohomologicalPurity_Thom_LeafNerveSplit_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafNerveSplit_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:01:10.969158+00:00
-- url     : https://prove2.me/theorems/dc0f8d25-8eb0-5af7-a287-80913c01a70b
-- title:
--   Thom: Leaf Nerve Split of
-- statement:
--   The Thom construction uses the Leaf Nerve Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNerveSplitPf.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNerveSplitPf.lean#L105-L116

import Definitions.hex_4c.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailNervePf
import Definitions.hex_4d.hex_3a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNerveSplitPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafNerveSplit_of : LeafNerveSplit := by sorry
