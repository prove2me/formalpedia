-- Prove2me | Theorems.hex_df.hex_ba.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_leafFive
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.leafFive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:41.284593+00:00
-- url     : https://prove2.me/theorems/dfba2043-b49e-5af1-a7f4-5a793db04c6f
-- title:
--   Exc P: leaf Five
-- statement:
--   The Exc P construction uses the leaf Five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPPf.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPPf.lean#L91-L94

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.leafFive : LeafFive := by sorry
