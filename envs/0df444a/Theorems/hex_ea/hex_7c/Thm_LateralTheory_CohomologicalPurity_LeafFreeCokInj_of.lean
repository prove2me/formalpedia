-- Prove2me | Theorems.hex_ea.hex_7c.Thm_LateralTheory_CohomologicalPurity_LeafFreeCokInj_of
-- name    : LateralTheory.CohomologicalPurity.LeafFreeCokInj_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:54:48.837255+00:00
-- url     : https://prove2.me/theorems/ea7cbd4a-aeab-5923-8302-465c9ca365de
-- title:
--   Cohomological Purity: Leaf Free Cok Inj of
-- statement:
--   The Cohomological Purity construction uses the Leaf Free Cok Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokInjPf.lean#L144-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokInjPf.lean#L144-L144

import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.LeafFreeCokInj_of : LeafFreeCokInj := by sorry
