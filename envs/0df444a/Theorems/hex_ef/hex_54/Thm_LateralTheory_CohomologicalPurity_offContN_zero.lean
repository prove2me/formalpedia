-- Prove2me | Theorems.hex_ef.hex_54.Thm_LateralTheory_CohomologicalPurity_offContN_zero
-- name    : LateralTheory.CohomologicalPurity.offContN_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:42.075149+00:00
-- url     : https://prove2.me/theorems/ef5404ae-d7ba-58c5-a096-94b594ad9732
-- title:
--   Cohomological Purity: off Cont N zero
-- statement:
--   The Cohomological Purity construction uses the off Cont N zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L24-L29

import Definitions.hex_c6.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPf
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.offContN_zero (hb : OffContBasic) (a1 : A1) (a4 : A4) (b1 : B1) : OffContN 0 := by sorry
