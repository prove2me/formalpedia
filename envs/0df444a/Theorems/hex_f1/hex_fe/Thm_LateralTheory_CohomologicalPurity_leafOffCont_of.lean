-- Prove2me | Theorems.hex_f1.hex_fe.Thm_LateralTheory_CohomologicalPurity_leafOffCont_of
-- name    : LateralTheory.CohomologicalPurity.leafOffCont_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:37.815444+00:00
-- url     : https://prove2.me/theorems/f1fe66f2-651d-508c-b644-afc1ffea8150
-- title:
--   Cohomological Purity: leaf Off Cont of
-- statement:
--   The Cohomological Purity construction uses the leaf Off Cont of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L38-L47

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

theorem LateralTheory.CohomologicalPurity.leafOffCont_of (hb : OffContBasic) (hs : OffContStep) : LeafOffCont := by sorry
