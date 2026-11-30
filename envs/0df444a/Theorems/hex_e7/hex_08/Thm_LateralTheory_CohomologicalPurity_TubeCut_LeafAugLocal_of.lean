-- Prove2me | Theorems.hex_e7.hex_08.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafAugLocal_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafAugLocal_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:49:54.845371+00:00
-- url     : https://prove2.me/theorems/e70882b0-863b-5e68-b578-522ce2412a65
-- title:
--   Tube Cut: Leaf Aug Local of
-- statement:
--   The Tube Cut construction uses the Leaf Aug Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugLocalPf.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugLocalPf.lean#L40-L42

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafAugLocal_of (h1 : LeafHomLoc) (hs : LeafAugSurj) (hi : LeafAugInj) : LeafAugLocal := by sorry
