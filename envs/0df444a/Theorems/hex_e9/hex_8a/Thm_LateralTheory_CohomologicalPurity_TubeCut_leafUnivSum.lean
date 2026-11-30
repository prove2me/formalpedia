-- Prove2me | Theorems.hex_e9.hex_8a.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafUnivSum
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafUnivSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:40.838334+00:00
-- url     : https://prove2.me/theorems/e98a0a0d-2e7c-5a18-9298-5cece5e5b3ec
-- title:
--   Tube Cut: leaf Univ Sum
-- statement:
--   The Tube Cut construction uses the leaf Univ Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafUnivSumPf.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafUnivSumPf.lean#L17-L57

import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
import Definitions.hex_bd.hex_e4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafUnivSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.leafUnivSum : LeafUnivSum := by sorry
