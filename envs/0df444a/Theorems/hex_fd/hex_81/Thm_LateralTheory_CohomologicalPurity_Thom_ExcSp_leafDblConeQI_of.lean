-- Prove2me | Theorems.hex_fd.hex_81.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafDblConeQI_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafDblConeQI_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:42.54577+00:00
-- url     : https://prove2.me/theorems/fd812f6e-3ec9-522a-b142-dfc9f6e10752
-- title:
--   Exc Sp: leaf Dbl Cone QI of
-- statement:
--   The Exc Sp construction uses the leaf Dbl Cone QI of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L56-L61

import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Pretriangulated
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafDblConeQI_of (hC : LeafConeCok) (hK : LeafDblCok) : LeafDblConeQI := by sorry
