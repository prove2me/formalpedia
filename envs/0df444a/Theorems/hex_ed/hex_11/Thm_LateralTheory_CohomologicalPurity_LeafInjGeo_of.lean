-- Prove2me | Theorems.hex_ed.hex_11.Thm_LateralTheory_CohomologicalPurity_LeafInjGeo_of
-- name    : LateralTheory.CohomologicalPurity.LeafInjGeo_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:35.583408+00:00
-- url     : https://prove2.me/theorems/ed11c4ee-6ea7-5016-9f22-de9668782f84
-- title:
--   Cohomological Purity: Leaf Inj Geo of
-- statement:
--   The Cohomological Purity construction uses the Leaf Inj Geo of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L41-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L41-L82

import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.LeafInjGeo_of : LeafInjGeo := by sorry
