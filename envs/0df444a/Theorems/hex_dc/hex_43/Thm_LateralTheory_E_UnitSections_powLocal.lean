-- Prove2me | Theorems.hex_dc.hex_43.Thm_LateralTheory_E_UnitSections_powLocal
-- name    : LateralTheory.E.UnitSections.powLocal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:52.102125+00:00
-- url     : https://prove2.me/theorems/dc4318ca-0f97-5439-904b-f893cde609f9
-- title:
--   Unit Sections: pow Local
-- statement:
--   The Unit Sections construction uses the pow Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitSections.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnitSections.lean#L11-L23

import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_35.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_UnitSections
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
open LateralTheory LateralTheory.E LateralTheory.E.UnitSections

theorem LateralTheory.E.UnitSections.powLocal : LateralTheory.E.LeafUnitSecPf.Indep.LeafPowLocal := by sorry
