-- Prove2me | Theorems.hex_f9.hex_f6.Thm_LateralTheory_E_LeafUnitSecPf_Indep_LeafTwGenIndep_of
-- name    : LateralTheory.E.LeafUnitSecPf.Indep.LeafTwGenIndep_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:25.458241+00:00
-- url     : https://prove2.me/theorems/f9f6bfb5-1ca8-59a4-b161-9ac9b6197d59
-- title:
--   Indep: Leaf Tw Gen Indep of
-- statement:
--   The Indep construction uses the Leaf Tw Gen Indep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators/LeafTwGenIndepOf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators/LeafTwGenIndepOf.lean#L20-L26

import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf LateralTheory.E.LeafUnitSecPf.Indep

theorem LateralTheory.E.LeafUnitSecPf.Indep.LeafTwGenIndep_of (hL : LeafPowLocal) : LeafTwGenIndep := by sorry
