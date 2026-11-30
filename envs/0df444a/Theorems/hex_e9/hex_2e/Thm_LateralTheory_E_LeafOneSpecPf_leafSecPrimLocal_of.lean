-- Prove2me | Theorems.hex_e9.hex_2e.Thm_LateralTheory_E_LeafOneSpecPf_leafSecPrimLocal_of
-- name    : LateralTheory.E.LeafOneSpecPf.leafSecPrimLocal_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:08.619128+00:00
-- url     : https://prove2.me/theorems/e92e8704-dfb2-5a4d-bed2-eb374da31af1
-- title:
--   Leaf One Spec Pf: leaf Sec Prim Local of
-- statement:
--   The Leaf One Spec Pf construction uses the leaf Sec Prim Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneSpecPf.lean#L68-L71

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneSpecPf
open LateralTheory.E.CupProductRingLaws

theorem LateralTheory.E.LeafOneSpecPf.leafSecPrimLocal_of (hP : LeafPrimCover) : LeafSecPrimLocal := by sorry
