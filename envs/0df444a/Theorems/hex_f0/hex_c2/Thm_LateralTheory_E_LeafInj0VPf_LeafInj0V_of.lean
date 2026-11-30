-- Prove2me | Theorems.hex_f0.hex_c2.Thm_LateralTheory_E_LeafInj0VPf_LeafInj0V_of
-- name    : LateralTheory.E.LeafInj0VPf.LeafInj0V_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:10.716135+00:00
-- url     : https://prove2.me/theorems/f0c266ad-d12f-42a7-8543-47752fc77cd9
-- title:
--   Leaf Inj0 VPf: Leaf Inj0 V of
-- statement:
--   The Leaf Inj0 VPf construction uses the Leaf Inj0 V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelativeCohomologyForgetInjectiveDegreeZeroOfSub.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelativeCohomologyForgetInjectiveDegreeZeroOfSub.lean#L134-L135

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_ec.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_RelativeCohomologyForgetInjectiveDegreeZeroOfSub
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0VPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf

theorem LateralTheory.E.LeafInj0VPf.LeafInj0V_of (hP : LeafSHPt) : LeafInj0V := by sorry
