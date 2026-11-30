-- Prove2me | Theorems.hex_e4.hex_de.Thm_LateralTheory_E_LeafUnitPairGPf_LeafUnitPairG_of
-- name    : LateralTheory.E.LeafUnitPairGPf.LeafUnitPairG_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:06.779134+00:00
-- url     : https://prove2.me/theorems/e4de36a2-53b7-5dab-8740-a9b491eeca75
-- title:
--   Leaf Unit Pair GPf: Leaf Unit Pair G of
-- statement:
--   The Leaf Unit Pair GPf construction uses the Leaf Unit Pair G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitPairGPf.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitPairGPf.lean#L24-L29

import Definitions.hex_0b.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairPf
import Definitions.hex_30.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairGPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitPairGPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf LateralTheory.E.LeafUnitPairPf

theorem LateralTheory.E.LeafUnitPairGPf.LeafUnitPairG_of (hact : LeafUnitAct) (hext : LeafPairExt) : LeafUnitPairG := by sorry
