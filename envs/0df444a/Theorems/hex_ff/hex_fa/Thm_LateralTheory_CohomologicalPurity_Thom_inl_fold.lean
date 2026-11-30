-- Prove2me | Theorems.hex_ff.hex_fa.Thm_LateralTheory_CohomologicalPurity_Thom_inl_fold
-- name    : LateralTheory.CohomologicalPurity.Thom.inl_fold
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:32:29.769611+00:00
-- url     : https://prove2.me/theorems/fffaac8c-5a77-502c-954e-7bcd6ce9256f
-- title:
--   Thom: inl fold
-- statement:
--   The Thom construction uses the inl fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafThomCut.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafThomCut.lean#L54-L54

import Definitions.hex_97.hex_af.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCutDef
import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.inl_fold (P : Arrow Spc) : dbl.inl P ≫ dbl.fold P = 𝟙 _ := by sorry
