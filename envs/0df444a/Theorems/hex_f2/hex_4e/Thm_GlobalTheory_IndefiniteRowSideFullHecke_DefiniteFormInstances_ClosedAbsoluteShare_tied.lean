-- Prove2me | Theorems.hex_f2.hex_4e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteFormInstances_ClosedAbsoluteShare_tied
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances.ClosedAbsoluteShare.tied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:38:53.708159+00:00
-- url     : https://prove2.me/theorems/f24ee5ab-ecd0-55aa-bfa3-9bea40c0a056
-- title:
--   Closed Absolute Share: tied
-- statement:
--   The Closed Absolute Share construction uses the tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/DefiniteFormInstances.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/DefiniteFormInstances.lean#L100-L104

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances.ClosedAbsoluteShare.tied {𝒞 : FamClass} (h : ClosedAbsoluteShare 𝒞) : ClosedFamilySpectrumCondition 𝒞 := by sorry
