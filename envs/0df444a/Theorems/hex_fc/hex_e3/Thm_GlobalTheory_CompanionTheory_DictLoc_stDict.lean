-- Prove2me | Theorems.hex_fc.hex_e3.Thm_GlobalTheory_CompanionTheory_DictLoc_stDict
-- name    : GlobalTheory.CompanionTheory.DictLoc.stDict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:25:05.808712+00:00
-- url     : https://prove2.me/theorems/fce300a6-e6bd-5b79-b44c-6b1dab9875c5
-- title:
--   Dict Loc: st Dict
-- statement:
--   The Dict Loc construction uses the st Dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DictionaryStatement.lean#L159-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DictionaryStatement.lean#L159-L193

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DictLoc
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory.LFun.InertChart

theorem GlobalTheory.CompanionTheory.DictLoc.stDict : CompanionTheory.Rg.Fl.StDict := by sorry
