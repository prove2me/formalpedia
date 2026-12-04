-- Prove2me | Theorems.hex_df.hex_26.Thm_GlobalTheory_CompanionTheory_RgExhUnit_etr_two_eq_cas
-- name    : GlobalTheory.CompanionTheory.RgExhUnit.etr_two_eq_cas
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:05:17.61156+00:00
-- url     : https://prove2.me/theorems/df26733b-9377-59d8-a53e-6304868d8730
-- title:
--   Rg Exh Unit: etr two eq cas
-- statement:
--   The Rg Exh Unit construction uses the etr two eq cas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CasApplyOfScalChar.lean#L12-L13

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_23.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TraceElementsActByGelfandValues
import Definitions.hex_2e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfValTwoEqCvalR
import Definitions.hex_e4.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasApplyOfScalChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest Cas etr epow)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhUnit

theorem GlobalTheory.CompanionTheory.RgExhUnit.etr_two_eq_cas {A : Type*} [Ring A] {n : ℕ} (E : Fin n → Fin n → A) : etr E 2 = Cas E := by sorry
