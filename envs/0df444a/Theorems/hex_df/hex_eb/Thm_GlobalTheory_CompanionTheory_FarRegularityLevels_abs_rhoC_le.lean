-- Prove2me | Theorems.hex_df.hex_eb.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_abs_rhoC_le
-- name    : GlobalTheory.CompanionTheory.FarRegularityLevels.abs_rhoC_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:42.08925+00:00
-- url     : https://prove2.me/theorems/dfeba2ca-9a8d-5de3-b8fa-31399ce4dd9c
-- title:
--   Far Regularity Levels: abs rho C le
-- statement:
--   The Far Regularity Levels construction uses the abs rho C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean#L42-L56

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarRegularityLevels
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (rhoC rhoN lowK nsq vNormSq)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.FarRegularityLevels.abs_rhoC_le (ε : Fin n → Bool) (a : Fin n) : |rhoC ε a| ≤ n := by sorry
