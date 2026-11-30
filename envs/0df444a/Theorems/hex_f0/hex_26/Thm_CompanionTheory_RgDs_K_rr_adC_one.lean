-- Prove2me | Theorems.hex_f0.hex_26.Thm_CompanionTheory_RgDs_K_rr_adC_one
-- name    : CompanionTheory.RgDs.K.rr_adC_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:00:17.814428+00:00
-- url     : https://prove2.me/theorems/f0269298-9311-5f7c-9127-64115160027a
-- title:
--   K: rr ad C one
-- statement:
--   The K construction uses the rr ad C one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/RhoRepresentations/RhoRep.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/RhoRepresentations/RhoRep.lean#L21-L25

import Definitions.hex_78.hex_d9.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_EquivariantSections_EquivSection
import Definitions.hex_e8.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_RhoRepresentations_RhoRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.K
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem CompanionTheory.RgDs.K.rr_adC_one (p q : Fin n × Fin n) : adC (1 : Matrix (Fin n) (Fin n) ℂ) p q = if p = q then 1 else 0 := by sorry
