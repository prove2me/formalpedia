-- Prove2me | Theorems.hex_ea.hex_9a.Thm_CompanionTheory_RgDs_K_rr_adC_mul
-- name    : CompanionTheory.RgDs.K.rr_adC_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:00:20.252144+00:00
-- url     : https://prove2.me/theorems/ea9a0389-d048-5e04-853b-d7cb4586d7d7
-- title:
--   K: rr ad C mul
-- statement:
--   The K construction uses the rr ad C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/RhoRepresentations/RhoRep.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/RhoRepresentations/RhoRep.lean#L27-L31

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

theorem CompanionTheory.RgDs.K.rr_adC_mul (A B : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin n) :
    adC (A * B) p q = ∑ r : Fin n × Fin n, adC B p r * adC A r q := by sorry
