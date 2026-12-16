-- Prove2me | Theorems.hex_e2.hex_af.Thm_GlobalTheory_CompanionTheory_RenumDS_continuous_unitsRen
-- name    : GlobalTheory.CompanionTheory.RenumDS.continuous_unitsRen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:10:12.850187+00:00
-- url     : https://prove2.me/theorems/e2afdc91-64ea-54df-8806-a8fda69ca691
-- title:
--   Renum DS: continuous units Ren
-- statement:
--   The Renum DS construction uses the continuous units Ren property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L241-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ContinuousUnitsRenSymm.lean#L241-L251

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
open MeasureTheory
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RenumDS.continuous_unitsRen (r : Equiv.Perm (Fin n)) : Continuous (unitsRen r) := by sorry
