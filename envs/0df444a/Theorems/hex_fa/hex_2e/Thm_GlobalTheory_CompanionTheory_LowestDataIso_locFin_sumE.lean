-- Prove2me | Theorems.hex_fa.hex_2e.Thm_GlobalTheory_CompanionTheory_LowestDataIso_locFin_sumE
-- name    : GlobalTheory.CompanionTheory.LowestDataIso.locFin_sumE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:43.101172+00:00
-- url     : https://prove2.me/theorems/fa2eb5a4-2897-5a79-82c9-54f2a5d36366
-- title:
--   Lowest Data Iso: loc Fin sum E
-- statement:
--   The Lowest Data Iso construction uses the loc Fin sum E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsIsoOfHighest.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsIsoOfHighest.lean#L67-L77

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_9e.hex_96.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOnePOf
import Definitions.hex_7b.hex_87.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsIsoOfHighest
import Theorems.hex_57.hex_68.Thm_CompanionTheory_D_LK_cyc_stab
import Theorems.hex_4b.hex_be.Thm_CompanionTheory_D_LK_hMultAlg
import Theorems.hex_31.hex_92.Thm_CompanionTheory_D_LK_mem_cyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LowestDataIso
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (lowK)
open CompanionTheory.D.DSIC (KUnit KStab)
open CompanionTheory.D.LK (LocFin IsMin Cyc mem_cyc cyc_stab hMultAlg)
variable {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
variable {E : Fin n → Fin n → Module.End ℂ V} {E' : Fin n → Fin n → Module.End ℂ V'}

theorem GlobalTheory.CompanionTheory.LowestDataIso.locFin_sumE {ε : Fin n → Bool} (hF : LocFin ε E) (hF' : LocFin ε E') : LocFin ε (sumE E E') := by sorry
