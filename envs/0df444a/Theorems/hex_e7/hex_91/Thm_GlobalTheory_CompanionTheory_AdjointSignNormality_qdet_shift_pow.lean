-- Prove2me | Theorems.hex_e7.hex_91.Thm_GlobalTheory_CompanionTheory_AdjointSignNormality_qdet_shift_pow
-- name    : GlobalTheory.CompanionTheory.AdjointSignNormality.qdet_shift_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:12:19.93264+00:00
-- url     : https://prove2.me/theorems/e791fdbd-9d70-5574-bbb4-abd3dee76d0e
-- title:
--   Adjoint Sign Normality: qdet shift pow
-- statement:
--   The Adjoint Sign Normality construction uses the qdet shift pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfSeparatingSmoothL2Maps.lean#L88-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfSeparatingSmoothL2Maps.lean#L88-L105

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_12.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AnyAdj
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_25.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfSeparatingSmoothL2Maps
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjointSignNormality
open CompanionTheory.RgExh CompanionTheory.RgExh.Fin ReciprocityTheory.ChartRestriction.DS
open Formalism.REAL (GlRel qdet)
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem GlobalTheory.CompanionTheory.AdjointSignNormality.qdet_shift_pow {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} (hE : GlRel E)
    (hU : IsInfUnitary ε E) (w s : ℂ) (k : ℕ) (y : M)
    (h : ((qdet E w - s • (1 : Module.End ℂ M)) ^ k) y = 0) : (qdet E w - s • (1 : Module.End ℂ M)) y = 0 := by sorry
