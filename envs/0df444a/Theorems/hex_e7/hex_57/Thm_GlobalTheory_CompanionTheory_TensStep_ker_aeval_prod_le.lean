-- Prove2me | Theorems.hex_e7.hex_57.Thm_GlobalTheory_CompanionTheory_TensStep_ker_aeval_prod_le
-- name    : GlobalTheory.CompanionTheory.TensStep.ker_aeval_prod_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:11:56.959662+00:00
-- url     : https://prove2.me/theorems/e757137a-b46c-5086-ba38-3002c9a80f98
-- title:
--   Tens Step: ker aeval prod le
-- statement:
--   The Tens Step construction uses the ker aeval prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L103-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L103-L124

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensStep.ker_aeval_prod_le (T : Module.End ℂ W) (S : Finset ℂ) (L : ℕ) :
    LinearMap.ker (aeval T (∏ z ∈ S, (X - C z) ^ L)) ≤ ⨆ z ∈ S, T.maxGenEigenspace z := by sorry
