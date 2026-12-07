-- Prove2me | Theorems.hex_ef.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitScale_cK_tmul_mul__fef2fb0bb7e9
-- name    : P2M_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitScale_cK_tmul_mul__fef2fb0bb7e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:49.16637+00:00
-- url     : https://prove2.me/theorems/ef9c9fa0-0c07-5ee4-9324-19088c5c4f93
-- title:
--   P2 M Global Theory Companion Theory SW Rank One Siegel Weil Unit Scale c K tmul mul  fef2fb0bb7e9: P2 M Global Theory Companion Theory SW Rank One Siegel Weil Unit Scale c K tmul mul  fef2fb0bb7e9
-- statement:
--   The P2 M Global Theory Companion Theory SW Rank One Siegel Weil Unit Scale c K tmul mul  fef2fb0bb7e9 construction uses the P2 M Global Theory Companion Theory SW Rank One Siegel Weil Unit Scale c K tmul mul  fef2fb0bb7e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarScalingTensorUnits.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarScalingTensorUnits.lean#L25-L30

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_57.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorConjugationCancel
import Definitions.hex_1d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnits
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitScale
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] {d : ℕ}
  (b : Module.Basis (Fin d) F E)

theorem P2M_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitScale_cK_tmul_mul__fef2fb0bb7e9 (r : R) (y : R ⊗[F] E) (k : Fin d) :
    cK R b ((r ⊗ₜ[F] (1 : E)) * y) k = r * cK R b y k := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«RankOneSiegelWeil».«UnitScale».«cK_tmul_mul'» := P2M_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitScale_cK_tmul_mul__fef2fb0bb7e9
