-- Prove2me | Theorems.hex_eb.hex_41.Thm_P2M_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_mul_base__106ba05451c7
-- name    : P2M_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_mul_base__106ba05451c7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:42.451258+00:00
-- url     : https://prove2.me/theorems/eb41af21-8607-54bd-906b-edb5ce4aacd9
-- title:
--   P2 M Global Theory Companion Theory Weil Siegel Stage Abs lintegral mul base  106ba05451c7: P2 M Global Theory Companion Theory Weil Siegel Stage Abs lintegral mul base  106ba05451c7
-- statement:
--   The P2 M Global Theory Companion Theory Weil Siegel Stage Abs lintegral mul base  106ba05451c7 construction uses the P2 M Global Theory Companion Theory Weil Siegel Stage Abs lintegral mul base  106ba05451c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L90-L104

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
open Set Filter
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (IsFibreFamily)

theorem P2M_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_mul_base__106ba05451c7 {D H Y : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {δ : Measure D} {ν : Measure H}
    {f : D → Y} {ι : H → Y} {q : D → H} {U : Set D} {m : H → Measure D} (hUo : IsOpen U)
    (hq : Continuous q) (hι : Function.Injective ι) (hf : ∀ v, f v = ι (q v))
    (h : IsFibreFamily δ f ι U ν univ m) {φ : D → ℝ≥0∞} (hφ : Measurable φ)
    (h0 : ∀ v, v ∉ U → φ v = 0) {F : H → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Y, φ Y * F (q Y) ∂δ = ∫⁻ Z, F Z * ∫⁻ Y, φ Y ∂(m Z) ∂ν := by sorry

alias «GlobalTheory».«CompanionTheory».«WeilSiegel».«StageAbs».«lintegral_mul_base'» := P2M_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_mul_base__106ba05451c7
