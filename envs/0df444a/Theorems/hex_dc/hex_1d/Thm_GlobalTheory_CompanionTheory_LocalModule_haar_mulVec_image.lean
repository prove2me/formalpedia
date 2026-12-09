-- Prove2me | Theorems.hex_dc.hex_1d.Thm_GlobalTheory_CompanionTheory_LocalModule_haar_mulVec_image
-- name    : GlobalTheory.CompanionTheory.LocalModule.haar_mulVec_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:03:28.072495+00:00
-- url     : https://prove2.me/theorems/dc1d872f-3a7c-505b-ba29-55c1320c473e
-- title:
--   Local Module: haar mul Vec image
-- statement:
--   The Local Module construction uses the haar mul Vec image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarImageGLScaling.lean#L53-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarImageGLScaling.lean#L53-L79

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_10.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarImageGLScaling
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalModule
open IsDedekindDomain NumberField
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
local notation "Rv" => HeckeCharacterZeroLocus.SiegelWeilU.Fv F v
local notation "Av" => (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)

theorem GlobalTheory.CompanionTheory.LocalModule.haar_mulVec_image (lam : Measure (Fin n → Av)) [lam.IsAddHaarMeasure] (g : GL (Fin n) Av)
    (S : Set (Fin n → Av)) :
    lam ((fun x => g.1.mulVec x) '' S) =
      (absEv F E v (Matrix.GeneralLinearGroup.det g) : ℝ≥0∞) * lam S := by sorry
