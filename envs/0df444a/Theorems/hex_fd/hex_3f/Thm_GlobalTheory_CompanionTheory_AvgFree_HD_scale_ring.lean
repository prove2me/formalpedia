-- Prove2me | Theorems.hex_fd.hex_3f.Thm_GlobalTheory_CompanionTheory_AvgFree_HD_scale_ring
-- name    : GlobalTheory.CompanionTheory.AvgFree.HD.scale_ring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:05:25.154483+00:00
-- url     : https://prove2.me/theorems/fd3f9372-d117-55d0-a913-04584b71e9b4
-- title:
--   HD: scale ring
-- statement:
--   The HD construction uses the scale ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L297-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L297-L378

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}

theorem GlobalTheory.CompanionTheory.AvgFree.HD.scale_ring (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R] [SecondCountableTopology R]
    [T2Space R] [MeasurableSpace R] [BorelSpace R] {d : ℕ} (b : Module.Basis (Fin d) F E)
    (lam : Measure R) (hlam : lam.IsAddHaarMeasure) (s : (R ⊗[F] E)ˣ) (θ : ℝ≥0)
    (hθ : ∀ Y : Set (R ⊗[F] E), (coordK R b lam) ((fun x => (s : R ⊗[F] E) * x) '' Y) = θ * (coordK R b lam) Y)
    (n : ℕ) (l : Fin n) (Y : Set (HermR R σ n)) (hY : MeasurableSet Y) :
    MeasurableSet (cjPre R σ (dMat R l (s : R ⊗[F] E)) Y) ∧
      (coordHerm R σ b lam n) (cjPre R σ (dMat R l (s : R ⊗[F] E)) Y) =
        ((θ : ℝ≥0∞) ^ n)⁻¹ * (coordHerm R σ b lam n) Y := by sorry
