-- Prove2me | Theorems.hex_ff.hex_0e.Thm_GlobalTheory_ConeSliceMeas_meas_of_weak
-- name    : GlobalTheory.ConeSliceMeas.meas_of_weak
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:47:23.033594+00:00
-- url     : https://prove2.me/theorems/ff0ea038-45d4-5ad2-b619-53c78e86f025
-- title:
--   Cone Slice Meas: meas of weak
-- statement:
--   The Cone Slice Meas construction uses the meas of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseATwo.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseATwo.lean#L115-L140

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseA
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseATwo
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSliceMeas
open GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConeSliceMeas.meas_of_weak {D A L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [Group A]
    [TopologicalSpace A] [MeasurableSpace A] (_ : BorelSpace A) (hA₁ : SecondCountableTopology A)
    (hA₂ : TopologicalSpace.MetrizableSpace A) [TopologicalSpace L] [MeasurableSpace L] (_ : BorelSpace L)
    (hL₁ : SecondCountableTopology L) (K : Subgroup A) (μK : Measure K) (μ : Measure L) (_ : SFinite μ)
    (f : A → L → SchwartzMap D ℂ) (hA : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) l, Continuous fun k => T (f k l))
    (hL : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) k, Continuous fun l => T (f k l)) {c c' : L → ℂ} (hc : Continuous c)
    (hc' : Continuous c') {u : A → L → D → ℂ} (hu : ∀ k l s, f k l s = u k l s) :
    (∀ (m : ℕ) (t : D) (k : K), AEStronglyMeasurable (fun l => iteratedFDeriv ℝ m (fun s => u k.1 l s * c l * c' l) t) μ) ∧
      ∀ (m : ℕ) (t : D), AEStronglyMeasurable
        (fun k : K => ∫ l, iteratedFDeriv ℝ m (fun s => u k.1 l s * c l * c' l) t ∂μ) μK := by sorry
