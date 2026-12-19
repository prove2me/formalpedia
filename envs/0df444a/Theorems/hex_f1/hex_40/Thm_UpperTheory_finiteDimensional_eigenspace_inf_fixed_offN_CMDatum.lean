-- Prove2me | Theorems.hex_f1.hex_40.Thm_UpperTheory_finiteDimensional_eigenspace_inf_fixed_offN_CMDatum
-- name    : UpperTheory.finiteDimensional_eigenspace_inf_fixed_offN_CMDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:19:20.851375+00:00
-- url     : https://prove2.me/theorems/f1403be0-f12d-5269-9e7e-ec16ab7b0ad6
-- title:
--   Upper Theory: finite Dimensional eigenspace inf fixed off N CMDatum
-- statement:
--   The Upper Theory construction uses the finite Dimensional eigenspace inf fixed off N CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalEigenspaceInfFixedOffNCMDatum.lean#L85-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalEigenspaceInfFixedOffNCMDatum.lean#L85-L157

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_a3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensOp
import Definitions.hex_69.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigAdm
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CompatEx
import Definitions.hex_3b.hex_3c.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalEigenspaceInfFixedOffNCMDatum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace

theorem UpperTheory.finiteDimensional_eigenspace_inf_fixed_offN_CMDatum :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
        (ν : Measure (archGroup E n)) [ν.IsHaarMeasure] (a : TI E n) (q : Pl F) (w₀ : PlacesOver E q) (T : Ty σ n q w₀)
        (V : Submodule ℂ (LL μ)), IsSummand μ V → (∀ v ∈ nsS T, ∀ u : PlacesOver E v, u = T.mk' v) → ∀ x : ℝ, x ≠ 0 →
          IsClosed (eigIn (V ⊓ offN μ T) (Oinf μ ν a) x : Set (LL μ)) ∧
          (∀ v ∈ nsS T, ∀ g, ∀ f ∈ eigIn (V ⊓ offN μ T) (Oinf μ ν a) x, rhoL μ (T.mk' v).1 g f ∈ eigIn (V ⊓ offN μ T) (Oinf μ ν a) x) ∧
          ∀ (r : ℕ) (p : Fin r → Pl F), Function.Injective p → (∀ v, v ∈ nsS T ↔ v ∈ Set.range p) →
          ∀ U : ∀ i, Subgroup (Gw n (T.mk' (p i)).1), (∀ i, CO (U i)) →
            FiniteDimensional ℂ ↥(eigIn (V ⊓ offN μ T) (Oinf μ ν a) x ⊓ ⨅ i, fixL μ (T.mk' (p i)).1 (U i)) := by sorry
