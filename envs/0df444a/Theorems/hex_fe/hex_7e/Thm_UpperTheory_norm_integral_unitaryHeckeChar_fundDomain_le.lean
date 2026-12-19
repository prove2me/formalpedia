-- Prove2me | Theorems.hex_fe.hex_7e.Thm_UpperTheory_norm_integral_unitaryHeckeChar_fundDomain_le
-- name    : UpperTheory.norm_integral_unitaryHeckeChar_fundDomain_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:59:45.631187+00:00
-- url     : https://prove2.me/theorems/fe7e0d4c-782e-5ac7-88ae-89418797f42d
-- title:
--   Upper Theory: norm integral unitary Hecke Char fund Domain le
-- statement:
--   The Upper Theory construction uses the norm integral unitary Hecke Char fund Domain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/NormIntegralUnitaryHeckeCharFundDomainLe.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/NormIntegralUnitaryHeckeCharFundDomainLe.lean#L10-L31

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_bf.hex_60.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormIntegralUnitaryHeckeCharFundDomainLe
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.norm_integral_unitaryHeckeChar_fundDomain_le :
    ∀ (M : Meas ℚ) (U : UMeas) (χ : HChar ℚ) (f : IdeleGroup ℚ → G1 ℚ → ℂ) (B : ℝ), (∀ a, ‖((χ.1 a : ℂˣ) : ℂ)‖ = 1) → Measurable (Function.uncurry f) →
        (∀ u ∈ UU, ∀ g, ‖f u g‖ ≤ B) →
        (∀ u ∈ UU, IntegrableOn (f u) M.D M.μ) ∧ Integrable (fun u => ((χ.1 u : ℂˣ) : ℂ) * ∫ g in M.D, f u g ∂M.μ) U.υ ∧
          ‖∫ u, ((χ.1 u : ℂˣ) : ℂ) * ∫ g in M.D, f u g ∂M.μ ∂U.υ‖ ≤ B * M.μ.real M.D := by sorry
