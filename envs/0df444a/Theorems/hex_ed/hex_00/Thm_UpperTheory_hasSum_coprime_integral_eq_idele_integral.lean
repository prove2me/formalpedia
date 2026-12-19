-- Prove2me | Theorems.hex_ed.hex_00.Thm_UpperTheory_hasSum_coprime_integral_eq_idele_integral
-- name    : UpperTheory.hasSum_coprime_integral_eq_idele_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:37:25.965757+00:00
-- url     : https://prove2.me/theorems/ed001847-231f-50c8-8f52-828ae3a263e3
-- title:
--   Upper Theory: has Sum coprime integral eq idele integral
-- statement:
--   The Upper Theory construction uses the has Sum coprime integral eq idele integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/HasSumCoprimeIntegralEqIdeleIntegral.lean#L233-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/HasSumCoprimeIntegralEqIdeleIntegral.lean#L233-L295

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_RatIdeleAbsRealIdeleNatIdeleUnitIdeles
import Definitions.hex_49.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulReal
import Definitions.hex_64.hex_b9.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeIntegralEqIdeleIntegral
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_3d.hex_ff.Thm_Formalism_L2_DIV_DivisionPackageKernel_pin
import Theorems.hex_7f.hex_29.Thm_Formalism_L2_DIV_EvTie3_pin
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row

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
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
noncomputable section
open UpperTheory.FacI

theorem UpperTheory.hasSum_coprime_integral_eq_idele_integral :
    ∀ (L N : ℕ), 0 < L → ∀ f : IdeleGroup ℚ → ℂ, (∀ τ ∈ TT L, ∀ y : IdeleGroup ℚ, f (y * τ) = f y) →
        (∀ y : IdeleGroup ℚ, f y ≠ 0 → ∃ (n : ℕ) (r : ℝ) (τ : (A ℚ)ˣ), 0 < n ∧ n.Coprime N ∧ r ≠ 0 ∧ τ ∈ TT L ∧ y = iy r * pin n * τ) →
        (∀ n : {n : ℕ // 0 < n ∧ n.Coprime N}, Integrable (fun r : ℝ => f (iy r * pin n) / ((|r| : ℝ) : ℂ))) →
        Summable (fun n : {n : ℕ // 0 < n ∧ n.Coprime N} => ∫ r : ℝ, ‖f (iy r * pin n) / ((|r| : ℝ) : ℂ)‖) →
        HasSum (fun n : {n : ℕ // 0 < n ∧ n.Coprime N} => (cT L : ℂ) * ∫ r : ℝ, f (iy r * pin n) / ((|r| : ℝ) : ℂ)) (∫ y, f y ∂(ideleMeasure ℚ)) := by sorry
