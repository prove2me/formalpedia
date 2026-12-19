-- Prove2me | Theorems.hex_e2.hex_2f.Thm_UpperTheory_eq_sl2Rat_mul_of_gl2Rat_smul_adelicSL2IdeleMap_eq
-- name    : UpperTheory.eq_sl2Rat_mul_of_gl2Rat_smul_adelicSL2IdeleMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:08:39.811728+00:00
-- url     : https://prove2.me/theorems/e22f79b1-4205-537b-b148-388c7ad90cca
-- title:
--   Upper Theory: eq sl2 Rat mul of gl2 Rat smul adelic SL2 Idele Map eq
-- statement:
--   The Upper Theory construction uses the eq sl2 Rat mul of gl2 Rat smul adelic SL2 Idele Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq.lean#L33-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq.lean#L33-L73

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
import Definitions.hex_e6.hex_54.Def_Development_AutomorphicArithmetic_AdelicSL2_EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb
open scoped Classical ENNReal NNReal

theorem UpperTheory.eq_sl2Rat_mul_of_gl2Rat_smul_adelicSL2IdeleMap_eq :
    ∀ (γ : Ga) (p q : G1 ℚ × US), γ • pm p = pm q → q.2 = p.2 ∧ ∃ s : SpecialLinearGroup (Fin 2) ℚ, q.1 = ratS ℚ s * p.1 ∧ ((γ : GG) : GL (Fin 2) (A ℚ)) = gl (ratS ℚ s) := by sorry
