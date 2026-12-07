-- Prove2me | Theorems.hex_f7.hex_5a.Thm_GlobalTheory_CompanionTheory_ConverseGL3NF_setIntegral_char_eq_zero
-- name    : GlobalTheory.CompanionTheory.ConverseGL3NF.setIntegral_char_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:23.281203+00:00
-- url     : https://prove2.me/theorems/f75a3dc8-c63f-5c26-be7f-6e30ba86e731
-- title:
--   Converse GL3 NF: set Integral char eq zero
-- statement:
--   The Converse GL3 NF construction uses the set Integral char eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L40-L44

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
import Theorems.hex_61.hex_df.Thm_GroundTheory_Global_setIntegral_char_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]

theorem GlobalTheory.CompanionTheory.ConverseGL3NF.setIntegral_char_eq_zero {ι : Type*} [Fintype ι] {ξ : ι → K} (h : ξ ≠ 0) :
    ∫ y in vecDomain K ι, (adelicChar K (pair ξ y) : ℂ) ∂vecMeasure K ι = 0 := by sorry
