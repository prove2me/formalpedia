-- Prove2me | Theorems.hex_e0.hex_f3.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_setIntegral_vecDomain
-- name    : GroundTheory.Automorphic.FourierWhittaker.continuous_setIntegral_vecDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:38.618173+00:00
-- url     : https://prove2.me/theorems/e0f3c202-0504-53a6-98c2-ff25236c0df0
-- title:
--   Fourier Whittaker: continuous set Integral vec Domain
-- statement:
--   The Fourier Whittaker construction uses the continuous set Integral vec Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L18-L34

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.continuous_setIntegral_vecDomain {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [FirstCountableTopology X]
    {H : X → (ι → 𝔸[K]) → ℂ} (hH : Continuous (Function.uncurry H)) :
    Continuous fun x => ∫ y in vecDomain K ι, H x y ∂vecMeasure K ι := by sorry
