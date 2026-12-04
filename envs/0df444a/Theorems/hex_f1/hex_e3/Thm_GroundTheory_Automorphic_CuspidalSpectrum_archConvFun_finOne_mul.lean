-- Prove2me | Theorems.hex_f1.hex_e3.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConvFun_finOne_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archConvFun_finOne_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:42.160792+00:00
-- url     : https://prove2.me/theorems/f1e30836-4086-51c2-bf9e-4391351c9f5d
-- title:
--   Cuspidal Spectrum: arch Conv Fun fin One mul
-- statement:
--   The Cuspidal Spectrum construction uses the arch Conv Fun fin One mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L189-L196

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.archConvFun_finOne_mul (g : normOneGL K n → ℂ) (u : AdelicGLn.integralFiniteGL K n)
    (hg : ∀ x, g (finOne K n u * x) = g x) (x : normOneGL K n) :
    archConvFun ν β g (finOne K n u * x) = archConvFun ν β g x := by sorry
