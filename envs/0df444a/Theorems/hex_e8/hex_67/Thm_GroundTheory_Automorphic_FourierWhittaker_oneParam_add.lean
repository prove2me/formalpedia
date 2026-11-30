-- Prove2me | Theorems.hex_e8.hex_67.Thm_GroundTheory_Automorphic_FourierWhittaker_oneParam_add
-- name    : GroundTheory.Automorphic.FourierWhittaker.oneParam_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:42:37.024583+00:00
-- url     : https://prove2.me/theorems/e86761a2-9d5b-4455-902f-e66c9a46b416
-- title:
--   Fourier Whittaker: one Param add
-- statement:
--   The Fourier Whittaker construction uses the one Param add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L89-L97

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.oneParam_add (Y : archLie K n) (s r : ℝ) :
    oneParam Y (s + r) = oneParam Y s * oneParam Y r := by sorry
