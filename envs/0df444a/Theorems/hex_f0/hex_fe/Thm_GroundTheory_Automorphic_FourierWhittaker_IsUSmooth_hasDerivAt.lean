-- Prove2me | Theorems.hex_f0.hex_fe.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_hasDerivAt
-- name    : GroundTheory.Automorphic.FourierWhittaker.IsUSmooth.hasDerivAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:41:00.940388+00:00
-- url     : https://prove2.me/theorems/f0fe0798-08ad-55ee-a573-51e184c5bc99
-- title:
--   Is USmooth: has Deriv At
-- statement:
--   The Is USmooth construction uses the has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L106-L114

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

theorem GroundTheory.Automorphic.FourierWhittaker.IsUSmooth.hasDerivAt {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : IsUSmooth ϕ)
    (Y : archLie K n) (g : AdelicGLn.AdelicGL K n) :
    HasDerivAt (fun s : ℝ => ϕ (g * oneParam Y s)) (rDeriv Y ϕ g) 0 := by sorry
