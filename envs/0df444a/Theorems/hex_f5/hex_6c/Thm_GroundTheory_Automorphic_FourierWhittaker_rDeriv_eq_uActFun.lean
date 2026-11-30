-- Prove2me | Theorems.hex_f5.hex_6c.Thm_GroundTheory_Automorphic_FourierWhittaker_rDeriv_eq_uActFun
-- name    : GroundTheory.Automorphic.FourierWhittaker.rDeriv_eq_uActFun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:41:01.336126+00:00
-- url     : https://prove2.me/theorems/f56c2e72-ca47-59eb-982f-471904ea4419
-- title:
--   Fourier Whittaker: r Deriv eq u Act Fun
-- statement:
--   The Fourier Whittaker construction uses the r Deriv eq u Act Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L57-L63

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.FourierWhittaker.rDeriv_eq_uActFun (Y : archLie K n) {ϕ : AdelicGLn.AdelicGL K n → ℂ}
    (hϕ : IsArchSmooth ϕ) :
    rDeriv Y ϕ = uActFun (UniversalEnvelopingAlgebra.ι ℝ ((isExpLieAlgebra K n).toLie Y))
      ⟨ϕ, hϕ⟩ := by sorry
