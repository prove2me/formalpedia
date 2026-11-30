-- Prove2me | Theorems.hex_f5.hex_0d.Thm_GroundTheory_Automorphic_FourierWhittaker_infEmb_mul_eq
-- name    : GroundTheory.Automorphic.FourierWhittaker.infEmb_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:41:01.250021+00:00
-- url     : https://prove2.me/theorems/f50d18cf-4e37-522f-aa4e-e3c40f36d616
-- title:
--   Fourier Whittaker: inf Emb mul eq
-- statement:
--   The Fourier Whittaker construction uses the inf Emb mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L237-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L237-L244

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

theorem GroundTheory.Automorphic.FourierWhittaker.infEmb_mul_eq (g : AdelicGLn.AdelicGL K n) (X : archGroup K n) :
    infEmb K n X * g = g * infEmb K n ((archPt g)⁻¹ * X * archPt g) := by sorry
