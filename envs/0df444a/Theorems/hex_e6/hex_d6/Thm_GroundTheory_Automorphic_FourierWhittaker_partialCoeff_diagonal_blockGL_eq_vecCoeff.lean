-- Prove2me | Theorems.hex_e6.hex_d6.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_diagonal_blockGL_eq_vecCoeff
-- name    : GroundTheory.Automorphic.FourierWhittaker.partialCoeff_diagonal_blockGL_eq_vecCoeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:37.644129+00:00
-- url     : https://prove2.me/theorems/e6d65452-5a3a-4d03-9ace-c1772d57946f
-- title:
--   Fourier Whittaker: partial Coeff diagonal block GL eq vec Coeff
-- statement:
--   The Fourier Whittaker construction uses the partial Coeff diagonal block GL eq vec Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L252-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L252-L259

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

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
variable {n : ℕ}
open AutomorphicForm

theorem GroundTheory.Automorphic.FourierWhittaker.partialCoeff_diagonal_blockGL_eq_vecCoeff {ϕ : AdelicGLn.AdelicGL K n → ℂ}
    (hϕ : IsLeftInvariant ϕ) {k : ℕ} (hk : k < n) (γ : GL (Fin k) K) (g : AdelicGLn.AdelicGL K n) :
    partialCoeff ϕ k (AdelicGLn.diagonal K n (blockGL hk.le γ) * g) =
      vecCoeff (fun y => partialCoeff ϕ (k + 1) (colGL k y * g))
        (Matrix.vecMul (lastVec k) (γ : Matrix (Fin k) (Fin k) K)) := by sorry
