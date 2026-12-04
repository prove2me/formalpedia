-- Prove2me | Theorems.hex_e5.hex_98.Thm_GroundTheory_Automorphic_AdelicGLn_isIrreducible_restrictedTensorRep
-- name    : GroundTheory.Automorphic.AdelicGLn.isIrreducible_restrictedTensorRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:41.478979+00:00
-- url     : https://prove2.me/theorems/e5988cd8-a078-5be3-8e8e-85ce9eba9d14
-- title:
--   Adelic GLn: is Irreducible restricted Tensor Rep
-- statement:
--   The Adelic GLn construction uses the is Irreducible restricted Tensor Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GeneralLinearIntegers.lean#L121-L138

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Theorems.hex_2d.hex_b3.Thm_GroundTheory_Automorphic_RestrictedTensor_isIrreducible_restrictedTensorRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable {W : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (W v)} {ξ : ∀ v, W v}

theorem GroundTheory.Automorphic.AdelicGLn.isIrreducible_restrictedTensorRep (hπ : ∀ v, IsAdmissible (π v))
    (hirr : ∀ v, (π v).IsIrreducible)
    (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (GLnLocal.integralGL (v.adicCompletion K) n))
    (hξ0 : ∀ᶠ v in cofinite, ξ v ≠ 0) :
    (adelicTensorRep π ξ hξ).IsIrreducible := by sorry
