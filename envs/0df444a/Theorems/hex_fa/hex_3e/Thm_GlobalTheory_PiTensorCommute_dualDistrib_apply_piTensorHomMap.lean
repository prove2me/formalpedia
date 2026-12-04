-- Prove2me | Theorems.hex_fa.hex_3e.Thm_GlobalTheory_PiTensorCommute_dualDistrib_apply_piTensorHomMap
-- name    : GlobalTheory.PiTensorCommute.dualDistrib_apply_piTensorHomMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:30:23.130954+00:00
-- url     : https://prove2.me/theorems/fa3e0fc5-1608-5656-93cf-a229d96275da
-- title:
--   Pi Tensor Commute: dual Distrib apply pi Tensor Hom Map
-- statement:
--   The Pi Tensor Commute construction uses the dual Distrib apply pi Tensor Hom Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L45-L53

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiTensorCommute
open Module
variable {ι : Type} [Fintype ι]
variable {V W : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]

theorem GlobalTheory.PiTensorCommute.dualDistrib_apply_piTensorHomMap (φ : ∀ σ, Module.Dual ℂ (W σ)) (v : ∀ σ, V σ)
    (z : PiTensorProduct ℂ (fun σ => V σ →ₗ[ℂ] W σ)) :
    PiTensorProduct.dualDistrib
        (PiTensorProduct.tprod ℂ fun σ => φ σ ∘ₗ LinearMap.applyₗ (v σ)) z =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ φ)
        (PiTensorProduct.piTensorHomMap z (PiTensorProduct.tprod ℂ v)) := by sorry
