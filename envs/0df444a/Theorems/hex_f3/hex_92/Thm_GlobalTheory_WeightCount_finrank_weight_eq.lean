-- Prove2me | Theorems.hex_f3.hex_92.Thm_GlobalTheory_WeightCount_finrank_weight_eq
-- name    : GlobalTheory.WeightCount.finrank_weight_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:54.328374+00:00
-- url     : https://prove2.me/theorems/f3920f0b-f9e7-4f6b-8f2e-5795bb8c7a39
-- title:
--   Weight Count: finrank weight eq
-- statement:
--   The Weight Count construction uses the finrank weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpoly.lean#L172-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpoly.lean#L172-L204

import Mathlib
import Definitions.hex_21.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteIntStatement
import Definitions.hex_d7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointWeightSpaceEqOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeightCount
open Module

theorem GlobalTheory.WeightCount.finrank_weight_eq : ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Type) [CommRing C]
    [Module.Free ℤ C] [Module.Finite ℤ C] (H : Type 1) [AddCommGroup H] [Module k H]
    [FiniteDimensional k H] (σ : C →+* Module.End k H) (r : ℕ),
    (∀ c : C, LinearMap.charpoly (σ c) =
      ((LinearMap.charpoly (LinearMap.mulLeft ℤ c)) ^ r).map (Int.castRingHom k)) →
    ∀ χ : C →+* k, Module.finrank k ↥(⨅ c : C, (σ c).maxGenEigenspace (χ c)) =
      r * Module.finrank k ↥(⨅ c : C, (((Algebra.lmul k (k ⊗[ℤ] C)).toRingHom.comp
        (Algebra.TensorProduct.includeRight : C →ₐ[ℤ] k ⊗[ℤ] C).toRingHom) c).maxGenEigenspace
          (χ c)) := by sorry
