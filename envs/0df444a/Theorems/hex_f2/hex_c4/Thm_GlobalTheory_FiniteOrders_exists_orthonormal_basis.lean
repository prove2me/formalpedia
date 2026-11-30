-- Prove2me | Theorems.hex_f2.hex_c4.Thm_GlobalTheory_FiniteOrders_exists_orthonormal_basis
-- name    : GlobalTheory.FiniteOrders.exists_orthonormal_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:34:42.113837+00:00
-- url     : https://prove2.me/theorems/f2c481c2-e85b-4c0f-8c6d-072e71aba21e
-- title:
--   Finite Orders: exists orthonormal basis
-- statement:
--   The Finite Orders construction uses the exists orthonormal basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L389-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L389-L399

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
universe u

theorem GlobalTheory.FiniteOrders.exists_orthonormal_basis [Finite K] (hs : ∃ a : K, star a ≠ a)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : ∀ x y, h y x = star (h x y))
    (hnd : ∀ x, (∀ y, h x y = 0) → x = 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) : ∃ b : Basis ι K V, IsOrthonormal h b := by sorry
