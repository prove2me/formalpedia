-- Prove2me | Theorems.hex_f9.hex_1d.Thm_GlobalTheory_T_exists_isUnit_mul_involution_sub_mem_jacobson
-- name    : GlobalTheory.T.exists_isUnit_mul_involution_sub_mem_jacobson
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:38.152627+00:00
-- url     : https://prove2.me/theorems/f91dee87-fde3-4e35-ac3d-76c424e17127
-- title:
--   T: exists is Unit mul involution sub mem jacobson
-- statement:
--   The T construction uses the exists is Unit mul involution sub mem jacobson property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFielStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFielStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFiel
import Mathlib
import Definitions.hex_ae.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFielStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isUnit_mul_involution_sub_mem_jacobson : ∀ (O : Type) [CommRing O] [IsLocalRing O] [Finite (IsLocalRing.ResidueField O)] (A : Type) [CommRing A] [Algebra O A] [Module.Finite O A] (τ : A →+* A), (∀ a, τ (τ a) = a) → ∀ θ : A, IsUnit (θ - τ θ) → ∀ a : A, IsUnit a → τ a = a → ∃ t : A, IsUnit t ∧ t * τ t - a ∈ (⊥ : Ideal A).jacobson := by sorry
