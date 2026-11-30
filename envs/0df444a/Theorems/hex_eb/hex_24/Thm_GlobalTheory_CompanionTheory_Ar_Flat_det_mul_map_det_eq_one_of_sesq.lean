-- Prove2me | Theorems.hex_eb.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_det_mul_map_det_eq_one_of_sesq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.det_mul_map_det_eq_one_of_sesq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:22.276472+00:00
-- url     : https://prove2.me/theorems/eb2484d6-a457-5661-9a0f-bb094e20f310
-- title:
--   Flat: det mul map det eq one of sesq
-- statement:
--   The Flat construction uses the det mul map det eq one of sesq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DetMulMapDetEqOneOfSesq.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DetMulMapDetEqOneOfSesq.lean#L7-L49

import Mathlib
import Definitions.hex_12.hex_60.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetMulMapDetEqOneOfSesq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.det_mul_map_det_eq_one_of_sesq {E : Type*} [Field E] {V : Type*} [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (σ : E →+* E) (H : V →ₗ[E] V →ₛₗ[σ] E)
    (hH : ∀ x, (∀ y, H x y = 0) → x = 0) (g : V →ₗ[E] V)
    (hg : ∀ x y, H (g x) (g y) = H x y) :
    LinearMap.det g * σ (LinearMap.det g) = 1 := by sorry
