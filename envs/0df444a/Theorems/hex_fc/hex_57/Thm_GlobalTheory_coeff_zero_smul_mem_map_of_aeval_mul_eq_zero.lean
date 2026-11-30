-- Prove2me | Theorems.hex_fc.hex_57.Thm_GlobalTheory_coeff_zero_smul_mem_map_of_aeval_mul_eq_zero
-- name    : GlobalTheory.coeff_zero_smul_mem_map_of_aeval_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:56:45.964535+00:00
-- url     : https://prove2.me/theorems/fc57ab4f-d06f-5f80-b089-550b59f50af7
-- title:
--   Global Theory: coeff zero smul mem map of aeval mul eq zero
-- statement:
--   The Global Theory construction uses the coeff zero smul mem map of aeval mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroSmulMemMapOfAevalMulEqZero.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroSmulMemMapOfAevalMulEqZero.lean#L6-L13

import Mathlib
import Definitions.hex_2a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMap
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMapOfAevalMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory

theorem GlobalTheory.coeff_zero_smul_mem_map_of_aeval_mul_eq_zero : ∀ {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] (T : Module.End O V) (Rp : Polynomial O), Polynomial.aeval T Rp * T = 0 → ∀ (Z : Submodule O V), (∀ z ∈ Z, T z ∈ Z) → ∀ w ∈ Z, w ∈ LinearMap.range T → Rp.coeff 0 • w ∈ Z.map T := by sorry
