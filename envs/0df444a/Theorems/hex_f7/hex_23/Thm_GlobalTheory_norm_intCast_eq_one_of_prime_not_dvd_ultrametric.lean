-- Prove2me | Theorems.hex_f7.hex_23.Thm_GlobalTheory_norm_intCast_eq_one_of_prime_not_dvd_ultrametric
-- name    : GlobalTheory.norm_intCast_eq_one_of_prime_not_dvd_ultrametric
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:58.611839+00:00
-- url     : https://prove2.me/theorems/f72344d4-e73e-4e19-ab45-e60566fdb44c
-- title:
--   Global Theory: norm int Cast eq one of prime not dvd ultrametric
-- statement:
--   The Global Theory construction uses the norm int Cast eq one of prime not dvd ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L12-L27

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.norm_intCast_eq_one_of_prime_not_dvd_ultrametric {C : Type*} [NormedField C] [IsUltrametricDist C] {p : ℕ} (hp : p.Prime) (h : ‖(p : C)‖ < 1) {d : ℤ} (hd : ¬ p ∣ d.natAbs) : ‖(d : C)‖ = 1 := by sorry
