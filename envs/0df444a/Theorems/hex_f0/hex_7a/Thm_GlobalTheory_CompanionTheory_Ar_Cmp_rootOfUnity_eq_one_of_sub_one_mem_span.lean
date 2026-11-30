-- Prove2me | Theorems.hex_f0.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_rootOfUnity_eq_one_of_sub_one_mem_span
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.rootOfUnity_eq_one_of_sub_one_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:40:23.049355+00:00
-- url     : https://prove2.me/theorems/f07ad740-2097-4aff-af60-b0a5f39e8ab7
-- title:
--   Cmp: root Of Unity eq one of sub one mem span
-- statement:
--   The Cmp construction uses the root Of Unity eq one of sub one mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RootOfUnityEqOneOfSubOneMemSpan.lean#L7-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RootOfUnityEqOneOfSubOneMemSpan.lean#L7-L62

import Mathlib
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.rootOfUnity_eq_one_of_sub_one_mem_span : ∀ (E : Type) [Field E] [NumberField E] (z : 𝓞 E) (n M : ℕ), 0 < n → 3 ≤ M → z ^ n = 1 → z - 1 ∈ Ideal.span {(M : 𝓞 E)} → z = 1 := by sorry
