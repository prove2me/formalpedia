-- Prove2me | Theorems.hex_e2.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_range_of_integral_at_heightOne_over
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mem_range_of_integral_at_heightOne_over
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:09.727294+00:00
-- url     : https://prove2.me/theorems/e20fff2c-7723-4143-870c-a7ad5aaf6ff2
-- title:
--   Flat: mem range of integral at height One over
-- statement:
--   The Flat construction uses the mem range of integral at height One over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemRangeOfIntegralAtHeightOneOver.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemRangeOfIntegralAtHeightOneOver.lean#L6-L21

import Mathlib
import Definitions.hex_7f.hex_c7.Def_GroundTheory_ArithmeticGeometry_ToricVarieties_KrullDomain
import Definitions.hex_98.hex_71.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemRangeOfIntegralAtHeightOneOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.mem_range_of_integral_at_heightOne_over :
    ∀ (B K : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
      [Field K] [Algebra B K] [IsFractionRing B K] (ϖ : B) (x : K), ϖ ≠ 0 →
      (∃ (N : ℕ) (b : B), algebraMap B K b = algebraMap B K ϖ ^ N * x) →
      (∀ P : Ideal B, P.IsPrime → P.height = 1 → ϖ ∈ P →
        ∃ (b c : B), c ∉ P ∧ algebraMap B K b = algebraMap B K c * x) →
      ∃ b : B, algebraMap B K b = x := by sorry
