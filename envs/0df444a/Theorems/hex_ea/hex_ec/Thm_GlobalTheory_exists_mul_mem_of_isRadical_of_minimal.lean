-- Prove2me | Theorems.hex_ea.hex_ec.Thm_GlobalTheory_exists_mul_mem_of_isRadical_of_minimal
-- name    : GlobalTheory.exists_mul_mem_of_isRadical_of_minimal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:49.351809+00:00
-- url     : https://prove2.me/theorems/eaec7b66-ce76-5997-8a1d-901c40749a57
-- title:
--   Global Theory: exists mul mem of is Radical of minimal
-- statement:
--   The Global Theory construction uses the exists mul mem of is Radical of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedIdealMapMaximal.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedIdealMapMaximal.lean#L6-L30

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.exists_mul_mem_of_isRadical_of_minimal {B : Type} [CommRing B] (P J : Ideal B) [P.IsPrime]
    (hrad : J.IsRadical) (hmin : ∀ P' : Ideal B, P'.IsPrime → J ≤ P' → P' ≤ P → P' = P)
    (x : B) (hx : x ∈ P) : ∃ s ∉ P, s * x ∈ J := by sorry
