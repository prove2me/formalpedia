-- Prove2me | Theorems.hex_ef.hex_0d.Thm_GlobalTheory_IntegralNormSmallIdeal_smallIdeal_isPrime
-- name    : GlobalTheory.IntegralNormSmallIdeal.smallIdeal_isPrime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:10.34403+00:00
-- url     : https://prove2.me/theorems/ef0d8d8a-d331-5a7e-a4df-b769c09e1f93
-- title:
--   Integral Norm Small Ideal: small Ideal is Prime
-- statement:
--   The Integral Norm Small Ideal construction uses the small Ideal is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlaceOfEmbedding.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlaceOfEmbedding.lean#L55-L68

import Mathlib
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormSmallIdeal
open NumberField

theorem GlobalTheory.IntegralNormSmallIdeal.smallIdeal_isPrime {l : ℕ} [Fact (Nat.Prime l)] {E : Type} [Field E]
    (c : E →+* PadicAlgCl l) : (smallIdeal c).IsPrime := by sorry
