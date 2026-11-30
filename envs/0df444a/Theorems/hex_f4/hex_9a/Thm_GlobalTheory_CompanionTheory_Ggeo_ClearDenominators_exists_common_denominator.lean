-- Prove2me | Theorems.hex_f4.hex_9a.Thm_GlobalTheory_CompanionTheory_Ggeo_ClearDenominators_exists_common_denominator
-- name    : GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_common_denominator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:40.999203+00:00
-- url     : https://prove2.me/theorems/f49ad1de-9337-489a-911e-c1d90fcac264
-- title:
--   Clear Denominators: exists common denominator
-- statement:
--   The Clear Denominators construction uses the exists common denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntegralOverLocalizationScaled.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntegralOverLocalizationScaled.lean#L7-L38

import Mathlib
import Definitions.hex_14.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.ClearDenominators
open Polynomial

theorem GlobalTheory.CompanionTheory.Ggeo.ClearDenominators.exists_common_denominator {o K : Type} [CommRing o] [Field K] [Algebra o K]
    (A : Subalgebra o K) (R : Subring K)
    (hfrac : ∀ r ∈ R, ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ r = u / v)
    (s : Finset K) (hs : ∀ x ∈ s, x ∈ R) :
    ∃ w ∈ A, w ≠ 0 ∧ w⁻¹ ∈ R ∧ ∀ x ∈ s, w * x ∈ A := by sorry
