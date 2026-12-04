-- Prove2me | Theorems.hex_f9.hex_54.Thm_GlobalTheory_ConjSpan_exists_ringEquiv_fix_ne
-- name    : GlobalTheory.ConjSpan.exists_ringEquiv_fix_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:59:05.683341+00:00
-- url     : https://prove2.me/theorems/f954d8d0-37ea-5a4b-8cf2-8779d9f38f4e
-- title:
--   Conj Span: exists ring Equiv fix ne
-- statement:
--   The Conj Span construction uses the exists ring Equiv fix ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndepende.lean#L6-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanAutomorphismConjugatesOfNumberFieldIndepende.lean#L6-L39

import Mathlib
import Definitions.hex_ed.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallRingEquivFixed
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanAutomorphismConjugatesOfNumberFieldIndepende
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjSpan

theorem GlobalTheory.ConjSpan.exists_ringEquiv_fix_ne (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (z : ℂ)
    (hz : Transcendental ℚ z) : ∃ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) ∧ τ z ≠ z := by sorry
