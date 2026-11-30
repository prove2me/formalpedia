-- Prove2me | Theorems.hex_ea.hex_20.Thm_GlobalTheory_TraceConj_span_top_of_trace_eq
-- name    : GlobalTheory.TraceConj.span_top_of_trace_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T21:11:00.499257+00:00
-- url     : https://prove2.me/theorems/ea2022d6-fd99-4424-92c3-b4bae06b99d8
-- title:
--   Trace Conj: span top of trace eq
-- statement:
--   The Trace Conj construction uses the span top of trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearMapOfTraceEq.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearMapOfTraceEq.lean#L37-L54

import Mathlib
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlIntertwinerOfResidualSpanEqTop
import Definitions.hex_04.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearMapOfTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TraceConj
open IsLocalRing

theorem GlobalTheory.TraceConj.span_top_of_trace_eq {Γ K : Type} [Monoid Γ] [Field K] {n : ℕ}
    (M N : Γ →* Matrix (Fin n) (Fin n) K) (h : ∀ g, (M g).trace = (N g).trace)
    (hN : Submodule.span K (Set.range N) = ⊤) : Submodule.span K (Set.range M) = ⊤ := by sorry
