-- Prove2me | Theorems.hex_e9.hex_fc.Thm_GlobalTheory_GoodMetric_ChernSpan_trace_pow_mul_mem_trSpan
-- name    : GlobalTheory.GoodMetric.ChernSpan.trace_pow_mul_mem_trSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:15:36.19839+00:00
-- url     : https://prove2.me/theorems/e9fc594a-a3b6-5385-9b24-d32c864b9123
-- title:
--   Chern Span: trace pow mul mem tr Span
-- statement:
--   The Chern Span construction uses the trace pow mul mem tr Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffCharpolyRevMemTracePowerProductRealSpan.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffCharpolyRevMemTracePowerProductRealSpan.lean#L12-L40

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMulCoeffCharpolyRev
import Definitions.hex_af.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffCharpolyRevMemTracePowerProductRealSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan

theorem GlobalTheory.GoodMetric.ChernSpan.trace_pow_mul_mem_trSpan {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (τ : ι)
    (j w : ℕ) (hj : 1 ≤ j) (f : Mat m S → S) (hf : f ∈ TrSpan m w S) :
    (fun A : Mat m S => ((A τ) ^ j).trace * f A) ∈ TrSpan m (j + w) S := by sorry
