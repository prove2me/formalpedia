-- Prove2me | Theorems.hex_ea.hex_ed.Thm_GlobalTheory_GoodMetric_ChernSpan_trSpan_mul
-- name    : GlobalTheory.GoodMetric.ChernSpan.trSpan_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:01.295479+00:00
-- url     : https://prove2.me/theorems/eaed3402-7c1e-5cf3-9dd3-ce454785cf97
-- title:
--   Chern Span: tr Span mul
-- statement:
--   The Chern Span construction uses the tr Span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerProductRealSpanMulMem.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerProductRealSpanMulMem.lean#L8-L31

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerProductRealSpanMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan

theorem GlobalTheory.GoodMetric.ChernSpan.trSpan_mul : ∀ {ι : Type} (m : ι → ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (w w' : ℕ)
    (f g : Mat m S → S), f ∈ TrSpan m w S → g ∈ TrSpan m w' S → f * g ∈ TrSpan m (w + w') S := by sorry
