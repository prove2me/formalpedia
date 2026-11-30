-- Prove2me | Theorems.hex_de.hex_37.Thm_GlobalTheory_UnipAvg_tsum_setLIntegral_eq_index
-- name    : GlobalTheory.UnipAvg.tsum_setLIntegral_eq_index
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:08.947114+00:00
-- url     : https://prove2.me/theorems/de37c58e-a05d-5071-9307-1ea0e47510a3
-- title:
--   Unip Avg: tsum set LIntegral eq index
-- statement:
--   The Unip Avg construction uses the tsum set LIntegral eq index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L76-L87

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {U : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
omit [MeasurableInv U]

theorem GlobalTheory.UnipAvg.tsum_setLIntegral_eq_index (ν : Measure U) [ν.IsMulLeftInvariant]
    (U₀ L : Subgroup U) [Countable U₀] (hle : U₀ ≤ L) {D : Set U} (hD : IsFundamentalDomain U₀ D ν)
    (ψ : U → ℝ≥0∞) :
    ∑' l : L, ∫⁻ u in D, ψ (l * u) ∂ν = ∑' _q : L ⧸ U₀.subgroupOf L, ∫⁻ u, ψ u ∂ν := by sorry
