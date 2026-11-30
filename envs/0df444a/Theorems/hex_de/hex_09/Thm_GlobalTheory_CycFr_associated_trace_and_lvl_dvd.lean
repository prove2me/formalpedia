-- Prove2me | Theorems.hex_de.hex_09.Thm_GlobalTheory_CycFr_associated_trace_and_lvl_dvd
-- name    : GlobalTheory.CycFr.associated_trace_and_lvl_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:10.513804+00:00
-- url     : https://prove2.me/theorems/de09ea95-5af7-4e74-9d43-3c1d200c8905
-- title:
--   Cyc Fr: associated trace and lvl dvd
-- statement:
--   The Cyc Fr construction uses the associated trace and lvl dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L149-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean#L149-L202

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr
open TraceOnePlusX

theorem GlobalTheory.CycFr.associated_trace_and_lvl_dvd {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] [Algebra ℤ_[l] O] (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) :
    Associated (1 - (l : O⟦X⟧) + ∑ δ ∈ D, act O (δ : ℤ_[l]) (1 + X)) (X ^ (l - 1)) ∧
      lvl l O 0 ∣ 1 + ∑ δ ∈ D, act O (δ : ℤ_[l]) (1 + X) := by sorry
