-- Prove2me | Theorems.hex_fc.hex_e6.Thm_GlobalTheory_filtLaurent_triangular
-- name    : GlobalTheory.filtLaurent_triangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:40.918068+00:00
-- url     : https://prove2.me/theorems/fce64a16-1ed9-418d-a70d-c913cbd04270
-- title:
--   Global Theory: filt Laurent triangular
-- statement:
--   The Global Theory construction uses the filt Laurent triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiltLaurentProdPreserves.lean#L52-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiltLaurentProdPreserves.lean#L52-L75

import Mathlib
import Definitions.hex_66.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiltLaurentProdPreserves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory

theorem GlobalTheory.filtLaurent_triangular {L : Type} [Field L] (w : ℕ → L) (p : L⟦X⟧)
    (hp : constantCoeff p ≠ 0) (i : ℕ) (a : L) (ha : constantCoeff p * a = w i)
    (f : L⟦X⟧) (hf : X ^ i ∣ f) :
    X ^ (i + 1) ∣ (LinearMap.mulLeft L p⁻¹ ∘ₗ filtLaurentDiag w) f - a • f := by sorry
