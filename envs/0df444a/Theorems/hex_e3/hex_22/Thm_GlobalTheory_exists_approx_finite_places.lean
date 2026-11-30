-- Prove2me | Theorems.hex_e3.hex_22.Thm_GlobalTheory_exists_approx_finite_places
-- name    : GlobalTheory.exists_approx_finite_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:11.697785+00:00
-- url     : https://prove2.me/theorems/e32271e0-1f0a-4627-909a-eadbea490eb6
-- title:
--   Global Theory: exists approx finite places
-- statement:
--   The Global Theory construction uses the exists approx finite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsApproxFinitePlacesNumberField.lean#L11-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsApproxFinitePlacesNumberField.lean#L11-L82

import Mathlib
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApproxFinitePlacesNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.exists_approx_finite_places :
    ∀ {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (w : ι → HeightOneSpectrum (𝓞 F)),
      Function.Injective w → ∀ (y : ∀ i, (w i).adicCompletion F) (c : F), c ≠ 0 →
      ∃ a : F, ∀ i, Valued.v (algebraMap F ((w i).adicCompletion F) a - y i) ≤
        Valued.v (algebraMap F ((w i).adicCompletion F) c) := by sorry
