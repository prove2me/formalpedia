-- Prove2me | Theorems.hex_fb.hex_9b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_prod_fin_7c68dfdb8e4a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_prod_fin_7c68dfdb8e4a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:50.745137+00:00
-- url     : https://prove2.me/theorems/fb9b1c3b-400c-5b39-90eb-c8e4966895ff
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable prod fin 7c68dfdb8e4a: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable prod fin 7c68dfdb8e4a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable prod fin 7c68dfdb8e4a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable prod fin 7c68dfdb8e4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesSummableRightHalfPlane.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesSummableRightHalfPlane.lean#L12-L22

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_e6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesSummableRightHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_prod_fin_7c68dfdb8e4a {f : ℕ → ℝ} (hf : Summable f) (h0 : ∀ n, 0 ≤ f n) (r : ℕ) :
    Summable (fun m : Fin r → ℕ => ∏ i, f (m i)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«summable_prod_fin» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_prod_fin_7c68dfdb8e4a
