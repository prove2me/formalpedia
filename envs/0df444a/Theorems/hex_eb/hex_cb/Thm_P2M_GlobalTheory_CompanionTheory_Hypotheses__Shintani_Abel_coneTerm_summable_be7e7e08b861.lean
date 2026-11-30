-- Prove2me | Theorems.hex_eb.hex_cb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_summable_be7e7e08b861
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_summable_be7e7e08b861
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:47.905586+00:00
-- url     : https://prove2.me/theorems/ebcb3109-a995-5814-bc3e-20d1cab4aa5e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term summable be7e7e08b861: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term summable be7e7e08b861
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term summable be7e7e08b861 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term summable be7e7e08b861 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesSummableRightHalfPlane.lean#L44-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesSummableRightHalfPlane.lean#L44-L95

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_summable_be7e7e08b861 : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ),
    r ≤ Fintype.card ι → (∀ j i, 0 < a j i) → (∀ j, 0 < b j) → ∀ s : ℂ, 1 < s.re →
    Summable (coneTerm a b s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«coneTerm_summable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_summable_be7e7e08b861
