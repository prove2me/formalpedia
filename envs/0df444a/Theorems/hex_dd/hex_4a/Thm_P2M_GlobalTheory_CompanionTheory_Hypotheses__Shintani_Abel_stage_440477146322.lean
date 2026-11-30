-- Prove2me | Theorems.hex_dd.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_stage_440477146322
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_stage_440477146322
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:47.112972+00:00
-- url     : https://prove2.me/theorems/dd4aed93-4651-52a4-80b8-e6683862f124
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel stage 440477146322: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel stage 440477146322
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel stage 440477146322 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel stage 440477146322 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelContinuationAlt.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelContinuationAlt.lean#L17-L45

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_43.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoTailInfiniteProductOneStatement
import Definitions.hex_67.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeightSumAsFiniteDifferencesStatement
import Definitions.hex_cf.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesSummableRightHalfPlaneStatement
import Definitions.hex_81.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationDecompositionFiniteDifferencesStatement
import Definitions.hex_90.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RealDifferenceConeBoundStatement
import Definitions.hex_02.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBoundedStatement
import Definitions.hex_2d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_stage_440477146322 (ι : Type) [Fintype ι] (r l : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (w : (Fin r → ℕ) → ℚ)
    (hr : r ≤ Fintype.card ι) (hl : 0 < l) (ha : ∀ j i, 0 < a j i) (hb : ∀ j, 0 < b j) (hw : GoodWeight l w) (k : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | -(k : ℝ) < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = ∑' m, (w m : ℂ) * coneTerm a b s m) ∧
      ∀ p : ℕ, p < k → (∀ m : Fin r → ℕ, ∃ q : ℚ, ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p = (q : ℝ)) →
        ∃ q : ℚ, G (-(p : ℂ)) = (q : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«stage» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_stage_440477146322
