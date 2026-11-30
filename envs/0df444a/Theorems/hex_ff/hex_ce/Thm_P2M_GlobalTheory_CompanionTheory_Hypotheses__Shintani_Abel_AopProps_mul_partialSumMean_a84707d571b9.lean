-- Prove2me | Theorems.hex_ff.hex_ce.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_mul_partialSumMean_a84707d571b9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_mul_partialSumMean_a84707d571b9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:08:34.582161+00:00
-- url     : https://prove2.me/theorems/ffcedf47-6bee-5bf0-890d-295f5c287612
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props mul partial Sum Mean a84707d571b9: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props mul partial Sum Mean
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props mul partial Sum Mean a84707d571b9 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Aop Props mul partial Sum Mean a84707d571b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsBoundedGood.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsBoundedGood.lean#L89-L93

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_e0.hex_eb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurther
import Definitions.hex_2b.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsBoundedGood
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.AopProps
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_mul_partialSumMean_a84707d571b9 {l : ℕ} (hl : 0 < l) (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) :
    (l : ℚ) * meanP l i v m = ∑ k ∈ Finset.range l, partialSum i v (Function.update m i k) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«AopProps».«mul_partialSumMean» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_AopProps_mul_partialSumMean_a84707d571b9
