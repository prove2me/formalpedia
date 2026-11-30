-- Prove2me | Theorems.hex_f2.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_ofReal_finset_prod_cpow_b7dbd9b12d46
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_ofReal_finset_prod_cpow_b7dbd9b12d46
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:40.027124+00:00
-- url     : https://prove2.me/theorems/f24c29ff-8785-5bd3-93e1-9467ee189b7e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani of Real finset prod cpow b7dbd9b12d46: P2 M Global Theory Companion Theory Hypotheses  Shintani of Real finset prod cpow b7dbd9b12d46
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani of Real finset prod cpow b7dbd9b12d46 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani of Real finset prod cpow b7dbd9b12d46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L98-L105

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_ofReal_finset_prod_cpow_b7dbd9b12d46 {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : ℂ) :
    ∏ i ∈ S, ((f i : ℝ) : ℂ) ^ s = ((∏ i ∈ S, f i : ℝ) : ℂ) ^ s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«ofReal_finset_prod_cpow» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_ofReal_finset_prod_cpow_b7dbd9b12d46
