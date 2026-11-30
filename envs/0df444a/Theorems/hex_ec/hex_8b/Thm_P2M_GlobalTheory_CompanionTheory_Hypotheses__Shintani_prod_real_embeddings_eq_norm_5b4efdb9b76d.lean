-- Prove2me | Theorems.hex_ec.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_norm_5b4efdb9b76d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_norm_5b4efdb9b76d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:39.749131+00:00
-- url     : https://prove2.me/theorems/ec8baad5-fd7e-52e4-ad3a-7a45ceba0a75
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq norm 5b4efdb9b76d: P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq norm 5b4efdb9b76d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq norm 5b4efdb9b76d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq norm 5b4efdb9b76d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L113-L120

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_norm_5b4efdb9b76d [IsTotallyReal F] [Fintype (F →+* ℝ)] (x : F) :
    ∏ σ : F →+* ℝ, σ x = ((Algebra.norm ℚ x : ℚ) : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«prod_real_embeddings_eq_norm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_norm_5b4efdb9b76d
