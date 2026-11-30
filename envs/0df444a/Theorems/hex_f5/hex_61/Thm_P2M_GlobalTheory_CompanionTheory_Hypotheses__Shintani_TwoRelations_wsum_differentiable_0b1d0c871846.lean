-- Prove2me | Theorems.hex_f5.hex_61.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_wsum_differentiable_0b1d0c871846
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_wsum_differentiable_0b1d0c871846
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:19:23.784755+00:00
-- url     : https://prove2.me/theorems/f56123ae-41c3-583d-8b65-4e51a43e7945
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations wsum differentiable 0b1d0c871846: P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations wsum differentiable 0b1d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations wsum differentiable 0b1d0c871846 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations wsum differentiable 0b1d0c871846 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L28-L34

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.TwoRelations
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_wsum_differentiable_0b1d0c871846 {G : Type} {T : G → ℂ → ℂ} {l : ℕ} (hl : l.Prime)
    (hT : ∀ c, Differentiable ℂ (T c)) (τ : Equiv.Perm G) (h : ℕ) (c : G) :
    Differentiable ℂ (wsum T l τ h c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TwoRelations».«wsum_differentiable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_wsum_differentiable_0b1d0c871846
