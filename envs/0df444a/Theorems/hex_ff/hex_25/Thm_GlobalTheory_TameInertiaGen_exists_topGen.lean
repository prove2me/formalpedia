-- Prove2me | Theorems.hex_ff.hex_25.Thm_GlobalTheory_TameInertiaGen_exists_topGen
-- name    : GlobalTheory.TameInertiaGen.exists_topGen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:29:27.198269+00:00
-- url     : https://prove2.me/theorems/ff2518c6-d5e6-5889-95df-c9dfbfb1597a
-- title:
--   Tame Inertia Gen: exists top Gen
-- statement:
--   The Tame Inertia Gen construction uses the exists top Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTameGenAtOfValuationSubring.lean#L7-L41

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen

theorem GlobalTheory.TameInertiaGen.exists_topGen {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group M] (θ : ℕ → H →* M) (hcl : ∀ n (s : Set M), IsClosed (θ n ⁻¹' s))
    (hcyc : ∀ n, IsCyclic (θ n).range) (hker : ∀ n σ, θ (n + 1) σ = 1 → θ n σ = 1) :
    ∃ γ : H, ∀ σ : H, ∃ h ∈ closure (Subgroup.zpowers γ : Set H), ∀ n, θ n (h⁻¹ * σ) = 1 := by sorry
