-- Prove2me | Theorems.hex_ef.hex_7f.Thm_GlobalTheory_ThK_Dbl_Contin_main
-- name    : GlobalTheory.ThK.Dbl.Contin.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:40:24.637666+00:00
-- url     : https://prove2.me/theorems/ef7ff26b-b612-4df0-9ae2-3817d67890e8
-- title:
--   Contin: main
-- statement:
--   The Contin construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparating.lean#L55-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparating.lean#L55-L123

import Mathlib
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ee.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Contin

theorem GlobalTheory.ThK.Dbl.Contin.main : ∀ {G : Type} [Group G] (Ω Ω₁ : Set ℂ) (s₀ : ℂ) (W₀ : Submodule ℂ (G → ℂ)) (f f' : G → ℂ) (u u' : ℂ → G → ℂ),
    IsOpen Ω → IsPreconnected Ω → s₀ ∈ Ω → IsOpen Ω₁ → Ω₁.Nonempty → Ω₁ ⊆ Ω → FiniteDimensional ℂ W₀ →
    (∀ h, DifferentiableOn ℂ (fun s => u s h) Ω) → (∀ h, DifferentiableOn ℂ (fun s => u' s h) Ω) →
    (∀ s ∈ Ω, u s ∈ W₀ ∧ u' s ∈ W₀) → (∀ s ∈ Ω₁, GlobalTheory.ThK.Dbl.InSpan f f' (u s) (u' s)) →
    GlobalTheory.ThK.Dbl.InSpan f f' (u s₀) (u' s₀) := by sorry
