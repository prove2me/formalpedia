-- Prove2me | Theorems.hex_fb.hex_a4.Thm_GlobalTheory_Cont_holValueAt_prod
-- name    : GlobalTheory.Cont.holValueAt_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:19.834082+00:00
-- url     : https://prove2.me/theorems/fba40a7c-8a6a-5e01-b0eb-71494e7dfd2b
-- title:
--   Cont: hol Value At prod
-- statement:
--   The Cont construction uses the hol Value At prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L539-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L539-L546

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}

theorem GlobalTheory.Cont.holValueAt_prod {ι : Type*} (T : Finset ι) {f : ι → ℂ → ℂ} {z : ι → ℂ} (a : ∀ i ∈ T, HolValueAt (f i) s₀ (z i)) :
    HolValueAt (fun s => ∏ i ∈ T, f i s) s₀ (∏ i ∈ T, z i) := by sorry
