-- Prove2me | Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
-- name    : GlobalTheory.Cont.IsExtAt.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:22:21.337578+00:00
-- url     : https://prove2.me/theorems/ea744406-d021-58ad-a243-58c4c8cf842b
-- title:
--   Is Ext At: add
-- statement:
--   The Is Ext At construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L279-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyEqOfIsPreconnected.lean#L279-L279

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
open GlobalTheory.Cont.IsExtAt

theorem GlobalTheory.Cont.IsExtAt.add (a : IsExtAt h s₀ H) (b : IsExtAt h' s₀ H') : IsExtAt (fun s => h s + h' s) s₀ fun s => H s + H' s := by sorry
