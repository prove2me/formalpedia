-- Prove2me | Theorems.hex_fd.hex_91.Thm_GlobalTheory_CompanionTheory_ChartBlockLower_quad_im_add_sum
-- name    : GlobalTheory.CompanionTheory.ChartBlockLower.quad_im_add_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:58.269813+00:00
-- url     : https://prove2.me/theorems/fd91fa5f-8c39-4d90-a7b0-6205274d8a94
-- title:
--   Chart Block Lower: quad im add sum
-- statement:
--   The Chart Block Lower construction uses the quad im add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ImLowerOnKernel.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ImLowerOnKernel.lean#L13-L26

import Mathlib
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBlockLower

theorem GlobalTheory.CompanionTheory.ChartBlockLower.quad_im_add_sum {a g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ) (s : Fin a → ℂ) (v : Fin g → ℝ) :
    v ⬝ᵥ (((τ + ∑ j, s j • (B j).map (fun x : ℤ => (x : ℂ))).map Complex.im) *ᵥ v)
      = v ⬝ᵥ ((τ.map Complex.im) *ᵥ v)
        + ∑ j, (s j).im * (v ⬝ᵥ ((B j).map (fun x : ℤ => (x : ℝ)) *ᵥ v)) := by sorry
