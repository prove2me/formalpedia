-- Prove2me | Theorems.hex_f6.hex_c9.Thm_GlobalTheory_schwartz_submodule_multilinear_mem
-- name    : GlobalTheory.schwartz_submodule_multilinear_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:03.042913+00:00
-- url     : https://prove2.me/theorems/f6c9cbf7-2621-4b48-93d0-c91a1bda9ae3
-- title:
--   Global Theory: schwartz submodule multilinear mem
-- statement:
--   The Global Theory construction uses the schwartz submodule multilinear mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialMultipleInSubmodule.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialMultipleInSubmodule.lean#L6-L42

import Mathlib
import Definitions.hex_78.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialMultipleInSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open GlobalTheory

theorem GlobalTheory.schwartz_submodule_multilinear_mem (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (N : Submodule ℂ (SchwartzMap V ℂ)) (g : SchwartzMap V ℂ) (hg : g ∈ N)
    (hN : ∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) :
    ∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) ℂ),
      ∃ f ∈ N, ∀ x, f x = M (fun _ => x) * g x := by sorry
