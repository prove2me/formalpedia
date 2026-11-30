-- Prove2me | Theorems.hex_e8.hex_01.Thm_UpperTheory_exists_nsmul_mem_sum_image_lattice_of_surjective_mod
-- name    : UpperTheory.exists_nsmul_mem_sum_image_lattice_of_surjective_mod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:20.307524+00:00
-- url     : https://prove2.me/theorems/e8012848-a219-5eeb-a6b6-2fb81471bc3e
-- title:
--   Upper Theory: exists nsmul mem sum image lattice of surjective mod
-- statement:
--   The Upper Theory construction uses the exists nsmul mem sum image lattice of surjective mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsNsmulMemSumImageLatticeOfSurjectiveMod.lean#L5-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsNsmulMemSumImageLatticeOfSurjectiveMod.lean#L5-L100

import Mathlib
import Definitions.hex_13.hex_f8.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNsmulMemSumImageLatticeOfSurjectiveMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField

theorem UpperTheory.exists_nsmul_mem_sum_image_lattice_of_surjective_mod :
    ∀ (gA gB p : ℕ) (ΛA : Submodule ℤ (Fin gA → ℂ)) (ΛB : Submodule ℤ (Fin gB → ℂ))
        (J : Fin p → (Fin gA → ℂ) →ₗ[ℂ] (Fin gB → ℂ)),
        Submodule.span ℝ (ΛA : Set (Fin gA → ℂ)) = ⊤ → DiscreteTopology ΛB →
        (∀ a, ∀ z ∈ ΛA, J a z ∈ ΛB) → (∀ w, ∃ v : Fin p → (Fin gA → ℂ), w - ∑ a, J a (v a) ∈ ΛB) →
        ∀ l ∈ ΛB, ∃ (N : ℕ) (x : Fin p → (Fin gA → ℂ)), 0 < N ∧ (∀ a, x a ∈ ΛA) ∧ N • l = ∑ a, J a (x a) := by sorry
