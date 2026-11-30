-- Prove2me | Theorems.hex_fd.hex_58.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_linearMap_pow_apply_comm_of_intertwine
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.linearMap_pow_apply_comm_of_intertwine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:48.716372+00:00
-- url     : https://prove2.me/theorems/fd58237d-881f-4989-a041-22e3a4ef1ca2
-- title:
--   Factorial Sum Bounds: linear Map pow apply comm of intertwine
-- statement:
--   The Factorial Sum Bounds construction uses the linear Map pow apply comm of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsMemMapEqSmul.lean#L13-L17

import Mathlib
import Definitions.hex_1a.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsMemMapEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds
open Polynomial
variable {O M₁ M₂ : Type*} [CommRing O] [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂]
  [Module O M₂]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.FactorialSumBounds.linearMap_pow_apply_comm_of_intertwine (f : M₁ →ₗ[O] M₂) (d₁ : M₁ →ₗ[O] M₁) (d₂ : M₂ →ₗ[O] M₂)
    (hf : ∀ y, f (d₁ y) = d₂ (f y)) (k : ℕ) (y : M₁) : f ((d₁ ^ k) y) = (d₂ ^ k) (f y) := by sorry
