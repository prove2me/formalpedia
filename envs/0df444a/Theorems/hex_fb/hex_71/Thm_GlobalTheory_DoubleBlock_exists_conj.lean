-- Prove2me | Theorems.hex_fb.hex_71.Thm_GlobalTheory_DoubleBlock_exists_conj
-- name    : GlobalTheory.DoubleBlock.exists_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:20:01.999913+00:00
-- url     : https://prove2.me/theorems/fb713665-5f4f-5a8b-a596-4235ef735afd
-- title:
--   Double Block: exists conj
-- statement:
--   The Double Block construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjDoubleBlockOfIsoSubspaces.lean#L74-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjDoubleBlockOfIsoSubspaces.lean#L74-L95

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjDoubleBlockOfIsoSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DoubleBlock
open Matrix
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.DoubleBlock.exists_conj (ρ : Γ →* GL (Fin a) k) {n : ℕ} (τ : Γ →* GL (Fin n) k)
    (f : (Fin n → k) →ₗ[k] (Fin a → k)) (hi : Function.Injective f) (hs : LinearMap.range f = ⊤)
    (h : ∀ g x, f ((τ g : Matrix _ _ k) *ᵥ x) = (ρ g : Matrix _ _ k) *ᵥ f x) :
    ∃ (hn : n = a) (Pm : GL (Fin a) k), ∀ g,
      ((Pm⁻¹ * ρ g * Pm : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) =
        Matrix.reindex (finCongr hn) (finCongr hn) ((τ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by sorry
