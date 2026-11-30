-- Prove2me | Theorems.hex_f1.hex_00.Thm_GlobalTheory_HermEichler_eich_mul
-- name    : GlobalTheory.HermEichler.eich_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:17.8036+00:00
-- url     : https://prove2.me/theorems/f100488e-45d2-4ca9-a964-f1a181f3adfa
-- title:
--   Herm Eichler: eich mul
-- statement:
--   The Herm Eichler construction uses the eich mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L85-L96

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
variable {c J}

theorem GlobalTheory.HermEichler.eich_mul (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}
    (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a₁ a₂ : R) (v₁ v₂ : Fin m → R) :
    eich c J x ι a₁ v₁ * eich c J x ι a₂ v₂ = eich c J x ι (a₁ + a₂ - hf c J (ι *ᵥ v₂) (ι *ᵥ v₁)) (v₁ + v₂) := by sorry
