-- Prove2me | Theorems.hex_f4.hex_6f.Thm_GlobalTheory_SymplecticOrbit_im_form
-- name    : GlobalTheory.SymplecticOrbit.im_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:44.158+00:00
-- url     : https://prove2.me/theorems/f46f2fa1-6aaf-471e-895e-6bc7b2209fcb
-- title:
--   Symplectic Orbit: im form
-- statement:
--   The Symplectic Orbit construction uses the im form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L43-L62

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}

theorem GlobalTheory.SymplecticOrbit.im_form {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (v : Fin g → ℂ) :
    (star v ⬝ᵥ (τ *ᵥ v)).im =
      (fun i => (v i).re) ⬝ᵥ (τ.map Complex.im *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (τ.map Complex.im *ᵥ fun i => (v i).im) := by sorry
