-- Prove2me | Theorems.hex_e7.hex_9c.Thm_GlobalTheory_SymplecticOrbit_fromRows_J
-- name    : GlobalTheory.SymplecticOrbit.fromRows_J
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:20.898864+00:00
-- url     : https://prove2.me/theorems/e79cea4e-0ed7-4235-a48c-5f688ad9f124
-- title:
--   Symplectic Orbit: from Rows J
-- statement:
--   The Symplectic Orbit construction uses the from Rows J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L120-L124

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

theorem GlobalTheory.SymplecticOrbit.fromRows_J (τ : Matrix (Fin g) (Fin g) ℂ) :
    (fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ))ᵀ * J (Fin g) ℂ *
      fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) = τ - τᵀ := by sorry
