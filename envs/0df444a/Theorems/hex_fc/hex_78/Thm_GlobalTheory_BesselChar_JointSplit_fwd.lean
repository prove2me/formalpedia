-- Prove2me | Theorems.hex_fc.hex_78.Thm_GlobalTheory_BesselChar_JointSplit_fwd
-- name    : GlobalTheory.BesselChar.JointSplit.fwd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:54.996395+00:00
-- url     : https://prove2.me/theorems/fc78ba37-86c7-57f3-9f17-335fa3d42f7a
-- title:
--   Joint Split: fwd
-- statement:
--   The Joint Split construction uses the fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentMatrixIffJointlyBijectivePair.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentMatrixIffJointlyBijectivePair.lean#L9-L33

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_a8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentMatrixIffJointlyBijectivePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.BesselChar GlobalTheory.BesselChar.JointSplit
variable {A R₁ R₂ : Type} [CommRing A] [CommRing R₁] [CommRing R₂]

theorem GlobalTheory.BesselChar.JointSplit.fwd (f : A →+* R₁) (g : A →+* R₂) (hinj : ∀ y, f y = 0 → g y = 0 → y = 0)
    (hsurj : ∀ a b, ∃ y, f y = a ∧ g y = b) {n ρ : ℕ} (E : Matrix (Fin n) (Fin ρ) A)
    (K : Matrix (Fin ρ) (Fin n) A) (M : Matrix (Fin n) (Fin n) A) (h : GlobalTheory.BesselChar.Unip E K M) :
    GlobalTheory.BesselChar.Unip (E.map f) (K.map f) (M.map f) := by sorry
