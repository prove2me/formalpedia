-- Prove2me | Theorems.hex_fb.hex_1b.Thm_GlobalTheory_CentralExt_slTwo_zmod_mul_crt_exists_and_eq_one
-- name    : GlobalTheory.CentralExt.slTwo_zmod_mul_crt_exists_and_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:22:40.954513+00:00
-- url     : https://prove2.me/theorems/fb1b7763-6763-44b1-bdfb-f8857083e95f
-- title:
--   Central Ext: sl Two zmod mul crt exists and eq one
-- statement:
--   The Central Ext construction uses the sl Two zmod mul crt exists and eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomToKernelSqCentralExtensionSlTwoZMod.lean#L99-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomToKernelSqCentralExtensionSlTwoZMod.lean#L99-L133

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSqStatement
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct commutatorElement
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.CentralExt

theorem GlobalTheory.CentralExt.slTwo_zmod_mul_crt_exists_and_eq_one : ∀ a b : ℕ, Nat.Coprime a b → (∀ (g₁ : Matrix.SpecialLinearGroup (Fin 2) (ZMod a)) (g₂ : Matrix.SpecialLinearGroup (Fin 2) (ZMod b)), ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (a * b)), Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right a b) (ZMod a)) g = g₁ ∧ Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_left b a) (ZMod b)) g = g₂) ∧ (∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (a * b)), Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right a b) (ZMod a)) g = 1 → Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_left b a) (ZMod b)) g = 1 → g = 1) := by sorry
