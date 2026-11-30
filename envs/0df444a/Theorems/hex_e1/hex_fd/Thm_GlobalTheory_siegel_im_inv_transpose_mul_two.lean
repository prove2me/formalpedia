-- Prove2me | Theorems.hex_e1.hex_fd.Thm_GlobalTheory_siegel_im_inv_transpose_mul_two
-- name    : GlobalTheory.siegel_im_inv_transpose_mul_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:50.896805+00:00
-- url     : https://prove2.me/theorems/e1fdc175-7fc6-4e4e-88b6-01feb3279667
-- title:
--   Global Theory: siegel im inv transpose mul two
-- statement:
--   The Global Theory construction uses the siegel im inv transpose mul two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelImagInverseIdentity.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelImagInverseIdentity.lean#L8-L26

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.siegel_im_inv_transpose_mul_two {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T) :
    ((T.map fun t => (t.im : ℂ))⁻¹)ᵀ * ((2 : ℂ) • T.map fun t => (t.im : ℂ)) = 2 := by sorry
