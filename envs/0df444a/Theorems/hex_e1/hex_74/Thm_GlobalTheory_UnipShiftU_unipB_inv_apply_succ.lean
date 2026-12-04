-- Prove2me | Theorems.hex_e1.hex_74.Thm_GlobalTheory_UnipShiftU_unipB_inv_apply_succ
-- name    : GlobalTheory.UnipShiftU.unipB_inv_apply_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:25:50.654409+00:00
-- url     : https://prove2.me/theorems/e174c400-1a5a-55ef-ba3b-c7d10d9868aa
-- title:
--   Unip Shift U: unip B inv apply succ
-- statement:
--   The Unip Shift U construction uses the unip B inv apply succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalWeylCellTranslate.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalWeylCellTranslate.lean#L28-L34

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.UnipShiftU
variable {L : Type} [Field L]

theorem GlobalTheory.UnipShiftU.unipB_inv_apply_succ {n : ℕ} {X : GL (Fin n) L} (hX : X ∈ unipB L (Fin n))
    {a a' : Fin n} (h : a'.val = a.val + 1) :
    ((X⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a' = -(X : Matrix (Fin n) (Fin n) L) a a' := by sorry
