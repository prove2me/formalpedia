-- Prove2me | Theorems.hex_f4.hex_12.Thm_GlobalTheory_CochainInv_hermPart_toL
-- name    : GlobalTheory.CochainInv.hermPart_toL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:36.724253+00:00
-- url     : https://prove2.me/theorems/f4125f3d-c508-577b-b7b0-a744f0eade40
-- title:
--   Cochain Inv: herm Part to L
-- statement:
--   The Cochain Inv construction uses the herm Part to L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDerivativeSeparatingDual.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDerivativeSeparatingDual.lean#L39-L44

import Mathlib
import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_cf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactDerivativeSeparatingDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CochainInv
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CochainInv.hermPart_toL (X : Herm E a) : hermPart (toL X.1) = X := by sorry
