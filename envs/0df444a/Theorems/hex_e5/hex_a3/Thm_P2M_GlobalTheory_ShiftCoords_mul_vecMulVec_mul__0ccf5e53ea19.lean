-- Prove2me | Theorems.hex_e5.hex_a3.Thm_P2M_GlobalTheory_ShiftCoords_mul_vecMulVec_mul__0ccf5e53ea19
-- name    : P2M_GlobalTheory_ShiftCoords_mul_vecMulVec_mul__0ccf5e53ea19
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:01:01.840168+00:00
-- url     : https://prove2.me/theorems/e5a3bf68-a5b1-5808-a52c-56a31fb096df
-- title:
--   P2 M Global Theory Shift Coords mul vec Mul Vec mul  0ccf5e53ea19: P2 M Global Theory Shift Coords mul vec Mul Vec mul  0ccf5e53ea19
-- statement:
--   The P2 M Global Theory Shift Coords mul vec Mul Vec mul  0ccf5e53ea19 construction uses the P2 M Global Theory Shift Coords mul vec Mul Vec mul  0ccf5e53ea19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBFlipShifted.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBFlipShifted.lean#L41-L49

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_79.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBFlipShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairLoc
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ShiftCoords

theorem P2M_GlobalTheory_ShiftCoords_mul_vecMulVec_mul__0ccf5e53ea19 {R : Type} [CommRing R] {m n p q : Type} [Fintype n] [Fintype p]
    (A : Matrix m n R) (x : n → R) (y : p → R) (B : Matrix p q R) :
    A * Matrix.vecMulVec x y * B = Matrix.vecMulVec (A *ᵥ x) (y ᵥ* B) := by sorry

alias «GlobalTheory».«ShiftCoords».«mul_vecMulVec_mul'» := P2M_GlobalTheory_ShiftCoords_mul_vecMulVec_mul__0ccf5e53ea19
