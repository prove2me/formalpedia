-- Prove2me | Theorems.hex_e0.hex_fe.Thm_GlobalTheory_RatGen_det_one_add_ne_zero
-- name    : GlobalTheory.RatGen.det_one_add_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:33.129679+00:00
-- url     : https://prove2.me/theorems/e0fe6363-864f-5728-91f2-61c737e4be28
-- title:
--   Rat Gen: det one add ne zero
-- statement:
--   The Rat Gen construction uses the det one add ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L108-L119

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder

theorem GlobalTheory.RatGen.det_one_add_ne_zero {n : ℕ} {J S : Matrix (Fin n) (Fin n) ℂ} (hJ : J.PosDef) (hS : Sᴴ * J + J * S = 0) :
    (1 + S).det ≠ 0 := by sorry
