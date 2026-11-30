-- Prove2me | Theorems.hex_e3.hex_60.Thm_GlobalTheory_Nef_QuotLine_det_fac
-- name    : GlobalTheory.Nef.QuotLine.det_fac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:02:34.349021+00:00
-- url     : https://prove2.me/theorems/e3602e7e-9ac2-5d44-afde-8712eea85a30
-- title:
--   Quot Line: det fac
-- statement:
--   The Quot Line construction uses the det fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientLineDegreeLeOfTriangularFamily.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientLineDegreeLeOfTriangularFamily.lean#L22-L25

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndEStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_40.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceRestrictionExistsPowStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_2c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientLineDegreeLeOfTriangularFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef GlobalTheory.Nef.QuotLine
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem GlobalTheory.Nef.QuotLine.det_fac {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (hM : ∀ i : Fin r, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by sorry
