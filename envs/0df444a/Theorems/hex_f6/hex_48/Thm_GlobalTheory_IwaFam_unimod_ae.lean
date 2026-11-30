-- Prove2me | Theorems.hex_f6.hex_48.Thm_GlobalTheory_IwaFam_unimod_ae
-- name    : GlobalTheory.IwaFam.unimod_ae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:19.30823+00:00
-- url     : https://prove2.me/theorems/f648fe06-ef89-5bd3-b90c-b0eeebe32c21
-- title:
--   Iwa Fam: unimod ae
-- statement:
--   The Iwa Fam construction uses the unimod ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdmissibleFamily.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdmissibleFamily.lean#L83-L94

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.IwaFam
open Matrix
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem GlobalTheory.IwaFam.unimod_ae [IsAlgClosed k] [CharZero k] (hF : IsFF k F) {n : ℕ} (h : Matrix (Fin n) (Fin n) F) (hd : h.det ≠ 0) :
    {v : Place k F | ¬ Unimod v h}.Finite := by sorry
