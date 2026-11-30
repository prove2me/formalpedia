-- Prove2me | Theorems.hex_f1.hex_4a.Thm_P2M_GlobalTheory_NormSign_quadraticChar_neg_one__b799ae4fa0cd
-- name    : P2M_GlobalTheory_NormSign_quadraticChar_neg_one__b799ae4fa0cd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:13:31.745141+00:00
-- url     : https://prove2.me/theorems/f14a16e7-d9c6-47a0-91b6-b6a834288b8f
-- title:
--   P2 M Global Theory Norm Sign quadratic Char neg one  b799ae4fa0cd: P2 M Global Theory Norm Sign quadratic Char neg one  b799ae4fa0cd
-- statement:
--   The P2 M Global Theory Norm Sign quadratic Char neg one  b799ae4fa0cd construction uses the P2 M Global Theory Norm Sign quadratic Char neg one  b799ae4fa0cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L64-L67

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem P2M_GlobalTheory_NormSign_quadraticChar_neg_one__b799ae4fa0cd {d : ℕ} [Fact d.Prime] (hd : d % 4 = 3) :
    quadraticChar (ZMod d) (-1) = -1 := by sorry

alias «GlobalTheory».«NormSign».«quadraticChar_neg_one'» := P2M_GlobalTheory_NormSign_quadraticChar_neg_one__b799ae4fa0cd
