-- Prove2me | Theorems.hex_f8.hex_2b.Thm_GlobalTheory_BCT_AbsHalfConj_ordL_congr
-- name    : GlobalTheory.BCT.AbsHalfConj.ordL_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:46:34.077388+00:00
-- url     : https://prove2.me/theorems/f82b5ff5-741f-53b6-bb5d-b590753cce11
-- title:
--   Abs Half Conj: ord L congr
-- statement:
--   The Abs Half Conj construction uses the ord L congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfConjugatePlaceEq.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsHalfConjugatePlaceEq.lean#L13-L20

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfConjugatePlaceEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.AbsHalfConj

theorem GlobalTheory.BCT.AbsHalfConj.ordL_congr {L L' : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [Field L']
    [Valued L' (WithZero (Multiplicative ℤ))] {a : L} {b : L'} (h : Valued.v a = Valued.v b) : ordL a = ordL b := by sorry
