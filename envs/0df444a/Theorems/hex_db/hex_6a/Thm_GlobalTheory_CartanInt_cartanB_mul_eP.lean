-- Prove2me | Theorems.hex_db.hex_6a.Thm_GlobalTheory_CartanInt_cartanB_mul_eP
-- name    : GlobalTheory.CartanInt.cartanB_mul_eP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:23:48.073482+00:00
-- url     : https://prove2.me/theorems/db6aa91b-3822-534c-a37d-1f90f02a97e7
-- title:
--   Cartan Int: cartan B mul e P
-- statement:
--   The Cartan Int construction uses the cartan B mul e P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StarMulOfMemKc.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StarMulOfMemKc.lean#L107-L110

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_a5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdMulVecOfAdSqEigen
import Definitions.hex_ee.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitP
import Definitions.hex_40.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZero
import Definitions.hex_49.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSinhcRootValueOfMatrixUnitP
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower Matrix MeasureTheory
variable {p q : ℕ}

theorem GlobalTheory.CartanInt.cartanB_mul_eP {k : UpqT p q} (hk : k ∈ Kc p q) (B : Fin p → Fin q → ℂ) :
    cartanB (k * eP B) = Matrix.of B := by sorry
