-- Prove2me | Theorems.hex_e5.hex_08.Thm_P2M_GlobalTheory_LKDefFin_conjD___1ce3f5bd1c20
-- name    : P2M_GlobalTheory_LKDefFin_conjD___1ce3f5bd1c20
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:20.332689+00:00
-- url     : https://prove2.me/theorems/e508bf57-586d-5551-aadc-b05da1896d46
-- title:
--   P2 M Global Theory LKDef Fin conj D   1ce3f5bd1c20: P2 M Global Theory LKDef Fin conj D   1ce3f5bd1c20
-- statement:
--   The P2 M Global Theory LKDef Fin conj D   1ce3f5bd1c20 construction uses the P2 M Global Theory LKDef Fin conj D   1ce3f5bd1c20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDefinitePairClassesFixedMinpolyDegreeOne.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDefinitePairClassesFixedMinpolyDegreeOne.lean#L78-L79

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_d8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkolemNoetherConjugacy
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicConjugateOfTrivialisation
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumberFieldInvolutionSimilitudeCentralizerStatement
import Definitions.hex_0b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairsRatioLocallyRationalTimesNormStatement
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefinitePairClassesFixedMinpolyDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDefFin
open GlobalTheory.LKDef GlobalTheory.LKMid.PairConj
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem P2M_GlobalTheory_LKDefFin_conjD___1ce3f5bd1c20 (P : DPair G) (y : G.Cˣ) :
    (((conjD P y).β : G.Cˣ) : G.C) = (y : G.C) * P.β * sh G y := by sorry

alias «GlobalTheory».«LKDefFin».«conjD_β» := P2M_GlobalTheory_LKDefFin_conjD___1ce3f5bd1c20
