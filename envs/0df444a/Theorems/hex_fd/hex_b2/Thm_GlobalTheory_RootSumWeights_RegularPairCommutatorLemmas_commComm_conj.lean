-- Prove2me | Theorems.hex_fd.hex_b2.Thm_GlobalTheory_RootSumWeights_RegularPairCommutatorLemmas_commComm_conj
-- name    : GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.commComm_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:47:12.767101+00:00
-- url     : https://prove2.me/theorems/fdb2f3ef-3ae1-5e0e-b585-e0b7532e7f88
-- title:
--   Regular Pair Commutator Lemmas: comm Comm conj
-- statement:
--   The Regular Pair Commutator Lemmas construction uses the comm Comm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyManyMarkedClassesTermDegreeOne.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyManyMarkedClassesTermDegreeOne.lean#L11-L25

import Mathlib
import Definitions.hex_3a.hex_49.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMarkedPairClassesDegreeOneTermNeZeroStatement
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyManyMarkedClassesTermDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RootSumWeights GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas

theorem GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.commComm_conj {S : Type} [Ring S] (u : S) (v : Sˣ)
    (h : ∀ a b : S, Commute a u → Commute b u → Commute a b) :
    ∀ a b : S, Commute a (v * u * v⁻¹) → Commute b (v * u * v⁻¹) → Commute a b := by sorry
