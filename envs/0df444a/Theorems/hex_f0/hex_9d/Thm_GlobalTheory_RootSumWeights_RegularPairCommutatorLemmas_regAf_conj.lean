-- Prove2me | Theorems.hex_f0.hex_9d.Thm_GlobalTheory_RootSumWeights_RegularPairCommutatorLemmas_regAf_conj
-- name    : GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.regAf_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:47:23.001373+00:00
-- url     : https://prove2.me/theorems/f09dafbe-554b-59a9-953d-f6e5239acdde
-- title:
--   Regular Pair Commutator Lemmas: reg Af conj
-- statement:
--   The Regular Pair Commutator Lemmas construction uses the reg Af conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyManyMarkedClassesTermDegreeOne.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyManyMarkedClassesTermDegreeOne.lean#L29-L38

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
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.regAf_conj (G : HTGroup p) (g h : G.GAf) (hg : RegAf G g) : RegAf G (h⁻¹ * g * h) := by sorry
