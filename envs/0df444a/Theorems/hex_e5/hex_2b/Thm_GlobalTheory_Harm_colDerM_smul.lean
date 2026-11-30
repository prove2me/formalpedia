-- Prove2me | Theorems.hex_e5.hex_2b.Thm_GlobalTheory_Harm_colDerM_smul
-- name    : GlobalTheory.Harm.colDerM_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:16:03.991052+00:00
-- url     : https://prove2.me/theorems/e52b3d04-c9b5-4536-84f7-c7aeec7af1b3
-- title:
--   Harm: col Der M smul
-- statement:
--   The Harm construction uses the col Der M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L112-L125

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

theorem GlobalTheory.Harm.colDerM_smul (t : T) (c : R) (X : Matrix κ κ R) :
    colDerM (p := p) (q := q) t (c • X) = c • colDerM t X := by sorry
