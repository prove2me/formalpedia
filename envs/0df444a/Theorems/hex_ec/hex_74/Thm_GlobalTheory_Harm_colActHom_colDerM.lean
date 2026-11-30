-- Prove2me | Theorems.hex_ec.hex_74.Thm_GlobalTheory_Harm_colActHom_colDerM
-- name    : GlobalTheory.Harm.colActHom_colDerM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:28:42.710459+00:00
-- url     : https://prove2.me/theorems/ec74b67e-932c-4bb8-8014-df76e8b4a385
-- title:
--   Harm: col Act Hom col Der M
-- statement:
--   The Harm construction uses the col Act Hom col Der M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L55-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L55-L87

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
variable [DecidableEq κ]

theorem GlobalTheory.Harm.colActHom_colDerM (g : T → GL κ R) (t : T) (X : Matrix κ κ R) (P : Poly R T p q κ) :
    colActHom g (colDerM t X P) =
      colDerM t ((g t : Matrix κ κ R) * X * (((g t)⁻¹ : GL κ R) : Matrix κ κ R)) (colActHom g P) := by sorry
