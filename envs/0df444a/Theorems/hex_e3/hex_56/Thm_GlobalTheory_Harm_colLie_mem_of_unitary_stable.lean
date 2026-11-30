-- Prove2me | Theorems.hex_e3.hex_56.Thm_GlobalTheory_Harm_colLie_mem_of_unitary_stable
-- name    : GlobalTheory.Harm.colLie_mem_of_unitary_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:01:15.921793+00:00
-- url     : https://prove2.me/theorems/e3569770-19e9-5a36-a0f7-f174ed4a276e
-- title:
--   Harm: col Lie mem of unitary stable
-- statement:
--   The Harm construction uses the col Lie mem of unitary stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L393-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L393-L441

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

theorem GlobalTheory.Harm.colLie_mem_of_unitary_stable : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p q n : ℕ}
    (W : Submodule ℂ (GlobalTheory.Harm.Poly ℂ ι p q (Fin n))),
    (∀ g : ι → GL (Fin n) ℂ, (∀ t, (g t : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) →
      ∀ w ∈ W, GlobalTheory.Harm.colActHom g w ∈ W) →
    ∀ (t : ι) (k l : Fin n), ∀ w ∈ W, GlobalTheory.Harm.colLie ℂ p q t k l w ∈ W := by sorry
