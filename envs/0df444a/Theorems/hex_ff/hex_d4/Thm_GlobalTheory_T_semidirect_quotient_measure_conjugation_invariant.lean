-- Prove2me | Theorems.hex_ff.hex_d4.Thm_GlobalTheory_T_semidirect_quotient_measure_conjugation_invariant
-- name    : GlobalTheory.T.semidirect_quotient_measure_conjugation_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:57.083198+00:00
-- url     : https://prove2.me/theorems/ffd447e9-f715-550a-add5-f5d50d6794d7
-- title:
--   T: semidirect quotient measure conjugation invariant
-- statement:
--   The T construction uses the semidirect quotient measure conjugation invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectQuotientMeasureConjugationInvariantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectQuotientMeasureConjugationInvariantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariant
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_e6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semidirect_quotient_measure_conjugation_invariant : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G), (∀ h ∈ Q ⊔ N, ∃ n ∈ N, ∃ q ∈ Q, n * q = h) → ∀ [Countable Q], (∀ h ∈ Q ⊔ N, ∀ n ∈ N, h * n * h⁻¹ ∈ N) → ∀ (νN : Measure N) [SFinite νN], (∀ n : N, MeasurePreserving (· * n) νN νN) → (∀ h ∈ Q ⊔ N, ∀ f : N → N, (∀ n, (f n : G) = h * n * h⁻¹) → MeasurePreserving f νN νN) → SFinite (supMeas N Q νN) ∧ ∀ h : ↥(Q ⊔ N), MeasurePreserving (h * ·) (supMeas N Q νN) (supMeas N Q νN) := by sorry
