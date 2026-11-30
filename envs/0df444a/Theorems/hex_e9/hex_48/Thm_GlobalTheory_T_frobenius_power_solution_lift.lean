-- Prove2me | Theorems.hex_e9.hex_48.Thm_GlobalTheory_T_frobenius_power_solution_lift
-- name    : GlobalTheory.T.frobenius_power_solution_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:13.905884+00:00
-- url     : https://prove2.me/theorems/e9483e1a-f1a9-5c7b-8c76-08b1b2712d9d
-- title:
--   T: frobenius power solution lift
-- statement:
--   The T construction uses the frobenius power solution lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrobeniusPowerSolutionLiftStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrobeniusPowerSolutionLiftStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ab.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusPowerSolutionLift
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_96.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusPowerSolutionLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_power_solution_lift : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A](S : Type) [CommRing S] [Algebra A S] (B : Type) [CommRing B] [Algebra A B] (i : S →ₐ[A] B) (I : Ideal S) (m n : ℕ) (a : Fin m → Fin n → A) (c : Fin m → A), (p : A) = 0 → PQ p (i : S →+* B) I → Solv B a c → ∃ (k : ℕ) (s : Fin n → S), ∀ t, ∑ j, a t j ^ p ^ k • s j - algebraMap A S (c t ^ p ^ k) ∈ I := by sorry
