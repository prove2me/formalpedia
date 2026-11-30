-- Prove2me | Theorems.hex_eb.hex_3f.Thm_GlobalTheory_CompanionTheory_PerfClos_exists_PQ
-- name    : GlobalTheory.CompanionTheory.PerfClos.exists_PQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:32.993249+00:00
-- url     : https://prove2.me/theorems/eb3fc00c-ba66-5e6a-8cea-6f1d50634baa
-- title:
--   Perf Clos: exists PQ
-- statement:
--   The Perf Clos construction uses the exists PQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPQ.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPQ.lean#L9-L20

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ee.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPerfectRadical
import Definitions.hex_e0.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPQ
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfClos

theorem GlobalTheory.CompanionTheory.PerfClos.exists_PQ : ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] (I : Ideal S), (p : S) = 0 →
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), PQ p i I := by sorry
