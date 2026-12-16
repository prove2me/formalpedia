-- Prove2me | Theorems.hex_ef.hex_ee.Thm_GlobalTheory_T_exists_finite_determining_set
-- name    : GlobalTheory.T.exists_finite_determining_set
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:13:45.853125+00:00
-- url     : https://prove2.me/theorems/efee431f-fb0b-59bb-ae6a-36b4e0a58c2e
-- title:
--   T: exists finite determining set
-- statement:
--   The T construction uses the exists finite determining set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFiniteDeterminingSetStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFiniteDeterminingSetStatement.lean#L10-L11

import Mathlib
import Definitions.hex_0c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSet
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_12.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_determining_set : ∀ {A : Type} (W : Submodule ℂ (A → ℂ)), FiniteDimensional ℂ W → ∃ S : Finset A, ∀ w ∈ W, (∀ a ∈ S, w a = 0) → w = 0 := by sorry
