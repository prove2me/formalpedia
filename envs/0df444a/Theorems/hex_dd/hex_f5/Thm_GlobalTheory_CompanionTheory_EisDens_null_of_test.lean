-- Prove2me | Theorems.hex_dd.hex_f5.Thm_GlobalTheory_CompanionTheory_EisDens_null_of_test
-- name    : GlobalTheory.CompanionTheory.EisDens.null_of_test
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:06:35.027561+00:00
-- url     : https://prove2.me/theorems/ddf50cdc-4370-5135-b7dc-529bc87b2fc4
-- title:
--   Eis Dens: null of test
-- statement:
--   The Eis Dens construction uses the null of test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L123-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L123-L150

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens

theorem GlobalTheory.CompanionTheory.EisDens.null_of_test {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsFiniteMeasureOnCompacts ν] (U : Set X) (hU : IsOpen U)
    (h : ∀ c : X → ℝ, Continuous c → HasCompactSupport c → (∀ z, 0 ≤ c z) → tsupport c ⊆ U →
      ∫ z, c z ∂ν = 0) : ν U = 0 := by sorry
