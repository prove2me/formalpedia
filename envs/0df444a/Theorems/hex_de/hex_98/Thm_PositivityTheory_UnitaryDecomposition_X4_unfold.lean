-- Prove2me | Theorems.hex_de.hex_98.Thm_PositivityTheory_UnitaryDecomposition_X4_unfold
-- name    : PositivityTheory.UnitaryDecomposition.X4.unfold
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:35:36.119337+00:00
-- url     : https://prove2.me/theorems/de985c93-7299-5adf-b450-3708cc3fe52f
-- title:
--   X4: unfold
-- statement:
--   The X4 construction uses the unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/Unfold.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/Unfold.lean#L8-L60

import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_64.hex_14.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4

theorem PositivityTheory.UnitaryDecomposition.X4.unfold : ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] (ι : H →* G), Continuous ι → ∀ (F : G → ENNReal), Measurable F → ∀ (S C : Set G) (U : Set H), MeasurableSet S → MeasurableSet C → MeasurableSet U → (∀ g ∈ S, ∃ h₀ : H, ∀ u ∈ U, (ι (h₀ * u))⁻¹ * g ∈ C) → ∀ s : ENNReal, (∀ c ∈ C, ∫⁻ h, F (ι h * c) ∂ν ≤ s) → ν U * ∫⁻ g in S, F g ∂μ ≤ μ C * s := by sorry
