-- Prove2me | Theorems.hex_e6.hex_c5.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_co_cpt
-- name    : CompanionTheory.PlacePermOperatorBicommutantSpan.co_cpt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:58:41.768554+00:00
-- url     : https://prove2.me/theorems/e6c5e1c8-1654-4fd1-8aed-df59b32aa6e9
-- title:
--   Place Perm Operator Bicommutant Span: co cpt
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the co cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/IsOpenCoset.lean#L109-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/IsOpenCoset.lean#L109-L121

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_1d.hex_1f.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_IsOpenCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {V : Type} [AddCommGroup V] [TopologicalSpace V]
variable [MeasurableSpace V] {χ : V → V → ℂ} {μ : Measure V}

theorem CompanionTheory.PlacePermOperatorBicommutantSpan.co_cpt (h : NADual V χ μ) {K : Set V} (hK : IsCompact K) : ∃ L : AddSubgroup V, CO L ∧ K ⊆ L := by sorry
