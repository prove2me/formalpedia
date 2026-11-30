-- Prove2me | Theorems.hex_e5.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_continuous_diff_51ca3087a5e9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_continuous_diff_51ca3087a5e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:04.696245+00:00
-- url     : https://prove2.me/theorems/e53bdced-3925-4f59-92dc-dfc6eec8e7ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change continuous diff 51ca3087a5e9: P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change continuous dif
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change continuous diff 51ca3087a5e9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change continuous diff 51ca3087a5e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComplexGramMetricChange.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComplexGramMetricChange.lean#L62-L77

import Mathlib
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_2d.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionFormsIndependent
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_01.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexGramMetricChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_continuous_diff_51ca3087a5e9 {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
    (W₁ W₀ : Weight L) : Continuous (Weight.diff W₁ W₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComplexGramMetricChange».«continuous_diff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_continuous_diff_51ca3087a5e9
