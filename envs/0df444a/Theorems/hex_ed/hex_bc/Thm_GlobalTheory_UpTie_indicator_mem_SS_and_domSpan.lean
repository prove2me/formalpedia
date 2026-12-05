-- Prove2me | Theorems.hex_ed.hex_bc.Thm_GlobalTheory_UpTie_indicator_mem_SS_and_domSpan
-- name    : GlobalTheory.UpTie.indicator_mem_SS_and_domSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:16.477381+00:00
-- url     : https://prove2.me/theorems/edbc636a-4af3-50cb-a143-e61a32a74d7d
-- title:
--   Up Tie: indicator mem SS and dom Span
-- statement:
--   The Up Tie construction uses the indicator mem SS and dom Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IndicatorMemSSAndDomSpan.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IndicatorMemSSAndDomSpan.lean#L37-L49

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FourierJacobiCoeffLinearBoundedSections
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndicatorMemSSAndDomSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie

theorem GlobalTheory.UpTie.indicator_mem_SS_and_domSpan : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (c : ℝ), (∀ f ∈ X.SS la, X.dom.indicator f ∈ X.SS la) ∧ (∀ f ∈ X.SSgt la c, X.dom.indicator f ∈ X.SSgt la c) ∧ (∀ g, g ∈ domSpan X (X.SS la) ↔ g ∈ X.SS la ∧ ∀ x ∉ X.dom, g x = 0) ∧ (∀ g, g ∈ domSpan X (X.SSgt la c) ↔ g ∈ X.SSgt la c ∧ ∀ x ∉ X.dom, g x = 0) := by sorry
