-- Prove2me | Theorems.hex_fc.hex_94.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_int_fou
-- name    : PositivityTheory.PlacePermOperatorBicommutantSpan.int_fou
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:36:28.155398+00:00
-- url     : https://prove2.me/theorems/fc94c488-ddd0-5518-b2e8-a44824ddb4d9
-- title:
--   Place Perm Operator Bicommutant Span: int fou
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the int fou property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/IntFou.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ThetaDilations/IntFou.lean#L13-L16

import Definitions.hex_60.hex_12.Def_Development_WeilBound_CoreStatements_ThetaDilations_ProdRho
import Definitions.hex_11.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionModularityStatement
import Definitions.hex_2f.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionAutomorphyStatement
import Definitions.hex_ff.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummableStatement
import Definitions.hex_ae.hex_7a.Def_Development_WeilBound_CoreStatements_ThetaDilations_IntFou
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan

theorem PositivityTheory.PlacePermOperatorBicommutantSpan.int_fou {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V] {χ : V → V → ℂ} {μ : Measure V}
    (h : NADual V χ μ) {f : V → ℂ} (hf : SB f) : ∫ y, fou χ μ f y ∂μ = f 0 := by sorry
