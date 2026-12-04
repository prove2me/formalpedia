-- Prove2me | Theorems.hex_f8.hex_ca.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__mem_26990a9e18df
-- name    : P2M_PositivityTheory_ThK_SplitLoc_pRam__mem_26990a9e18df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:27.532682+00:00
-- url     : https://prove2.me/theorems/f8cacd9c-12e8-5843-95ab-b319cfc3c90d
-- title:
--   P2 M Positivity Theory Th K Split Loc p Ram  mem 26990a9e18df: P2 M Positivity Theory Th K Split Loc p Ram  mem 26990a9e18df
-- statement:
--   The P2 M Positivity Theory Th K Split Loc p Ram  mem 26990a9e18df construction uses the P2 M Positivity Theory Th K Split Loc p Ram  mem 26990a9e18df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L646-L662
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L646-L662

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ}

theorem P2M_PositivityTheory_ThK_SplitLoc_pRam__mem_26990a9e18df (H : HidaSetting a a' ϖ α β ν) {Ψ : Matrix (Fin a') (Fin (a + a')) k → ℂ}
    (hΨ : Ψ ∈ SB _) : pRam' a a' ν α Ψ ∈ indSp a a' α β := by sorry

alias «PositivityTheory».«ThK».«SplitLoc».«pRam'_mem» := P2M_PositivityTheory_ThK_SplitLoc_pRam__mem_26990a9e18df
