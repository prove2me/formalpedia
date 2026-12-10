-- Prove2me | Theorems.hex_ff.hex_59.Thm_GlobalTheory_JetIndepAtPts_high_O
-- name    : GlobalTheory.JetIndepAtPts.high_O
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:00.928686+00:00
-- url     : https://prove2.me/theorems/ff596e73-195d-5da7-903b-526740a0cd4a
-- title:
--   Jet Indep At Pts: high O
-- statement:
--   The Jet Indep At Pts construction uses the high O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadingMonomialProductsLinearIndependent.lean#L148-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadingMonomialProductsLinearIndependent.lean#L148-L159

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_94.hex_62.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_IndCount
import Definitions.hex_c0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_JetsPf
import Definitions.hex_5a.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLE
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMonomialProductsLinearIndependent
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.JetIndepAtPts
open Topology Filter Asymptotics ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up

theorem GlobalTheory.JetIndepAtPts.high_O {n δ d : ℕ} (W : V n → ℂ) (S : Fin n → V n → ℂ) (Tt : Fin δ → V n → ℂ)
    (hW : AnalyticAt ℂ W 0) (hS : ∀ k, AnalyticAt ℂ (S k) 0) (hS0 : ∀ k, S k 0 = 0)
    (hT : ∀ k, AnalyticAt ℂ (Tt k) 0) (α : Fin n → ℕ) (hα : d + 1 ≤ ∑ i, α i) (c : ℂ) (e : ℕ)
    (k : Fin δ) :
    (fun z => c * (∏ i, S i z ^ α i) * W z ^ e * Tt k z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by sorry
