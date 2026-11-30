-- Prove2me | Theorems.hex_e0.hex_69.Thm_GlobalTheory_SUChartSection_GSSmooth_cdo_inv
-- name    : GlobalTheory.SUChartSection.GSSmooth.cdo_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:01:09.221191+00:00
-- url     : https://prove2.me/theorems/e069e6c4-b475-4a10-8f8f-5946fb232ca6
-- title:
--   GSSmooth: cdo inv
-- statement:
--   The GSSmooth construction uses the cdo inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean#L21-L29

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SUChartSection GlobalTheory.SUChartSection.GSSmooth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set W}

theorem GlobalTheory.SUChartSection.GSSmooth.cdo_inv {m : Type} [Fintype m] [DecidableEq m] (f : W → Matrix m m ℂ)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun w => f w i j) s) (hd : ∀ w ∈ s, (f w).det ≠ 0) (i j : m) :
    ContDiffOn ℝ ∞ (fun w => (f w)⁻¹ i j) s := by sorry
