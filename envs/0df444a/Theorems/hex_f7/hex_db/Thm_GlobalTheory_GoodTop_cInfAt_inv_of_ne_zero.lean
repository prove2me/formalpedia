-- Prove2me | Theorems.hex_f7.hex_db.Thm_GlobalTheory_GoodTop_cInfAt_inv_of_ne_zero
-- name    : GlobalTheory.GoodTop.cInfAt_inv_of_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:55:01.695331+00:00
-- url     : https://prove2.me/theorems/f7dbc760-c018-5caf-b6d0-adf2680e29ff
-- title:
--   Good Top: c Inf At inv of ne zero
-- statement:
--   The Good Top construction uses the c Inf At inv of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothPartitionOfUnityComplexPoints.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothPartitionOfUnityComplexPoints.lean#L14-L22

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_07.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothPartitionOfUnityComplexPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop
variable {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F}

theorem GlobalTheory.GoodTop.cInfAt_inv_of_ne_zero {f : CxPts X.str σ → ℝ} {y : CxPts X.str σ} (h : CInfAt f y)
    (h0 : f y ≠ 0) : CInfAt (fun z => (f z)⁻¹) y := by sorry
