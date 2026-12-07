-- Prove2me | Theorems.hex_ec.hex_1e.Thm_GlobalTheory_ChernSmooth_const_mem
-- name    : GlobalTheory.ChernSmooth.const_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:19:29.879436+00:00
-- url     : https://prove2.me/theorems/ec1e5a8f-0a46-532b-842e-c328e38007f8
-- title:
--   Chern Smooth: const mem
-- statement:
--   The Chern Smooth construction uses the const mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnChernFormOfGramMatrixAtCoefficients.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnChernFormOfGramMatrixAtCoefficients.lean#L31-L32

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnChernFormOfGramMatrixAtCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ChernSmooth
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CommRing B] [Algebra ℂ B]

theorem GlobalTheory.ChernSmooth.const_mem (s : Set E) (b : B) : (fun _ => b) ∈ mult B s := by sorry
