-- Prove2me | Theorems.hex_f8.hex_45.Thm_GlobalTheory_CxForm_ChernDbar_dzb_dz_dzb
-- name    : GlobalTheory.CxForm.ChernDbar.dzb_dz_dzb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:33:00.72386+00:00
-- url     : https://prove2.me/theorems/f845b6c6-72c5-5234-ac3c-c4d74480ae50
-- title:
--   Chern Dbar: dzb dz dzb
-- statement:
--   The Chern Dbar construction uses the dzb dz dzb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L108-L112

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_ff.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicDbarChernFormOfGramMatrixEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ChernDbar
variable {n : ℕ}

theorem GlobalTheory.CxForm.ChernDbar.dzb_dz_dzb (a b c : Fin n) : dzb c * (dz a * dzb b) = -(dzb b * (dz a * dzb c)) := by sorry
