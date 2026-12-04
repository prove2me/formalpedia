-- Prove2me | Theorems.hex_df.hex_f7.Thm_GlobalTheory_PadicUnfold_g_ne
-- name    : GlobalTheory.PadicUnfold.g_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:43.23783+00:00
-- url     : https://prove2.me/theorems/dff76d04-7701-5362-bbec-bc12dca56622
-- title:
--   Padic Unfold: g ne
-- statement:
--   The Padic Unfold construction uses the g ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L14-L14

import Mathlib
import Definitions.hex_44.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnfoldedLatticeData
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicUnfold
open Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.UnfoldedLatticeData
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.PadicUnfold.g_ne : (g : ℚ_[g]) ≠ 0 := by sorry
