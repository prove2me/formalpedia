-- Prove2me | Theorems.hex_e7.hex_52.Thm_PositivityTheory_RL_Frame_quad_diag
-- name    : PositivityTheory.RL.Frame.quad_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:28.822565+00:00
-- url     : https://prove2.me/theorems/e7521622-d967-567d-bb83-f989db233d53
-- title:
--   Frame: quad diag
-- statement:
--   The Frame construction uses the quad diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFrame.lean#L10-L16

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Frame

theorem PositivityTheory.RL.Frame.quad_diag {α : Type} [Fintype α] [DecidableEq α] (d : α → ℝ) (v : α → ℂ) :
    star v ⬝ᵥ (Matrix.diagonal (fun a => (d a : ℂ))) *ᵥ v = ((∑ a, d a * Complex.normSq (v a) : ℝ) : ℂ) := by sorry
