-- Prove2me | Theorems.hex_df.hex_7f.Thm_GlobalTheory_PsCo_PcdSFB_diag_int
-- name    : GlobalTheory.PsCo.PcdSFB.diag_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:48:02.180854+00:00
-- url     : https://prove2.me/theorems/df7f8ab6-06d8-5da2-bcf9-235048693e0f
-- title:
--   Pcd SFB: diag int
-- statement:
--   The Pcd SFB construction uses the diag int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L33-L51

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB

theorem GlobalTheory.PsCo.PcdSFB.diag_int {ι : Type} [Fintype ι] (d : ι → ℂ) (hd : ∀ x, d x ≠ 0) (f : (ι → ℂ) → ℂ) :
    ∫ w : ι → ℂ, f (fun x => d x * w x) = (∫ w, f w) / ((∏ x, ‖d x‖ ^ 2 : ℝ) : ℂ) := by sorry
