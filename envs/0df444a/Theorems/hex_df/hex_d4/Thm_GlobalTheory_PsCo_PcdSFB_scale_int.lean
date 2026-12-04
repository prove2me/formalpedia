-- Prove2me | Theorems.hex_df.hex_d4.Thm_GlobalTheory_PsCo_PcdSFB_scale_int
-- name    : GlobalTheory.PsCo.PcdSFB.scale_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:03:02.016682+00:00
-- url     : https://prove2.me/theorems/dfd4f835-e19f-53d2-a513-9986470d55a8
-- title:
--   Pcd SFB: scale int
-- statement:
--   The Pcd SFB construction uses the scale int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L12-L23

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

theorem GlobalTheory.PsCo.PcdSFB.scale_int {ι : Type} [Fintype ι] (g : (ι → ℂ) → ℂ) (t : ℝ) (ht : 0 < t) :
    (t : ℂ) ^ Fintype.card ι * ∫ B, g B = ∫ w, g ((Real.sqrt t)⁻¹ • w) := by sorry
