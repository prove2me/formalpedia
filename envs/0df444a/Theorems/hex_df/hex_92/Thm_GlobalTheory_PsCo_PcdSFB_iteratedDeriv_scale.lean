-- Prove2me | Theorems.hex_df.hex_92.Thm_GlobalTheory_PsCo_PcdSFB_iteratedDeriv_scale
-- name    : GlobalTheory.PsCo.PcdSFB.iteratedDeriv_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:47:58.827998+00:00
-- url     : https://prove2.me/theorems/df922370-816b-59cb-a3f2-d2b9975d7f3c
-- title:
--   Pcd SFB: iterated Deriv scale
-- statement:
--   The Pcd SFB construction uses the iterated Deriv scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L220-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L220-L223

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
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB

theorem GlobalTheory.PsCo.PcdSFB.iteratedDeriv_scale {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun y => G (t * y)) x = t ^ k * iteratedDeriv k G (t * x) := by sorry
