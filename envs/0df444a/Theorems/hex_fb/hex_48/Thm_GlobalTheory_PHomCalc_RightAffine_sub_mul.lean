-- Prove2me | Theorems.hex_fb.hex_48.Thm_GlobalTheory_PHomCalc_RightAffine_sub_mul
-- name    : GlobalTheory.PHomCalc.RightAffine.sub_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:06.983613+00:00
-- url     : https://prove2.me/theorems/fb48a594-afa7-55e4-aa96-d14060fc0c8a
-- title:
--   Right Affine: sub mul
-- statement:
--   The Right Affine construction uses the sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L24-L32

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc

theorem GlobalTheory.PHomCalc.RightAffine.sub_mul {f g : ℝ → ℝ} {r k k' : ℝ} (c : ℝ) (hf : RightAffine f r k)
    (hg : RightAffine g r k') : RightAffine (fun t => f t - c * g t) r (k - c * k') := by sorry
