-- Prove2me | Theorems.hex_f9.hex_5e.Thm_GlobalTheory_LcImage_eval_zero_polyR_ne_zero
-- name    : GlobalTheory.LcImage.eval_zero_polyR_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:20:01.926077+00:00
-- url     : https://prove2.me/theorems/f95e209c-15f6-5090-b090-3f70936c601f
-- title:
--   Lc Image: eval zero poly R ne zero
-- statement:
--   The Lc Image construction uses the eval zero poly R ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L118-L125

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMapOfAevalMulEqZero
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvaluesStatement
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcImage
open GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

theorem GlobalTheory.LcImage.eval_zero_polyR_ne_zero {l e : ℕ} (hl : l ≠ 0) (he : e ≠ 0) (U : Finset ℤ) (η : ℕ) :
    (polyR l e U η).eval 0 ≠ 0 := by sorry
