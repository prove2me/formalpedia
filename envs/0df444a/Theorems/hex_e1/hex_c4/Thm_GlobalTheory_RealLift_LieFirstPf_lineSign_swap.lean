-- Prove2me | Theorems.hex_e1.hex_c4.Thm_GlobalTheory_RealLift_LieFirstPf_lineSign_swap
-- name    : GlobalTheory.RealLift.LieFirstPf.lineSign_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:47:42.147991+00:00
-- url     : https://prove2.me/theorems/e1c4bfba-4f3e-559f-9950-424290e45fa1
-- title:
--   Lie First Pf: line Sign swap
-- statement:
--   The Lie First Pf construction uses the line Sign swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFirstOfLieSecond.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFirstOfLieSecond.lean#L21-L23

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_11.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField MvPolynomial Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.LieFirstPf
variable {P Q R S : ℕ}

theorem GlobalTheory.RealLift.LieFirstPf.lineSign_swap (a : Ix P Q) (b : Ix R S) :
    lineSign (p := R) (q := S) (r := P) (s := Q) b a = lineSign (p := P) (q := Q) (r := R) (s := S) a b := by sorry
