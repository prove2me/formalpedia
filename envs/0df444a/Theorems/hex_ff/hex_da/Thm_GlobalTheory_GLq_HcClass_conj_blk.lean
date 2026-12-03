-- Prove2me | Theorems.hex_ff.hex_da.Thm_GlobalTheory_GLq_HcClass_conj_blk
-- name    : GlobalTheory.GLq.HcClass.conj_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:37.326944+00:00
-- url     : https://prove2.me/theorems/ffda6e6e-98c0-5bf3-9061-4ec1bc8f5327
-- title:
--   Hc Class: conj blk
-- statement:
--   The Hc Class construction uses the conj blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionRestrictionIsClassFunction.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraInductionRestrictionIsClassFunction.lean#L22-L26

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcClass
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ}

theorem GlobalTheory.GLq.HcClass.conj_blk (P P' : Mt g a) (Q Q' : Mt g b) (M : Mt g (a + b)) (hM : InPar a M) :
    InPar a (blkM P 0 Q * M * blkM P' 0 Q') ∧ tl a (blkM P 0 Q * M * blkM P' 0 Q') = P * tl a M * P' ∧
      br a b (blkM P 0 Q * M * blkM P' 0 Q') = Q * br a b M * Q' := by sorry
