-- Prove2me | Theorems.hex_df.hex_4b.Thm_GlobalTheory_RealLift_Dbl_ColBlocks_mul_submatrix_right
-- name    : GlobalTheory.RealLift.Dbl.ColBlocks.mul_submatrix_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:15:41.123155+00:00
-- url     : https://prove2.me/theorems/df4b8809-0175-50d1-b032-4b030f67a840
-- title:
--   Col Blocks: mul submatrix right
-- statement:
--   The Col Blocks construction uses the mul submatrix right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceFrameColBlocksEq.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceFrameColBlocksEq.lean#L30-L31

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_3b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceFrameColBlocksEq
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.Dbl GlobalTheory.RealLift.Dbl.ColBlocks

theorem GlobalTheory.RealLift.Dbl.ColBlocks.mul_submatrix_right {α γ δ ε : Type} [Fintype γ] (A : Matrix α γ ℂ) (c : Matrix γ δ ℂ) (e : ε → δ) :
    A * c.submatrix id e = (A * c).submatrix id e := by sorry
