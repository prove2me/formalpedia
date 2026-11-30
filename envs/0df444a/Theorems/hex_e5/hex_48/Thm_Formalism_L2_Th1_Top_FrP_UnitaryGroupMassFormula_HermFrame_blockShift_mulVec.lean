-- Prove2me | Theorems.hex_e5.hex_48.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_blockShift_mulVec
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.blockShift_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:47:53.78749+00:00
-- url     : https://prove2.me/theorems/e5486a0e-81a6-4df5-b4be-340a17a7a9f3
-- title:
--   Herm Frame: block Shift mul Vec
-- statement:
--   The Herm Frame construction uses the block Shift mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/BlockDiagMulBlockShift.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/BlockDiagMulBlockShift.lean#L53-L64

import Definitions.hex_c7.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_ConjMatrixApply
import Definitions.hex_eb.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Assembly
import Definitions.hex_1a.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_BlockDiagMulBlockShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.blockShift_mulVec (k : Fin 4) (y : Fin 4 × n → ℂ) :
    (bmv0 k : Matrix _ _ ℂ).mulVec y = fun x => if x.1 = 0 then y (k, x.2) else 0 := by sorry
