-- Prove2me | Theorems.hex_e9.hex_e2.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_exists_cols
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.exists_cols
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:43:14.77661+00:00
-- url     : https://prove2.me/theorems/e9e20a1d-5571-57fe-b32b-677f3a47d1fd
-- title:
--   Herm Frame: exists cols
-- statement:
--   The Herm Frame construction uses the exists cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/BlockDiagMulBlockShift.lean#L130-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/BlockDiagMulBlockShift.lean#L130-L165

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

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.exists_cols (G Gi : Matrix (Fin 4 × n) (Fin 4 × n) ℂ) (hG : G * Gi = 1) :
    ∃ w : n → Fin 4 × n, IsUnit (Matrix.of fun i j => G (0, i) (w j)) := by sorry
