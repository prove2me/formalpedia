-- Prove2me | Theorems.hex_f0.hex_55.Thm_Formalism_MainNotions_N_Ln03_K8_evaluation_comm_tensor
-- name    : Formalism.MainNotions.N.Ln03.K8.evaluation_comm_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:31:21.021713+00:00
-- url     : https://prove2.me/theorems/f0555568-a745-5396-9448-c2a143f03552
-- title:
--   K8: evaluation comm tensor
-- statement:
--   The K8 construction uses the evaluation comm tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/EvaluationExpansionAtRoot.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/EvaluationExpansionAtRoot.lean#L29-L37

import Definitions.hex_03.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_TensorSumSingleEval
import Definitions.hex_4b.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_EvaluationExpansionAtRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct

theorem Formalism.MainNotions.N.Ln03.K8.evaluation_comm_tensor {LL D ι : Type} [Field LL] [AddCommGroup D] [Module LL D] [Fintype ι]
    [DecidableEq ι] (i : ι) (z : D ⊗[LL] (ι → LL)) :
    evK i (TensorProduct.comm LL D (ι → LL) z) = TensorProduct.piScalarRight LL LL D ι z i := by sorry
