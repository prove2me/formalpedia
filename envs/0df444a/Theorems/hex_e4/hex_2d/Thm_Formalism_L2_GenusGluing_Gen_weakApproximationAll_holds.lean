-- Prove2me | Theorems.hex_e4.hex_2d.Thm_Formalism_L2_GenusGluing_Gen_weakApproximationAll_holds
-- name    : Formalism.L2.GenusGluing.Gen.weakApproximationAll_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:50:33.125209+00:00
-- url     : https://prove2.me/theorems/e42dbe2f-91d1-56fe-a509-5e0689730bee
-- title:
--   Gen: weak Approximation All holds
-- statement:
--   The Gen construction uses the weak Approximation All holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/FinalW.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/FinalW.lean#L19-L19

import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
import Definitions.hex_81.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_DetAddDiagonalCons
import Definitions.hex_e5.hex_4b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_ApproximationAdelicHolds
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
import Definitions.hex_46.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FinalW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct

theorem Formalism.L2.GenusGluing.Gen.weakApproximationAll_holds : WeakApproxAll := by sorry
